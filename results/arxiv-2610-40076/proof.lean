import OMAStatements.S_arxiv_2610_40076

namespace OMA.D4Counterexample
open OMA.S_arxiv_2610_40076
open scoped Matrix BigOperators

def posTable : Node → Fin 8 → List (Fin 8 × ℚ) :=
  ![![[ (1, 1)], [], [], [], [], [], [(7, 1)], []],
    ![[], [(2, 1)], [], [], [], [(6, 1)], [], []],
    ![[], [], [(3, 1)], [], [(5, 1)], [], [], []],
    ![[], [], [(4, 1)], [(5, 1)], [], [], [], []]]

def negTable : Node → Fin 8 → List (Fin 8 × ℚ) :=
  ![![[], [(0, 1)], [], [], [], [], [], [(6, 1)]],
    ![[], [], [(1, 1)], [], [], [], [(5, 1)], []],
    ![[], [], [], [(2, 1)], [], [(4, 1)], [], []],
    ![[], [], [], [], [(2, 1)], [(3, 1)], [], []]]

def vectorModule : WeightModule ℚ (Fin 8) where
  pos := posTable
  neg := negTable
  weight :=
    ![![1, -1, 0, 0, 0, 0, 1, -1],
      ![0, 1, -1, 0, 0, 1, -1, 0],
      ![0, 0, 1, -1, 1, -1, 0, 0],
      ![0, 0, 1, 1, -1, -1, 0, 0]]

def tensorModule := vectorModule.tensor vectorModule 2

def invariantVector (x : Fin 8 × Fin 8) : ℚ :=
  if x = (0, 7) then -2 else if x = (1, 6) then 1 else 0

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma vectorModule_typeOne : vectorModule.typeOne 2 := by
  unfold WeightModule.typeOne
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma invariantVector_fixed : tensorModule.leviFixed invariantVector := by
  unfold WeightModule.leviFixed
  refine ⟨?_, ?_⟩ <;> decide +kernel

noncomputable def complexScalar : ℚ →+* ℂ := Rat.castHom ℂ

noncomputable def complexModule {X : Type} (V : WeightModule ℚ X) : WeightModule ℂ X where
  weight := V.weight
  pos i x := (V.pos i x).map fun (y, c) => (y, complexScalar c)
  neg i x := (V.neg i x).map fun (y, c) => (y, complexScalar c)

lemma complex_act {X : Type} (a : X → List (X × ℚ)) (v : X → ℚ) (x : X) :
    WeightModule.act (fun z => (a z).map fun (y, c) => (y, complexScalar c))
      (fun z => complexScalar (v z)) x = complexScalar (WeightModule.act a v x) := by
  simp only [WeightModule.act, List.map_map]
  induction a x with
  | nil => simp
  | cons h t ih =>
    obtain ⟨y, c⟩ := h
    simp [Function.comp_def]

lemma complex_pos {X : Type} (V : WeightModule ℚ X) (v : X → ℚ) (i : Node) :
    WeightModule.act ((complexModule V).pos i) (fun z => complexScalar (v z)) =
      fun x => complexScalar (WeightModule.act (V.pos i) v x) :=
  funext (complex_act (V.pos i) v)

lemma complex_neg {X : Type} (V : WeightModule ℚ X) (v : X → ℚ) (i : Node) :
    WeightModule.act ((complexModule V).neg i) (fun z => complexScalar (v z)) =
      fun x => complexScalar (WeightModule.act (V.neg i) v x) :=
  funext (complex_act (V.neg i) v)

lemma complex_basis {X : Type} [DecidableEq X] (y : X) :
    (basisVector y : X → ℂ) = fun x => complexScalar (basisVector y x) := by
  funext x
  by_cases h : x = y <;> simp [basisVector, h]

lemma complex_typeOne {X : Type} [DecidableEq X] {V : WeightModule ℚ X} {q : ℚ}
    (h : V.typeOne q) : (complexModule V).typeOne (complexScalar q) := by
  unfold WeightModule.typeOne at h ⊢
  dsimp only at h ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j, x, y⟩ hne
    apply h.1 (i, j, x, y)
    intro hz
    exact hne (by simpa only [complex_basis, complex_pos, map_zero] using congrArg complexScalar hz)
  · rintro ⟨i, j, x, y⟩ hne
    apply h.2.1 (i, j, x, y)
    intro hz
    exact hne (by simpa only [complex_basis, complex_neg, map_zero] using congrArg complexScalar hz)
  · rintro ⟨i, j, x, y⟩
    change WeightModule.act ((complexModule V).pos i)
        (WeightModule.act ((complexModule V).neg j) (basisVector y)) x -
      WeightModule.act ((complexModule V).neg j)
        (WeightModule.act ((complexModule V).pos i) (basisVector y)) x =
      if i = j ∧ x = y then
        (complexScalar q ^ V.weight i x - complexScalar q ^ (-V.weight i x)) /
          (complexScalar q - (complexScalar q)⁻¹) else 0
    simp only [complex_basis, complex_pos, complex_neg, ← map_sub]
    rw [h.2.2.1 (i, j, x, y)]
    by_cases he : i = j ∧ x = y
    · simp only [if_pos he, map_div₀, map_sub, map_inv₀, map_zpow₀]
    · simp only [if_neg he, map_zero]
  · rintro ⟨i, j, x, y⟩ hij
    obtain ⟨hp, hn⟩ := h.2.2.2.1 (i, j, x, y) hij
    exact ⟨by simpa only [complex_basis, complex_pos, map_add, map_sub, map_mul, map_inv₀, map_zero]
        using congrArg complexScalar hp,
      by simpa only [complex_basis, complex_neg, map_add, map_sub, map_mul, map_inv₀, map_zero]
        using congrArg complexScalar hn⟩
  · rintro ⟨i, j, x, y⟩ hij
    obtain ⟨hp, hn⟩ := h.2.2.2.2 (i, j, x, y) hij
    exact ⟨by simpa only [complex_basis, complex_pos, map_add, map_sub, map_mul, map_inv₀, map_zero]
        using congrArg complexScalar hp,
      by simpa only [complex_basis, complex_neg, map_add, map_sub, map_mul, map_inv₀, map_zero]
        using congrArg complexScalar hn⟩

lemma complex_tensor {X Y : Type} (V : WeightModule ℚ X) (W : WeightModule ℚ Y) (q : ℚ) :
    (complexModule V).tensor (complexModule W) (complexScalar q) =
      complexModule (V.tensor W q) := by
  simp only [WeightModule.tensor, complexModule, List.map_append, List.map_map]
  congr 1 <;> funext i x <;> congr 1 <;> apply List.map_congr_left <;>
    rintro ⟨y, c⟩ _ <;> simp only [Function.comp_apply, map_mul] <;> rw [map_zpow₀]

lemma complex_fixed {X : Type} {V : WeightModule ℚ X} {v : X → ℚ}
    (h : V.leviFixed v) : (complexModule V).leviFixed (fun x => complexScalar (v x)) := by
  constructor
  · intro i x hx
    apply h.1 i x
    intro hz
    exact hx (by simp [hz])
  · intro i hi x
    obtain ⟨hp, hn⟩ := h.2 i hi x
    constructor <;> simp only [complex_pos, complex_neg, hp, hn, map_zero]

lemma complex_coeff {X : Type} (V : WeightModule ℚ X) (v : X → ℚ) (w : Word) :
    (complexModule V).coeff (fun x => complexScalar (v x)) w =
      fun x => complexScalar (V.coeff v w x) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [WeightModule.coeff, ih, complex_pos]

lemma complex_value (c : Coefficient) (q : ℚ) :
    complexScalar (c.value q) = c.value (complexScalar q) := by
  unfold Coefficient.value
  rw [map_div₀, map_mul, map_intCast, map_zpow₀, map_pow, map_add, map_inv₀]

lemma complex_pairing (f : Word → ℚ) (p : Expansion) (q : ℚ) :
    pairing (fun w => complexScalar (f w)) p (complexScalar q) =
      complexScalar (pairing f p q) := by
  induction p with
  | nil => simp [pairing]
  | cons a t ih =>
    rcases a with ⟨w, c⟩
    simp only [pairing, List.map_cons, List.sum_cons, map_add, map_mul, complex_value] at ih ⊢
    rw [ih]

lemma complexScalar_two : complexScalar 2 = 2 := map_ofNat _ _

lemma complexScalar_inj : Function.Injective complexScalar := Rat.cast_injective
def nodeGrade : Node → ℤ := ![2, 10, 50, 250]

def vectorGrade : Fin 8 → ℤ := ![162, 160, 150, 100, -100, -150, -160, -162]

def tensorGrade {X Y : Type} (g : X → ℤ) (h : Y → ℤ) (x : X × Y) : ℤ :=
  g x.1 + h x.2

def wordGrade (w : Word) : ℤ := (w.map nodeGrade).sum

def IsGraded {X : Type} (V : WeightModule ℚ X) (g : X → ℤ) : Prop :=
  ∀ (i : Node) (x y : X) (c : ℚ), (y, c) ∈ V.pos i x → g x = g y + nodeGrade i

lemma vector_grade : IsGraded vectorModule vectorGrade := by
  have hc : ∀ (i : Node) (x : Fin 8),
      ((vectorModule.pos i x).all fun (y, _) =>
        decide (vectorGrade x = vectorGrade y + nodeGrade i)) = true := by decide +kernel
  intro i x y c hy
  exact of_decide_eq_true (List.all_eq_true.mp (hc i x) (y, c) hy)

lemma tensor_grade {X Y : Type} {V : WeightModule ℚ X} {W : WeightModule ℚ Y}
    {g : X → ℤ} {h : Y → ℤ} (hg : IsGraded V g) (hh : IsGraded W h) :
    IsGraded (V.tensor W 2) (tensorGrade g h) := by
  intro i x y c hy
  simp only [WeightModule.tensor, List.mem_append, List.mem_map] at hy
  rcases hy with ⟨⟨z, d⟩, hz, he⟩ | ⟨⟨z, d⟩, hz, he⟩
  · cases he
    simp only [tensorGrade, hg i x.1 z d hz]
    abel
  · cases he
    simp only [tensorGrade, hh i x.2 z d hz]
    abel

lemma coeff_vanish_of_grade {X : Type} {V : WeightModule ℚ X} {g : X → ℤ}
    (hg : IsGraded V g) {v : X → ℚ} (hv : ∀ x, v x ≠ 0 → g x = 0)
    (w : Word) (x : X) (hx : g x ≠ wordGrade w) : V.coeff v w x = 0 := by
  induction w generalizing x with
  | nil =>
    apply not_not.mp
    exact fun h => hx (hv x h)
  | cons i w ih =>
    simp only [WeightModule.coeff, WeightModule.act]
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨⟨y, c⟩, hy, rfl⟩ := List.mem_map.mp ha
    have hne : g y ≠ wordGrade w := by
      intro he
      apply hx
      simp only [wordGrade, List.map_cons, List.sum_cons]
      rw [hg i x y c hy, he]
      exact add_comm _ _
    change c * V.coeff v w y = 0
    rw [ih y hne, mul_zero]

lemma pairing_vanish_of_grade (v : Word → ℚ) (p : Expansion) (d : ℤ)
    (hv : ∀ w, wordGrade w ≠ d → v w = 0) (hp : ∀ w c, (w, c) ∈ p → wordGrade w ≠ d) :
    pairing v p 2 = 0 := by
  unfold pairing
  apply List.sum_eq_zero
  intro a ha
  obtain ⟨⟨w, c⟩, hw, rfl⟩ := List.mem_map.mp ha
  change c.value 2 * v w = 0
  rw [hv w (hp w c hw), mul_zero]

def sample : Fin 9 → Fin 8 × Fin 8 :=
  ![(1, 5), (0, 5), (1, 4), (1, 3), (0, 4), (0, 3), (1, 2), (0, 2), (0, 1)]

def frameGrade : Fin 9 → ℤ := ![10, 12, 60, 260, 62, 262, 310, 312, 322]

def pairGrade (i : Index) : ℤ := frameGrade i.1 + frameGrade i.2

lemma sample_grade : ∀ i, tensorGrade vectorGrade vectorGrade (sample i) = frameGrade i := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma frame_word_grade (i : Fin 9) (w : Word) (c : Coefficient)
    (hw : (w, c) ∈ frame i) : wordGrade w = frameGrade i := by
  have hc : ∀ (j : Fin 9),
      ((frame j).all fun (v, _) => decide (wordGrade v = frameGrade j)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (hc i) (w, c) hw)

lemma pair_word_grade (i : Index) (w : Word) (c : Coefficient)
    (hw : (w, c) ∈ pairExpansion i) : wordGrade w = pairGrade i := by
  obtain ⟨⟨a, ca⟩, ha, h⟩ := List.mem_flatMap.mp hw
  obtain ⟨⟨b, cb⟩, hb, he⟩ := List.mem_map.mp h
  have hw' : a ++ b = w := congrArg Prod.fst he
  rw [← hw']
  simp [wordGrade, pairGrade, ← frame_word_grade i.1 a ca ha,
    ← frame_word_grade i.2 b cb hb]

def twoTensor := tensorModule.tensor tensorModule 2

def twoInvariant (x : (Fin 8 × Fin 8) × (Fin 8 × Fin 8)) : ℚ :=
  invariantVector x.1 * invariantVector x.2

def tensorPairGrade := tensorGrade (tensorGrade vectorGrade vectorGrade)
  (tensorGrade vectorGrade vectorGrade)

lemma invariant_grade (x : Fin 8 × Fin 8) (hx : invariantVector x ≠ 0) :
    tensorGrade vectorGrade vectorGrade x = 0 := by
  unfold invariantVector at hx
  split_ifs at hx with ha hb
  · rw [ha]
    decide +kernel
  · rw [hb]
    decide +kernel
  · exact (hx rfl).elim

lemma twoInvariant_grade (x : (Fin 8 × Fin 8) × (Fin 8 × Fin 8)) (hx : twoInvariant x ≠ 0) :
    tensorPairGrade x = 0 := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hx
  change tensorGrade vectorGrade vectorGrade x.1 + tensorGrade vectorGrade vectorGrade x.2 = 0
  rw [invariant_grade _ h₁, invariant_grade _ h₂, add_zero]

def rowCoeff (i : Index) (w : Word) : ℚ :=
  twoTensor.coeff twoInvariant w (sample i.1, sample i.2)

lemma rowCoeff_vanish (i : Index) (w : Word) (h : wordGrade w ≠ pairGrade i) :
    rowCoeff i w = 0 := by
  apply coeff_vanish_of_grade (tensor_grade (tensor_grade vector_grade vector_grade)
    (tensor_grade vector_grade vector_grade)) twoInvariant_grade
  change tensorGrade vectorGrade vectorGrade (sample i.1) +
    tensorGrade vectorGrade vectorGrade (sample i.2) ≠ wordGrade w
  rw [sample_grade, sample_grade]
  exact Ne.symm h

def entry (i j : Index) : ℚ := pairing (rowCoeff i) (pairExpansion j) 2

lemma entry_zero (i j : Index) (h : pairGrade j ≠ pairGrade i) : entry i j = 0 :=
  pairing_vanish_of_grade _ _ _ (rowCoeff_vanish i)
    (fun w c hw => (pair_word_grade j w c hw).symm ▸ h)
lemma tensor_act_mul {X Y : Type} (V : WeightModule ℚ X) (W : WeightModule ℚ Y)
    (i : Node) (v : X → ℚ) (u : Y → ℚ) (x : X × Y) :
    WeightModule.act ((V.tensor W 2).pos i) (fun y => v y.1 * u y.2) x =
      WeightModule.act (V.pos i) v x.1 * (2 ^ W.weight i x.2 * u x.2) +
        v x.1 * WeightModule.act (W.pos i) u x.2 := by
  simp only [WeightModule.tensor, WeightModule.act, List.map_append, List.map_map,
    List.sum_append]
  congr 1
  · rw [← List.sum_map_mul_right]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨y, c⟩ _
    simp only [Function.comp_apply]
    ring
  · rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨y, c⟩ _
    simp only [Function.comp_apply]
    ring

lemma twoInvariant_pos_outer (i : Node) (hi : i ≠ 1) :
    WeightModule.act (twoTensor.pos i) twoInvariant = 0 := by
  funext x
  change WeightModule.act ((tensorModule.tensor tensorModule 2).pos i)
    (fun y => invariantVector y.1 * invariantVector y.2) x = 0
  rw [tensor_act_mul, (invariantVector_fixed.2 i hi x.1).1,
    (invariantVector_fixed.2 i hi x.2).1, zero_mul, mul_zero, add_zero]

lemma coeff_append {X : Type} (V : WeightModule ℚ X) (v : X → ℚ) (w z : Word) :
    V.coeff v (w ++ z) = V.coeff (V.coeff v z) w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, WeightModule.coeff, ih]

lemma coeff_zero {X : Type} (V : WeightModule ℚ X) (w : Word) : V.coeff 0 w = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [WeightModule.coeff, ih]
    funext x
    simp [WeightModule.act]

def lastNode : Word → Option Node
  | [] => none
  | [i] => some i
  | _ :: j :: w => lastNode (j :: w)

def outerLast (w : Word) : Bool :=
  match lastNode w with
  | none => false
  | some i => decide (i ≠ 1)

lemma lastNode_spec (w : Word) {i : Node} (h : lastNode w = some i) :
    ∃ p, w = p ++ [i] := by
  induction w with
  | nil => cases h
  | cons j w ih =>
    cases w with
    | nil =>
      change some j = some i at h
      cases h
      exact ⟨[], rfl⟩
    | cons k w =>
      change lastNode (k :: w) = some i at h
      obtain ⟨p, hp⟩ := ih h
      exact ⟨j :: p, congrArg (List.cons j) hp⟩

lemma rowCoeff_vanish_outer (i : Index) (w : Word) (h : outerLast w = true) :
    rowCoeff i w = 0 := by
  unfold outerLast at h
  split at h
  next => cases h
  next j hj =>
    have hne : j ≠ 1 := of_decide_eq_true h
    obtain ⟨p, hp⟩ := lastNode_spec w hj
    unfold rowCoeff
    rw [hp, coeff_append]
    change twoTensor.coeff (WeightModule.act (twoTensor.pos j) twoInvariant) p
      (sample i.1, sample i.2) = 0
    rw [twoInvariant_pos_outer j hne, coeff_zero] <;> rfl
abbrev VectorPair := Fin 8 × Fin 8
abbrev VectorQuad := VectorPair × VectorPair

def vectorMoves (i : Node) (x : Fin 8) : List (Fin 8) :=
  (vectorModule.pos i x).map Prod.fst

lemma vectorMoves_spec : ∀ (i : Node) (x : Fin 8),
    (vectorMoves i x).map (fun y => (y, (1 : ℚ))) = vectorModule.pos i x := by
  decide +kernel

lemma weight_lower : ∀ (i : Node) (x : Fin 8), -1 ≤ vectorModule.weight i x := by
  decide +kernel

lemma tensor_weight_lower (i : Node) (x : VectorPair) : -2 ≤ tensorModule.weight i x := by
  change -2 ≤ vectorModule.weight i x.1 + vectorModule.weight i x.2
  linarith [weight_lower i x.1, weight_lower i x.2]

def integralPower (z : ℤ) : ℤ := 2 ^ z.toNat

lemma integralPower_cast (z : ℤ) (hz : 0 ≤ z) :
    (integralPower z : ℚ) = (2 : ℚ) ^ z := by
  unfold integralPower
  rw [Int.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg hz]
  norm_num

def pairMoves (i : Node) (x : VectorPair) : List (VectorPair × ℤ) :=
  ((vectorMoves i x.1).map fun y => ((y, x.2), integralPower (vectorModule.weight i x.2 + 1))) ++
    ((vectorMoves i x.2).map fun y => ((x.1, y), 2))

def quadMoves (i : Node) (x : VectorQuad) : List (VectorQuad × ℤ) :=
  ((pairMoves i x.1).map fun (y, c) =>
    ((y, x.2), c * integralPower (tensorModule.weight i x.2 + 2))) ++
    ((pairMoves i x.2).map fun (y, c) => ((x.1, y), 4 * c))

lemma pairMoves_spec (i : Node) (x : VectorPair) :
    (pairMoves i x).map (fun (y, c) => (y, (c : ℚ) / 2)) = tensorModule.pos i x := by
  change _ = (vectorModule.tensor vectorModule 2).pos i x
  simp only [WeightModule.tensor]
  rw [← vectorMoves_spec i x.1, ← vectorMoves_spec i x.2]
  simp only [pairMoves, List.map_append, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> intro y hy
  · have hh : 0 ≤ vectorModule.weight i x.2 + 1 := by linarith [weight_lower i x.2]
    simp only [Function.comp_apply, integralPower_cast _ hh, one_mul]
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    congr 1 <;> ring
  · norm_num [Function.comp_def]

lemma quadMoves_spec (i : Node) (x : VectorQuad) :
    (quadMoves i x).map (fun (y, c) => (y, (c : ℚ) / 8)) = twoTensor.pos i x := by
  change _ = (tensorModule.tensor tensorModule 2).pos i x
  simp only [WeightModule.tensor]
  rw [← pairMoves_spec i x.1, ← pairMoves_spec i x.2]
  simp only [quadMoves, List.map_append, List.map_map]
  congr 1 <;> apply List.map_congr_left <;> rintro ⟨y, c⟩ hy
  · have hh : 0 ≤ tensorModule.weight i x.2 + 2 := by linarith [tensor_weight_lower i x.2]
    simp only [Function.comp_apply, Int.cast_mul, integralPower_cast _ hh]
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
    norm_num
    congr 1 <;> ring
  · simp only [Function.comp_apply, Int.cast_mul, Int.cast_ofNat]
    congr 1 <;> ring

def intInvariant (x : VectorPair) : ℤ :=
  if x = (0, 7) then -2 else if x = (1, 6) then 1 else 0

def coefficientNum : Word → VectorQuad → ℤ
  | [], x => intInvariant x.1 * intInvariant x.2
  | i :: w, x =>
    ((quadMoves i x).map fun (y, c) => c * coefficientNum w y).sum

lemma cast_intInvariant (x : VectorPair) : (intInvariant x : ℚ) = invariantVector x := by
  unfold intInvariant invariantVector
  split_ifs <;> norm_num

lemma intSum_scale {α : Type} (l : List α) (f : α → ℤ) (g : α → ℚ) (s : ℚ)
    (h : ∀ a ∈ l, (f a : ℚ) = s * g a) : ((l.map f).sum : ℚ) = s * (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add]
    rw [h a (by simp), ih (fun b hb => h b (by simp [hb]))]

lemma coefficientNum_eq (w : Word) (x : VectorQuad) :
    (coefficientNum w x : ℚ) = 8 ^ w.length * twoTensor.coeff twoInvariant w x := by
  induction w generalizing x with
  | nil => simp [coefficientNum, WeightModule.coeff, twoInvariant, cast_intInvariant]
  | cons i w ih =>
    simp only [coefficientNum, WeightModule.coeff, WeightModule.act, ← quadMoves_spec, List.map_map]
    apply intSum_scale
    rintro ⟨y, c⟩ hy
    simp only [Function.comp_apply, Int.cast_mul, ih, List.length_cons, pow_succ]
    ring

lemma frame_term_bound (i : Fin 9) (w : Word) (c : Coefficient) (h : (w, c) ∈ frame i) :
    w.length ≤ 5 ∧ 0 ≤ c.exponent ∧ c.denominatorPower ≤ 2 := by
  have hcheck : ∀ i : Fin 9, ((frame i).all fun (v, d) =>
    decide (v.length ≤ 5 ∧ 0 ≤ d.exponent ∧ d.denominatorPower ≤ 2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (hcheck i) (w, c) h)

lemma pair_term_bound (i : Index) (w : Word) (c : Coefficient) (h : (w, c) ∈ pairExpansion i) :
    w.length ≤ 10 ∧ 0 ≤ c.exponent ∧ c.denominatorPower ≤ 4 := by
  obtain ⟨⟨a, ca⟩, ha, h⟩ := List.mem_flatMap.mp h
  obtain ⟨⟨b, cb⟩, hb, he⟩ := List.mem_map.mp h
  have h₁ := frame_term_bound i.1 a ca ha
  have h₂ := frame_term_bound i.2 b cb hb
  cases he
  simp only [List.length_append]
  omega

def entryDenominator : ℚ := 8 ^ (10 : ℕ) * 5 ^ (4 : ℕ)

def termNumerator (i : Index) (w : Word) (c : Coefficient) : ℤ :=
  if outerLast w then 0 else
    c.n * integralPower c.exponent * 2 ^ c.denominatorPower * 5 ^ (4 - c.denominatorPower) *
      coefficientNum w (sample i.1, sample i.2) * 8 ^ (10 - w.length)

def entryNum (i j : Index) : ℤ :=
  ((pairExpansion j).map fun (w, c) => termNumerator i w c).sum

lemma termNumerator_eq (i : Index) (w : Word) (c : Coefficient)
    (hw : w.length ≤ 10) (he : 0 ≤ c.exponent) (hc : c.denominatorPower ≤ 4) :
    (termNumerator i w c : ℚ) = entryDenominator * (c.value 2 * rowCoeff i w) := by
  by_cases hlast : outerLast w = true
  · simp [termNumerator, hlast, rowCoeff_vanish_outer i w hlast]
  have h₅ : (5 : ℚ) ^ (4 - c.denominatorPower) =
      5 ^ (4 : ℕ) / 5 ^ c.denominatorPower := by
    apply (eq_div_iff (by positivity)).mpr
    rw [← pow_add, Nat.sub_add_cancel hc]
  have h₈ : (8 : ℚ) ^ (10 - w.length) = 8 ^ (10 : ℕ) / 8 ^ w.length := by
    apply (eq_div_iff (by positivity)).mpr
    rw [← pow_add, Nat.sub_add_cancel hw]
  have hlast' : outerLast w = false := Bool.eq_false_of_not_eq_true hlast
  unfold termNumerator entryDenominator Coefficient.value rowCoeff
  simp only [hlast', Bool.false_eq_true, if_false]
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, integralPower_cast _ he, coefficientNum_eq]
  rw [h₅, h₈, show (2 : ℚ) + 2⁻¹ = 5 / 2 by norm_num, div_pow]
  field_simp <;> ring

lemma entryNum_eq (i j : Index) : (entryNum i j : ℚ) = entryDenominator * entry i j := by
  unfold entryNum entry pairing
  apply intSum_scale
  rintro ⟨w, c⟩ h
  obtain ⟨hw, he, hc⟩ := pair_term_bound j w c h
  exact termNumerator_eq i w c hw he hc
abbrev Row := Fin 20 ⊕ Fin 13 × Fin 2
abbrev Block := Fin 20 ⊕ Fin 13

def singlePair : Fin 20 → Index :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 4), (1, 5), (2, 2), (2, 4), (2, 6),
    (3, 3), (3, 5), (3, 6), (4, 4), (4, 7), (5, 5), (5, 7), (6, 6), (6, 7), (7, 7)]

def doublePair : Fin 13 → Fin 2 → Index :=
  ![![(0, 4), (1, 2)], ![(0, 5), (1, 3)], ![(0, 6), (2, 3)],
    ![(1, 7), (4, 5)], ![(2, 7), (4, 6)], ![(3, 7), (5, 6)],
    ![(0, 8), (8, 0)], ![(1, 8), (8, 1)], ![(2, 8), (8, 2)], ![(3, 8), (8, 3)],
    ![(4, 8), (8, 4)], ![(5, 8), (8, 5)], ![(6, 8), (8, 6)]]

def rowPair : Row → Index
  | .inl i => singlePair i
  | .inr (g, k) => doublePair g k

def block : Row → Block
  | .inl i => .inl i
  | .inr (g, _) => .inr g

def blockGrade : Block → ℤ
  | .inl i => pairGrade (singlePair i)
  | .inr g => pairGrade (doublePair g 0)

lemma block_row_grade : ∀ i, pairGrade (rowPair i) = blockGrade (block i) := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma block_grade_distinct : ∀ (i j : Block), blockGrade i = blockGrade j → i = j := by
  decide +kernel

lemma rows_grade_ne_zero : ∀ i : Row, pairGrade (rowPair i) ≠ 0 := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
lemma rows_grade_ne_frame : ∀ (i : Row) (j : Fin 9), pairGrade (rowPair i) ≠ frameGrade j := by
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
lemma single_num_nonzero (i : Fin 20) : entryNum (singlePair i) (singlePair i) ≠ 0 := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
lemma double_num_nonzero (i : Fin 13) :
    entryNum (doublePair i 0) (doublePair i 0) * entryNum (doublePair i 1) (doublePair i 1) -
      entryNum (doublePair i 0) (doublePair i 1) * entryNum (doublePair i 1) (doublePair i 0) ≠ 0 := by
  fin_cases i <;> decide +kernel

lemma single_nonzero (i : Fin 20) : entry (singlePair i) (singlePair i) ≠ 0 := by
  intro h
  apply single_num_nonzero i
  apply (Int.cast_injective (α := ℚ))
  rw [Int.cast_zero, entryNum_eq, h, mul_zero]

lemma double_nonzero (i : Fin 13) :
    entry (doublePair i 0) (doublePair i 0) * entry (doublePair i 1) (doublePair i 1) -
      entry (doublePair i 0) (doublePair i 1) * entry (doublePair i 1) (doublePair i 0) ≠ 0 := by
  intro h
  apply double_num_nonzero i
  apply (Int.cast_injective (α := ℚ))
  simp only [Int.cast_zero, Int.cast_mul, Int.cast_sub, entryNum_eq]
  linear_combination entryDenominator ^ 2 * h
noncomputable def complexRow (i : Row) (w : Word) : ℂ :=
  complexScalar (rowCoeff (rowPair i) w)

lemma complexRow_product (i : Row) : complexRow i ∈ products 2 := by
  let V := complexModule vectorModule
  let v : Fin 8 × Fin 8 → ℂ := fun x => complexScalar (invariantVector x)
  have hV : V.typeOne 2 := by
    simpa only [complexScalar_two] using complex_typeOne vectorModule_typeOne
  have ht : V.tensor V 2 = complexModule tensorModule := by
    simpa only [complexScalar_two, V, tensorModule] using complex_tensor vectorModule vectorModule 2
  have ht₂ : (complexModule tensorModule).tensor (complexModule tensorModule) 2 =
      complexModule twoTensor := by
    simpa only [complexScalar_two, twoTensor] using complex_tensor tensorModule tensorModule 2
  have hv : (V.tensor V 2).leviFixed v := by
    rw [ht]
    exact complex_fixed invariantVector_fixed
  refine ⟨8, 8, 8, 8, V, V, V, V, hV, hV, hV, hV, v, v, (sample (rowPair i).1, sample (rowPair i).2), hv, hv, ?_⟩
  funext w
  rw [ht, ht₂]
  simp only [v, ← map_mul]
  exact (congrFun (complex_coeff twoTensor twoInvariant w) _).symm

lemma row_pairing (i : Row) (p : Expansion) :
    pairing (complexRow i) p 2 = complexScalar (pairing (rowCoeff (rowPair i)) p 2) := by
  change pairing (fun w => complexScalar (rowCoeff (rowPair i) w)) p 2 =
    complexScalar (pairing (rowCoeff (rowPair i)) p 2)
  simpa only [complexScalar_two] using complex_pairing (rowCoeff (rowPair i)) p 2

lemma row_classifying (i : Row) : complexRow i ∈ classifying 2 := by
  rw [classifying, Submodule.mem_inf, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨Submodule.subset_span (Or.inr (complexRow_product i)), ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker]
    change pairing (complexRow i) [([], ⟨1, 0, 0⟩)] 2 = 0
    rw [row_pairing, pairing_vanish_of_grade _ _ _ (rowCoeff_vanish (rowPair i)), map_zero]
    intro w c hw
    have h : (w, c) = ([], ⟨1, 0, 0⟩) := List.mem_singleton.mp hw
    rw [show w = [] from congrArg Prod.fst h]
    exact Ne.symm (rows_grade_ne_zero i)
  · intro j
    rw [LinearMap.mem_ker]
    change pairing (complexRow i) (frame j) 2 = 0
    rw [row_pairing, pairing_vanish_of_grade _ _ _ (rowCoeff_vanish (rowPair i)), map_zero]
    intro w c hw
    rw [frame_word_grade j w c hw]
    exact Ne.symm (rows_grade_ne_frame i j)

noncomputable def rowRelation (i : Row) : Index → ℂ :=
  quadraticMap 2 (complexRow i)

lemma row_mem_relations (i : Row) : rowRelation i ∈ relations 2 :=
  Submodule.mem_map.mpr ⟨complexRow i, row_classifying i, rfl⟩

lemma row_relation_apply (i : Row) (j : Index) :
    rowRelation i j = complexScalar (entry (rowPair i) j) :=
  row_pairing i (pairExpansion j)

lemma row_relation_off_block {i j : Row} (h : block i ≠ block j) :
    rowRelation i (rowPair j) = 0 := by
  rw [row_relation_apply, entry_zero, map_zero]
  rw [block_row_grade, block_row_grade]
  exact fun he => h (block_grade_distinct _ _ he.symm)

lemma single_ne (i : Fin 20) : rowRelation (.inl i) (singlePair i) ≠ 0 := by
  rw [row_relation_apply, ← map_zero complexScalar]
  exact fun h => single_nonzero i (complexScalar_inj h)

lemma double_det_ne (g : Fin 13) :
    rowRelation (.inr (g, 0)) (doublePair g 0) * rowRelation (.inr (g, 1)) (doublePair g 1) -
      rowRelation (.inr (g, 0)) (doublePair g 1) * rowRelation (.inr (g, 1)) (doublePair g 0) ≠ 0 := by
  simp only [row_relation_apply, rowPair, ← map_mul, ← map_sub]
  exact fun h => double_nonzero g (complexScalar_inj (h.trans (map_zero complexScalar).symm))

lemma eliminate_pair {a b c d x y : ℂ} (h : a * d - b * c ≠ 0)
    (h₀ : x * a + y * c = 0) (h₁ : x * b + y * d = 0) : x = 0 ∧ y = 0 := by
  have hx : x * (a * d - b * c) = 0 := by
    calc
      _ = (x * a + y * c) * d - (x * b + y * d) * c := by ring
      _ = 0 := by simp [h₀, h₁]
  have hy : y * (a * d - b * c) = 0 := by
    calc
      _ = (x * b + y * d) * a - (x * a + y * c) * b := by ring
      _ = 0 := by simp [h₀, h₁]
  exact ⟨(mul_eq_zero.mp hx).resolve_right h, (mul_eq_zero.mp hy).resolve_right h⟩

lemma row_independent : LinearIndependent ℂ rowRelation := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have he (j : Row) : ∑ r : Row, a r * rowRelation r (rowPair j) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congrFun ha (rowPair j)
  cases i with
  | inl i =>
    have h := he (.inl i)
    rw [Finset.sum_eq_single (Sum.inl i)] at h
    · exact (mul_eq_zero.mp h).resolve_right (single_ne i)
    · intro r _ hr
      have hb : block r ≠ block (.inl i) := by
        cases r with
        | inl r => simpa [block] using hr
        | inr r => simp [block]
      rw [row_relation_off_block hb, mul_zero]
    · simp
  | inr i =>
    obtain ⟨g, k⟩ := i
    have hs (l : Fin 2) :
        a (.inr (g, 0)) * rowRelation (.inr (g, 0)) (doublePair g l) +
          a (.inr (g, 1)) * rowRelation (.inr (g, 1)) (doublePair g l) = 0 := by
      have h := he (.inr (g, l))
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at h
      have hleft : (∑ i : Fin 20,
          a (.inl i) * rowRelation (.inl i) (doublePair g l)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [show rowRelation (.inl i) (doublePair g l) = 0 from
          row_relation_off_block (i := .inl i) (j := .inr (g, l)) (by simp [block]), mul_zero]
      rw [show rowPair (.inr (g, l)) = doublePair g l from rfl, hleft, zero_add] at h
      rw [Finset.sum_eq_single g] at h
      · simpa only [Fin.sum_univ_two] using h
      · intro t _ ht
        apply Finset.sum_eq_zero
        intro s _
        rw [show rowRelation (.inr (t, s)) (doublePair g l) = 0 from
          row_relation_off_block (i := .inr (t, s)) (j := .inr (g, l)) (by simpa [block]), mul_zero]
      · simp
    have hz := eliminate_pair (double_det_ne g) (hs 0) (hs 1)
    fin_cases k
    · exact hz.1
    · exact hz.2

lemma rank_lower_bound : 46 ≤ Module.finrank ℂ (relations (2 : ℂ)) := by
  let b : Row → relations (2 : ℂ) := fun i => ⟨rowRelation i, row_mem_relations i⟩
  have hb : LinearIndependent ℂ b := row_independent.of_comp (relations (2 : ℂ)).subtype
  simpa [Row] using hb.fintype_card_le_finrank

end OMA.D4Counterexample

open OMA.S_arxiv_2610_40076 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_40076.main) := by
  intro h
  have hn : ∀ n : ℕ, 0 < n → (2 : ℂ) ^ n ≠ 1 := by
    intro n hn he
    have hr : (2 : ℝ) ^ n = 1 := Complex.ofReal_injective
      (by simpa only [Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one] using he)
    exact (ne_of_gt (one_lt_pow₀ (by norm_num) hn.ne')) hr
  have hq := (h (2 : ℂ) (by norm_num) hn).1
  have hd := (relations (2 : ℂ)).finrank_quotient_add_finrank
  have ha : Module.finrank ℂ (Index → ℂ) = 81 := by
    rw [Module.finrank_pi]
    decide
  have hl := OMA.D4Counterexample.rank_lower_bound
  omega
