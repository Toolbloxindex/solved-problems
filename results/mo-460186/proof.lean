import OMAStatements.S_mo_460186

open FirstOrder Filter
open scoped BigOperators Topology

namespace OMA.SBMProof

open OMA.S_mo_460186

noncomputable def bitWeight (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

theorem bit_nonneg {q : ℝ} (h : q ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ bitWeight q b := by
  cases b <;> simp [bitWeight, h.1, sub_nonneg.mpr h.2]

theorem bit_sum (q : ℝ) : ∑ b, bitWeight q b = 1 := by
  have h : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [bitWeight]

def pairEdge {n : ℕ} (u v : Fin n) (h : u ≠ v) : Edge n :=
  if huv : u < v then ⟨(u, v), huv⟩ else
    ⟨(v, u), lt_of_le_of_ne (le_of_not_gt huv) (Ne.symm h)⟩

theorem pairEdge_adj {n : ℕ} (e : Edge n → Bool) {u v : Fin n} (h : u ≠ v) :
    (graphOfEdges e).Adj u v ↔ e (pairEdge u v h) = true := by
  by_cases huv : u < v
  · have hvu : ¬ v < u := not_lt_of_ge huv.le
    simp [pairEdge, huv, hvu, graphOfEdges, SimpleGraph.fromRel, h]
  · have hvu : v < u := lt_of_le_of_ne (le_of_not_gt huv) h.symm
    simp [pairEdge, huv, hvu, graphOfEdges, SimpleGraph.fromRel, h]

noncomputable def ew {k n : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) (a : Fin n → Fin k)
    (ij : Edge n) : Bool → ℝ :=
  bitWeight (W (a ij.val.1) (a ij.val.2))

theorem ew_pair {k n : ℕ} {W : Matrix (Fin k) (Fin k) ℝ} (hs : W.IsSymm)
    (a : Fin n → Fin k) (u v : Fin n) (h : u ≠ v) :
    ew W a (pairEdge u v h) = bitWeight (W (a u) (a v)) := by
  by_cases huv : u < v
  · simp [pairEdge, huv, ew]
  · simp [pairEdge, huv, ew, hs.apply (a u) (a v)]

noncomputable def weight {k n : ℕ} (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (a : Fin n → Fin k) (e : Edge n → Bool) : ℝ :=
  (∏ v, p (a v)) * ∏ ij, ew W a ij (e ij)

def Admissible {k d : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (c : Fin k) (τ : Fin d → Fin k) (b : Fin d → Bool) : Prop :=
  ∀ j, 0 < bitWeight (W c (τ j)) (b j)

-- An extension is required only when all its label and edge choices have positive probability.
def Good {k n : ℕ} (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (l : Fin n → Fin k) (e : Edge n → Bool) (R : ℕ) : Prop :=
  ∀ (d : Fin (R + 1)) (a : Fin d.val → Fin n), Function.Injective a →
    ∀ c, 0 < p c → ∀ b, Admissible W c (l ∘ a) b →
    ∃ v, (∀ j, v ≠ a j) ∧ l v = c ∧
      ∀ j, (graphOfEdges e).Adj v (a j) ↔ b j = true

theorem weight_nonneg {k n : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (l : Fin n → Fin k) (e : Edge n → Bool) : 0 ≤ weight p W l e := by
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => hp _)
    (Finset.prod_nonneg fun _ _ => bit_nonneg (hw _ _) _)

theorem weight_pos_label {k n : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {l : Fin n → Fin k} {e : Edge n → Bool} (hp : ∀ i, 0 ≤ p i)
    (h : 0 < weight p W l e) (v : Fin n) : 0 < p (l v) := by
  by_contra! hnv
  have hz : p (l v) = 0 := le_antisymm hnv (hp _)
  have heq : ∏ i : Fin n, p (l i) = 0 := Finset.prod_eq_zero (Finset.mem_univ v) hz
  simp [weight, heq] at h

theorem weight_pos_bit {k n : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {l : Fin n → Fin k} {e : Edge n → Bool}
    (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (h : 0 < weight p W l e)
    (ij : Edge n) : 0 < ew W l ij (e ij) := by
  by_contra! hn
  have hz : ew W l ij (e ij) = 0 := le_antisymm hn (bit_nonneg (hw _ _) _)
  have heq : ∏ i : Edge n, ew W l i (e i) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ij) hz
  simp [weight, heq] at h

def Match {k n m d : ℕ} (l : Fin n → Fin k) (l' : Fin m → Fin k)
    (e : Edge n → Bool) (e' : Edge m → Bool) (a : Fin d → Fin n) (a' : Fin d → Fin m) :
    Prop :=
  (∀ i j, a i = a j ↔ a' i = a' j) ∧
  (∀ i, l (a i) = l' (a' i)) ∧
  (∀ i j, (graphOfEdges e).Adj (a i) (a j) ↔ (graphOfEdges e').Adj (a' i) (a' j))

theorem match_swap {k n m d : ℕ} {l : Fin n → Fin k} {l' : Fin m → Fin k}
    {e : Edge n → Bool} {e' : Edge m → Bool} {a : Fin d → Fin n} {a' : Fin d → Fin m}
    (h : Match l l' e e' a a') : Match l' l e' e a' a :=
  ⟨fun i j => (h.1 i j).symm, fun i => (h.2.1 i).symm, fun i j => (h.2.2 i j).symm⟩

theorem match_snoc {k n m d : ℕ} {l : Fin n → Fin k} {l' : Fin m → Fin k}
    {e : Edge n → Bool} {e' : Edge m → Bool} {a : Fin d → Fin n} {a' : Fin d → Fin m}
    {v : Fin n} {v' : Fin m} (h : Match l l' e e' a a')
    (he : ∀ i, v = a i ↔ v' = a' i) (hc : l v = l' v')
    (ha : ∀ i, (graphOfEdges e).Adj v (a i) ↔ (graphOfEdges e').Adj v' (a' i)) :
    Match l l' e e' (Fin.snoc a v) (Fin.snoc a' v') := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa using he j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [eq_comm] using he i
      · simpa using h.1 i j
  · intro i
    exact Fin.lastCases (by simpa using hc) (fun j => by simpa using h.2.1 j) i
  · intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simpa using ha j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [SimpleGraph.adj_comm] using ha i
      · simpa using h.2.2 i j

theorem match_extend {k n m d R : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {l : Fin n → Fin k} {l' : Fin m → Fin k} {e : Edge n → Bool} {e' : Edge m → Bool}
    {a : Fin d → Fin n} {a' : Fin d → Fin m}
    (hp : ∀ i, 0 ≤ p i) (hs : W.IsSymm) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (pos : 0 < weight p W l e) (g' : Good p W l' e' R) (hd : d ≤ R)
    (h : Match l l' e e' a a') (v : Fin n) :
    ∃ v', Match l l' e e' (Fin.snoc a v) (Fin.snoc a' v') := by
  classical
  by_cases he : ∃ i, v = a i
  · obtain ⟨i, rfl⟩ := he
    exact ⟨a' i, match_snoc h (h.1 i) (h.2.1 i) (h.2.2 i)⟩
  · let s := Finset.univ.image a'
    have hcard : s.card ≤ d := (Finset.card_image_le (s := Finset.univ)).trans_eq (by simp)
    let f : Fin s.card ≃ ↥s := s.equivFin.symm
    let t : Fin s.card → Fin m := fun j => (f j).val
    have ht : Function.Injective t := fun i j hij => f.injective (Subtype.ext hij)
    have hcover (i : Fin d) : ∃ j, t j = a' i := by
      have hi : a' i ∈ s := Finset.mem_image_of_mem a' (Finset.mem_univ i)
      exact ⟨f.symm ⟨a' i, hi⟩, congrArg Subtype.val (f.apply_symm_apply _)⟩
    have hrepr (j : Fin s.card) : ∃ i, a' i = t j := by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (f j).property
      exact ⟨i, hi⟩
    choose r hr using hrepr
    have hv (j : Fin s.card) : v ≠ a (r j) := fun hv => he ⟨r j, hv⟩
    let b (j : Fin s.card) := e (pairEdge v (a (r j)) (hv j))
    have hb : Admissible W (l v) (l' ∘ t) b := by
      intro j
      have hh := weight_pos_bit hw pos (pairEdge v (a (r j)) (hv j))
      rw [ew_pair hs] at hh
      simpa only [b, Function.comp_apply, ← hr j, ← h.2.1 (r j)] using hh
    obtain ⟨v', hv', hc, ha⟩ :=
      g' ⟨s.card, Nat.lt_succ_of_le (hcard.trans hd)⟩ t ht (l v)
        (weight_pos_label hp pos v) b hb
    refine ⟨v', match_snoc h (fun i => ?_) hc.symm (fun i => ?_)⟩
    · obtain ⟨j, hj⟩ := hcover i
      exact iff_of_false (fun hv => he ⟨i, hv⟩) (hj ▸ hv' j)
    · obtain ⟨j, hj⟩ := hcover i
      have hij : a (r j) = a i := (h.1 _ _).mpr ((hr j).trans hj)
      rw [← hij, ← hj]
      exact (pairEdge_adj e (hv j)).trans (ha j).symm

def depth {d : ℕ} : Language.graph.BoundedFormula Empty d → ℕ
  | .falsum => 0
  | .equal _ _ => 0
  | .rel _ _ => 0
  | .imp f g => max (depth f) (depth g)
  | .all f => depth f + 1

theorem term_var {d : ℕ} (t : Language.graph.Term (Empty ⊕ Fin d)) :
    ∃ j : Fin d, t = .var (.inr j) := by
  cases t with
  | var x =>
    cases x with
    | inl x => exact x.elim
    | inr j => exact ⟨j, rfl⟩
  | func f ts => exact (show Empty from f).elim

set_option maxHeartbeats 600000 in
-- Matching vertex assignments agree on formulas whose quantifiers fit the extension bound.
theorem realize_match {k n m R : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    {l : Fin n → Fin k} {l' : Fin m → Fin k} {e : Edge n → Bool} {e' : Edge m → Bool}
    (hp : ∀ i, 0 ≤ p i) (hs : W.IsSymm) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (pos : 0 < weight p W l e) (pos' : 0 < weight p W l' e')
    (g : Good p W l e R) (g' : Good p W l' e' R)
    {d : ℕ} (φ : Language.graph.BoundedFormula Empty d) :
    ∀ (a : Fin d → Fin n) (a' : Fin d → Fin m), Match l l' e e' a a' →
      d + depth φ ≤ R →
      (@Language.BoundedFormula.Realize _ _ (graphStructure (graphOfEdges e)) _ _ φ Empty.elim a ↔
       @Language.BoundedFormula.Realize _ _ (graphStructure (graphOfEdges e')) _ _ φ Empty.elim a') := by
  induction φ with
  | falsum => intro a a' h hb; exact Iff.rfl
  | equal t u =>
    obtain ⟨i, rfl⟩ := term_var t
    obtain ⟨j, rfl⟩ := term_var u
    intro a a' h _
    exact h.1 i j
  | rel r ts =>
    cases r
    obtain ⟨i, hi⟩ := term_var (ts 0)
    obtain ⟨j, hj⟩ := term_var (ts 1)
    intro a a' h _
    change (graphOfEdges e).Adj
      (@Language.Term.realize _ _ (graphStructure (graphOfEdges e)) _
        (Sum.elim Empty.elim a) (ts 0))
      (@Language.Term.realize _ _ (graphStructure (graphOfEdges e)) _
        (Sum.elim Empty.elim a) (ts 1)) ↔
      (graphOfEdges e').Adj
      (@Language.Term.realize _ _ (graphStructure (graphOfEdges e')) _
        (Sum.elim Empty.elim a') (ts 0))
      (@Language.Term.realize _ _ (graphStructure (graphOfEdges e')) _
        (Sum.elim Empty.elim a') (ts 1))
    rw [hi, hj]
    exact h.2.2 i j
  | imp f g ihf ihg =>
    intro a a' h hb
    have hf := ihf a a' h (by simp only [depth] at hb; omega)
    have hg := ihg a a' h (by simp only [depth] at hb; omega)
    simp only [Language.BoundedFormula.realize_imp, hf, hg]
  | @all d f ih =>
    intro a a' h hb
    simp only [Language.BoundedFormula.realize_all]
    have hb' : (d + 1) + depth f ≤ R := by simp only [depth] at hb; omega
    have hd : d ≤ R := by simp only [depth] at hb; omega
    constructor
    · intro hφ v'
      obtain ⟨v, hm⟩ := match_extend hp hs hw pos' g hd (match_swap h) v'
      exact (ih _ _ (match_swap hm) hb').mp (hφ v)
    · intro hφ v
      obtain ⟨v', hm⟩ := match_extend hp hs hw pos g' hd h v
      exact (ih _ _ hm hb').mpr (hφ v')

noncomputable def piAvg {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (w : I → B → ℝ) (f : (I → B) → ℝ) : ℝ :=
  ∑ x, (∏ i, w i (x i)) * f x

theorem piAvg_prod {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (w f : I → B → ℝ) :
    piAvg w (fun x => ∏ i, f i (x i)) = ∏ i, ∑ b, w i b * f i b := by
  classical
  unfold piAvg
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.prod_mul_distrib]

theorem piAvg_one {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {w : I → B → ℝ} (hw : ∀ i, ∑ b, w i b = 1) :
    piAvg w (fun _ => 1) = 1 := by
  simpa only [Finset.prod_const_one, mul_one, hw] using
    (piAvg_prod w (fun _ _ => 1))

theorem piAvg_sub {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (w : I → B → ℝ) (f g : (I → B) → ℝ) :
    piAvg w (fun x => f x - g x) = piAvg w f - piAvg w g := by
  simp only [piAvg, mul_sub, Finset.sum_sub_distrib]

theorem piAvg_mono {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] {w : I → B → ℝ}
    (hw : ∀ i b, 0 ≤ w i b) {f g : (I → B) → ℝ} (h : ∀ x, f x ≤ g x) :
    piAvg w f ≤ piAvg w g :=
  Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (Finset.prod_nonneg fun i _ => hw i (x i))

-- Split a finite product distribution into the coordinates in a predicate and its complement.
theorem avg_partition {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    (P : I → Prop) [DecidablePred P] (w : I → B → ℝ)
    (f : (Subtype P → B) → ℝ) (g : ({i // ¬ P i} → B) → ℝ) :
    piAvg w (fun x => f (fun i => x i.val) * g (fun i => x i.val)) =
    piAvg (fun i : Subtype P => w i.val) f *
      piAvg (fun i : {i // ¬ P i} => w i.val) g := by
  classical
  let eqv := Equiv.piEquivPiSubtypeProd P (fun _ => B)
  unfold piAvg
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  let prodTerm (xy : (Subtype P → B) × ({i // ¬ P i} → B)) : ℝ :=
    ((∏ i : Subtype P, w i.val (xy.1 i)) * f xy.1) *
      ((∏ i : {i // ¬ P i}, w i.val (xy.2 i)) * g xy.2)
  change _ = ∑ x, ∑ y, prodTerm (x, y)
  rw [← Fintype.sum_prod_type prodTerm]
  refine Fintype.sum_equiv eqv _ _ (fun x => ?_)
  change (∏ i, w i (x i)) * (f (fun i => x i.val) * g (fun i => x i.val)) =
    ((∏ i : Subtype P, w i.val (x i.val)) * f (fun i => x i.val)) *
      ((∏ i : {i // ¬ P i}, w i.val (x i.val)) * g (fun i => x i.val))
  rw [← Finset.prod_subtype (p := P) (Finset.univ.filter P) (by simp)
      (fun i => w i (x i)),
    ← Finset.prod_subtype (p := fun i => ¬ P i) (Finset.univ.filter (fun i => ¬ P i))
      (by simp) (fun i => w i (x i))]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ P (fun i => w i (x i))]
  ring

theorem piAvg_indep_pair {I B : Type} [Fintype I] [DecidableEq I] [Fintype B] [Nonempty B]
    {w : I → B → ℝ} (hw : ∀ i, ∑ b, w i b = 1)
    (P : I → Prop) (f g : (I → B) → ℝ)
    (hf : ∀ x y, (∀ i, P i → x i = y i) → f x = f y)
    (hg : ∀ x y, (∀ i, ¬ P i → x i = y i) → g x = g y) :
    piAvg w (fun x => f x * g x) = piAvg w f * piAvg w g := by
  classical
  let b₀ : B := Classical.choice inferInstance
  let f' (y : Subtype P → B) := f fun i => if h : P i then y ⟨i, h⟩ else b₀
  let g' (y : {i // ¬ P i} → B) := g fun i => if h : ¬ P i then y ⟨i, h⟩ else b₀
  have ef (x : I → B) : f x = f' (fun i => x i.val) :=
    hf _ _ fun i hi => by simp [hi]
  have eg (x : I → B) : g x = g' (fun i => x i.val) :=
    hg _ _ fun i hi => by simp [hi]
  have pf := avg_partition P w f' (fun _ => 1)
  have pg := avg_partition P w (fun _ => 1) g'
  rw [piAvg_one (fun i : {i // ¬ P i} => hw i.val), mul_one] at pf
  rw [piAvg_one (fun i : Subtype P => hw i.val), one_mul] at pg
  simp only [mul_one, ← ef] at pf
  simp only [one_mul, ← eg] at pg
  calc
    _ = piAvg w (fun x => f' (fun i => x i.val) * g' (fun i => x i.val)) := by
      exact congrArg (piAvg w) (funext fun x => congrArg₂ (· * ·) (ef x) (eg x))
    _ = _ := by rw [avg_partition, pf, pg]

theorem piAvg_indep {I B J : Type} [Fintype I] [DecidableEq I] [Fintype B] [Nonempty B]
    {w : I → B → ℝ} (hw : ∀ i, ∑ b, w i b = 1)
    (S : J → I → Prop) (f : J → (I → B) → ℝ)
    (hf : ∀ j x y, (∀ i, S j i → x i = y i) → f j x = f j y)
    (hd : ∀ j k, j ≠ k → ∀ i, S j i → ¬ S k i) (s : Finset J) :
    piAvg w (fun x => ∏ j ∈ s, f j x) = ∏ j ∈ s, piAvg w (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using piAvg_one hw
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    rw [piAvg_indep_pair hw (S j) _ _ (hf j) ?_, ih]
    intro x y he
    refine Finset.prod_congr rfl fun k hk => hf k x y fun i hi => he i ?_
    exact fun hj' => hd j k (fun h => hj (h ▸ hk)) i hj' hi

noncomputable def ind (P : Prop) : ℝ := letI := Classical.propDecidable P; if P then 1 else 0

theorem ind_nonneg (P : Prop) : 0 ≤ ind P := by
  classical
  by_cases h : P <;> simp [ind, h]

theorem ind_not (P : Prop) : ind (¬ P) = 1 - ind P := by
  classical
  by_cases h : P <;> simp [ind, h]

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

theorem ind_congr {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := congrArg ind (propext h)

theorem ind_forall_finset {J : Type} (P : J → Prop) (s : Finset J) :
    ind (∀ j ∈ s, P j) = ∏ j ∈ s, ind (P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ind]
  | @insert j s hj ih => rw [Finset.forall_mem_insert, ind_and, Finset.prod_insert hj, ih]

theorem ind_forall {J : Type} [Fintype J] (P : J → Prop) :
    ind (∀ j, P j) = ∏ j, ind (P j) := by
  simpa using ind_forall_finset P Finset.univ

theorem piAvg_coord {I B : Type} [Fintype I] [DecidableEq I] [Fintype B]
    {w : I → B → ℝ} (hw : ∀ i, ∑ b, w i b = 1) (i : I) (b : B) :
    piAvg w (fun x => ind (x i = b)) = w i b := by
  classical
  let f (j : I) (y : B) := if j = i then ind (y = b) else 1
  have hpoint (x : I → B) : (∏ j, f j (x j)) = ind (x i = b) := by
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [f, hj]) (by simp)]
    simp [f]
  simp_rw [← hpoint]
  rw [piAvg_prod, Finset.prod_eq_single i
    (fun j _ hj => by simp [f, hj, hw]) (by simp)]
  simp only [f, if_pos rfl, ind, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem piAvg_coords {I B J : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype J] [Nonempty B]
    {w : I → B → ℝ} (hw : ∀ i, ∑ b, w i b = 1)
    (f : J → I) (hf : Function.Injective f) (b : J → B) :
    piAvg w (fun x => ind (∀ j, x (f j) = b j)) = ∏ j, w (f j) (b j) := by
  simp_rw [ind_forall]
  rw [piAvg_indep hw (fun j i => i = f j) (fun j x => ind (x (f j) = b j))
    (fun j x y h => by rw [h _ rfl])
    (fun j k h i hij hik => h (hf (hij.symm.trans hik)))]
  exact Finset.prod_congr rfl fun j _ => piAvg_coord hw (f j) (b j)

theorem pairEdge_ends {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    ((pairEdge u v h).val.1 = u ∧ (pairEdge u v h).val.2 = v) ∨
    ((pairEdge u v h).val.1 = v ∧ (pairEdge u v h).val.2 = u) := by
  by_cases huv : u < v <;> simp [pairEdge, huv]

theorem pairEdge_injective {n d : ℕ} {a : Fin d → Fin n} (ha : Function.Injective a)
    (v : Fin n) (hv : ∀ j, v ≠ a j) :
    Function.Injective (fun j => pairEdge v (a j) (hv j)) := by
  intro i j h
  apply ha
  change pairEdge v (a i) (hv i) = pairEdge v (a j) (hv j) at h
  have h₁ := pairEdge_ends v (a i) (hv i)
  have h₂ := pairEdge_ends v (a j) (hv j)
  rw [h] at h₁
  have hi := hv i
  have hj := hv j
  grind

theorem pairEdge_disjoint {n d : ℕ} {a : Fin d → Fin n} {u v : Fin n}
    (huv : u ≠ v) (hu : ∀ j, u ≠ a j) (hv : ∀ j, v ≠ a j)
    (i j : Fin d) : pairEdge u (a i) (hu i) ≠ pairEdge v (a j) (hv j) := by
  intro he
  have h₁ := pairEdge_ends u (a i) (hu i)
  have h₂ := pairEdge_ends v (a j) (hv j)
  rw [he] at h₁
  have hi := hv i
  have hj := hu j
  grind

noncomputable def jointAvg {k n : ℕ} (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (f : (Fin n → Fin k) → (Edge n → Bool) → ℝ) : ℝ :=
  piAvg (fun _ => p) fun l => piAvg (ew W l) (f l)

theorem joint_mono {k n : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin n → Fin k) → (Edge n → Bool) → ℝ} (h : ∀ l e, f l e ≤ g l e) :
    jointAvg p W f ≤ jointAvg p W g :=
  piAvg_mono (fun _ => hp) fun l => piAvg_mono (fun _ _ => bit_nonneg (hw _ _) _) (h l)

theorem joint_one {k n : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hp : ∑ i, p i = 1) :
    jointAvg (n := n) p W (fun _ _ => 1) = 1 := by
  unfold jointAvg
  simp only [piAvg_one (w := ew W _) (fun _ => bit_sum _)]
  exact piAvg_one (fun _ => hp)

theorem joint_sub {k n : ℕ} (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (f g : (Fin n → Fin k) → (Edge n → Bool) → ℝ) :
    jointAvg p W (fun l e => f l e - g l e) = jointAvg p W f - jointAvg p W g := by
  simp only [jointAvg, piAvg_sub]

theorem piAvg_sum {I B J : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype J]
    (w : I → B → ℝ) (f : J → (I → B) → ℝ) :
    piAvg w (fun x => ∑ j, f j x) = ∑ j, piAvg w (f j) := by
  unfold piAvg
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem joint_union {k n : ℕ} {J : Type} [Fintype J]
    {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (P : J → (Fin n → Fin k) → (Edge n → Bool) → Prop) :
    jointAvg p W (fun l e => ind (∃ j, P j l e)) ≤
      ∑ j, jointAvg p W (fun l e => ind (P j l e)) := by
  classical
  calc
    _ ≤ jointAvg p W (fun l e => ∑ j, ind (P j l e)) := by
      apply joint_mono hp hw
      intro l e
      by_cases h : ∃ j, P j l e
      · obtain ⟨j, hj⟩ := h
        have hle := Finset.single_le_sum (f := fun j => ind (P j l e))
          (fun a _ => ind_nonneg (P a l e)) (Finset.mem_univ j)
        simpa [ind, hj, show ∃ j, P j l e from ⟨j, hj⟩] using hle
      · simpa only [ind, if_neg h] using
          (Finset.sum_nonneg fun j _ => ind_nonneg (P j l e))
    _ = _ := by simp only [jointAvg, piAvg_sum]

abbrev Request (k n R : ℕ) :=
  Σ d : Fin (R + 1), (Fin d.val → Fin n) × (Fin d.val → Fin k) × Fin k × (Fin d.val → Bool)

def Bad {k n R : ℕ} (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (r : Request k n R) (l : Fin n → Fin k) (e : Edge n → Bool) : Prop :=
  let ⟨_, a, τ, c, b⟩ := r
  Function.Injective a ∧ 0 < p c ∧ Admissible W c τ b ∧ (∀ j, l (a j) = τ j) ∧
    ¬ ∃ v, (∀ j, v ≠ a j) ∧ l v = c ∧
      ∀ j, (graphOfEdges e).Adj v (a j) ↔ b j = true

theorem not_good_iff {k n R : ℕ} (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (l : Fin n → Fin k) (e : Edge n → Bool) :
    ¬ Good p W l e R ↔ ∃ r : Request k n R, Bad p W r l e := by
  classical
  constructor
  · intro hn
    by_contra hb
    apply hn
    intro d a ha c hc b hpat
    by_contra hno
    exact hb ⟨⟨d, a, l ∘ a, c, b⟩, ha, hc, hpat, fun _ => rfl, hno⟩
  · rintro ⟨⟨d, a, τ, c, b⟩, ha, hc, hpat, hτ, hno⟩ hg
    exact hno (hg d a ha c hc b (by simpa only [show l ∘ a = τ from funext hτ] using hpat))

-- With the labels fixed, different candidates use disjoint sets of edges to the tuple.
theorem absent_edges {k n d : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hs : W.IsSymm) (l : Fin n → Fin k) {a : Fin d → Fin n}
    (ha : Function.Injective a) (c : Fin k) (b : Fin d → Bool) :
    piAvg (ew W l) (fun e => ind (¬ ∃ v, (∀ j, v ≠ a j) ∧ l v = c ∧
      ∀ j, (graphOfEdges e).Adj v (a j) ↔ b j = true)) =
    ∏ v : {v : Fin n // ∀ j, v ≠ a j}, if l v.val = c then
      1 - ∏ j, bitWeight (W c (l (a j))) (b j) else 1 := by
  classical
  let V := {v : Fin n // ∀ j, v ≠ a j}
  let link (v : V) (j : Fin d) := pairEdge v.val (a j) (v.property j)
  let hit (v : V) (e : Edge n → Bool) := l v.val = c ∧ ∀ j, e (link v j) = b j
  have hevent (e : Edge n → Bool) :
      (¬ ∃ v, (∀ j, v ≠ a j) ∧ l v = c ∧
          ∀ j, (graphOfEdges e).Adj v (a j) ↔ b j = true) ↔
      ∀ v, ¬ hit v e := by
    have hh (v : V) (j : Fin d) :
        ((graphOfEdges e).Adj v.val (a j) ↔ b j = true) ↔ e (link v j) = b j := by
      rw [pairEdge_adj e (v.property j)]
      cases e (link v j) <;> cases b j <;> simp
    constructor
    · intro hn v hv
      exact hn ⟨v.val, v.property, hv.1, fun j => (hh v j).mpr (hv.2 j)⟩
    · rintro hn ⟨v, hv, hl, hAdj⟩
      exact hn ⟨v, hv⟩ ⟨hl, fun j => (hh ⟨v, hv⟩ j).mp (hAdj j)⟩
  have hprod (e : Edge n → Bool) := (ind_congr (hevent e)).trans
    (ind_forall (fun v => ¬ hit v e))
  simp_rw [hprod]
  have hnorm : ∀ ij, ∑ z, ew W l ij z = 1 := fun ij => bit_sum _
  rw [piAvg_indep hnorm (fun v ij => ∃ j, ij = link v j) (fun v e => ind (¬ hit v e))]
  · refine Finset.prod_congr rfl fun v _ => ?_
    have hhit (e : Edge n → Bool) : ind (¬ hit v e) =
        if l v.val = c then 1 - ind (∀ j, e (link v j) = b j) else 1 := by
      by_cases h : l v.val = c
      · rw [if_pos h]
        have he : hit v e ↔ ∀ j, e (link v j) = b j := by simp only [hit, h, true_and]
        exact (ind_congr (not_congr he)).trans (ind_not _)
      · rw [if_neg h]
        have hn : ¬ hit v e := fun he => h he.1
        simp [ind, hn]
    simp_rw [hhit]
    split_ifs with h
    · rw [piAvg_sub, piAvg_one hnorm,
        piAvg_coords hnorm (link v) (pairEdge_injective ha v.val v.property) b]
      simp only [link, ew_pair hs, h]
    · exact piAvg_one hnorm
  · intro v e e' h
    apply ind_congr
    simp only [hit, h _ ⟨_, rfl⟩]
  · rintro u v huv ij ⟨i, hi⟩ ⟨j, hj⟩
    exact pairEdge_disjoint (fun h => huv (Subtype.ext h)) u.property v.property i j
      (hi.symm.trans hj)

theorem outside_card {n d : ℕ} {a : Fin d → Fin n} (ha : Function.Injective a) :
    Fintype.card {v : Fin n // ∀ j, v ≠ a j} = n - d := by
  classical
  let s := Finset.univ.image a
  have hs : s.card = d := by
    simp [s, Finset.card_image_of_injective _ ha]
  have eqv : {v : Fin n // ∀ j, v ≠ a j} ≃ ↥(sᶜ : Finset (Fin n)) :=
    Equiv.subtypeEquivRight fun v => by simp [s, Finset.mem_image, eq_comm]
  rw [Fintype.card_congr eqv, Fintype.card_coe, Finset.card_compl, hs, Fintype.card_fin]

-- Average the conditional failure bound over the independent vertex labels.
theorem trial_bound {k n R : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hs : W.IsSymm)
    (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    {β : ℝ} (hβ : 0 < β) (hβ₁ : β ≤ 1 / 2)
    (hpl : ∀ c, 0 < p c → β ≤ p c)
    (hwl : ∀ i j b, 0 < bitWeight (W i j) b → β ≤ bitWeight (W i j) b)
    (r : Request k n R) :
    jointAvg p W (fun l e => ind (Bad p W r l e)) ≤ (1 - β ^ (R + 1)) ^ (n - R) := by
  classical
  rcases r with ⟨d, a, τ, c, b⟩
  have hd : d.val ≤ R := Nat.le_of_lt_succ d.isLt
  have hδ : 0 ≤ β ^ R := pow_nonneg hβ.le _
  have hδ₁ : β ^ R ≤ 1 := pow_le_one₀ hβ.le (by linarith)
  have hpc : p c ≤ 1 := by
    rw [← ht]
    exact Finset.single_le_sum (fun i _ => hp i) (Finset.mem_univ c)
  have hbase : 0 ≤ 1 - β ^ (R + 1) := by
    exact sub_nonneg.mpr (pow_le_one₀ hβ.le (by linarith))
  by_cases hvalid : Function.Injective a ∧ 0 < p c ∧ Admissible W c τ b
  · obtain ⟨ha, hc, hb⟩ := hvalid
    let V := {v : Fin n // ∀ j, v ≠ a j}
    let f (z : Fin k) : ℝ := if z = c then 1 - β ^ R else 1
    have hf (z : Fin k) : 0 ≤ f z := by
      by_cases hz : z = c <;> simp [f, hz, sub_nonneg.mpr hδ₁]
    have hpat : β ^ R ≤ ∏ j, bitWeight (W c (τ j)) (b j) := by
      calc
        β ^ R ≤ β ^ d.val := pow_le_pow_of_le_one hβ.le (by linarith) hd
        _ = ∏ _j : Fin d.val, β := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => hβ.le) (fun j _ => hwl _ _ _ (hb j))
    have hedges (l : Fin n → Fin k) :
        piAvg (ew W l) (fun e => ind (Bad p W ⟨d, a, τ, c, b⟩ l e)) ≤
          ∏ v : V, f (l v.val) := by
      by_cases hτ : ∀ j, l (a j) = τ j
      · have heq (e : Edge n → Bool) :
            Bad p W ⟨d, a, τ, c, b⟩ l e ↔
              ¬ ∃ v, (∀ j, v ≠ a j) ∧ l v = c ∧
                ∀ j, (graphOfEdges e).Adj v (a j) ↔ b j = true := by
          exact ⟨fun h => h.2.2.2.2, fun h => ⟨ha, hc, hb, hτ, h⟩⟩
        simp_rw [heq, absent_edges hs l ha, hτ]
        apply Finset.prod_le_prod
        · intro v _
          by_cases h : l v.val = c
          · simp only [if_pos h]
            apply sub_nonneg.mpr
            exact Finset.prod_le_one (fun j _ => bit_nonneg (hw _ _) _) (fun j _ => by
              cases b j <;> simp [bitWeight, (hw c (τ j)).2, (hw c (τ j)).1])
          · simp [h]
        · intro v _
          by_cases h : l v.val = c
          · simp only [f, if_pos h]
            exact sub_le_sub_left hpat _
          · simp [f, h]
      · have hnot (e : Edge n → Bool) : ¬ Bad p W ⟨d, a, τ, c, b⟩ l e :=
          fun h => hτ h.2.2.2.1
        simp only [ind, hnot, if_false, piAvg, mul_zero, Finset.sum_const_zero]
        exact Finset.prod_nonneg fun v _ => hf (l v.val)
    have hsum : ∑ z, p z * f z = 1 - p c * β ^ R := by
      have hf' (z : Fin k) : p z * f z = p z - if z = c then p c * β ^ R else 0 := by
        by_cases hz : z = c
        · subst z
          simp [f, mul_sub]
        · simp [f, hz]
      simp [hf', Finset.sum_sub_distrib, ht]
    let F (v : Fin n) (z : Fin k) := if (∀ j, v ≠ a j) then f z else 1
    have hF (l : Fin n → Fin k) :
        (∏ v : V, f (l v.val)) = ∏ v, F v (l v) := by
      rw [← Finset.prod_subtype (p := fun v : Fin n => ∀ j, v ≠ a j)
        (Finset.univ.filter fun v => ∀ j, v ≠ a j) (by simp) (fun v => f (l v))]
      exact Finset.prod_filter _ _
    have hmean (v : Fin n) :
        (∑ z, p z * F v z) = if (∀ j, v ≠ a j) then 1 - p c * β ^ R else 1 := by
      by_cases hv : ∀ j, v ≠ a j <;> simp [F, hv, hsum, ht]
    calc
      _ ≤ piAvg (fun _ => p) (fun l => ∏ v : V, f (l v.val)) :=
        piAvg_mono (fun _ => hp) hedges
      _ = (1 - p c * β ^ R) ^ (n - d.val) := by
        simp_rw [hF, piAvg_prod, hmean]
        rw [← Finset.prod_filter,
          Finset.prod_subtype (p := fun v : Fin n => ∀ j, v ≠ a j) _ (by simp)
            (fun _ => 1 - p c * β ^ R), Finset.prod_const, Finset.card_univ, outside_card ha]
      _ ≤ (1 - β ^ (R + 1)) ^ (n - d.val) := by
        apply pow_le_pow_left₀
        · exact sub_nonneg.mpr (mul_le_one₀ hpc hδ hδ₁)
        · rw [pow_succ, mul_comm (β ^ R)]
          exact sub_le_sub_left (mul_le_mul_of_nonneg_right (hpl c hc) hδ) _
      _ ≤ _ := pow_le_pow_of_le_one hbase (sub_le_self _ (pow_nonneg hβ.le _)) (Nat.sub_le_sub_left hd n)
  · have hnot (l : Fin n → Fin k) (e : Edge n → Bool) :
        ¬ Bad p W ⟨d, a, τ, c, b⟩ l e := fun h => hvalid ⟨h.1, h.2.1, h.2.2.1⟩
    simp only [ind, hnot, if_false, jointAvg, piAvg, mul_zero, Finset.sum_const_zero]
    exact pow_nonneg hbase _

theorem positive_lower {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ)
    (W : Matrix (Fin k) (Fin k) ℝ) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 2 ∧
      (∀ c, 0 < p c → β ≤ p c) ∧
      (∀ i j b, 0 < bitWeight (W i j) b → β ≤ bitWeight (W i j) b) := by
  classical
  let I := Fin k ⊕ Fin k × Fin k × Bool
  let g : I → ℝ := Sum.elim p fun t => bitWeight (W t.1 t.2.1) t.2.2
  let f (i : I) := if 0 < g i then min (1 / 2 : ℝ) (g i) else 1 / 2
  have hne : (Finset.univ : Finset I).Nonempty :=
    ⟨Sum.inl ⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hmin⟩ := Finset.exists_min_image _ f hne
  have hb (j : I) (hj : 0 < g j) : f i ≤ g j :=
    (hmin j (Finset.mem_univ j)).trans (by simpa [f, hj] using
      (min_le_right (1 / 2 : ℝ) (g j)))
  refine ⟨f i, ?_, ?_, fun c hc => hb (.inl c) hc, fun j l b hj => hb (.inr (j, l, b)) hj⟩
  · by_cases hi : 0 < g i
    · simpa [f, hi] using (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hi)
    · simp [f, hi]
  · by_cases hi : 0 < g i <;> simp [f, hi]

theorem request_bound (k n R : ℕ) (hk : 0 < k) (hn : 0 < n) :
    (Fintype.card (Request k n R) : ℝ) ≤
      ((R + 1 : ℕ) : ℝ) * ((k : ℝ) ^ R * k * (2 : ℝ) ^ R) * (n : ℝ) ^ R := by
  classical
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  push_cast
  calc
    _ ≤ ∑ _d : Fin (R + 1), (n : ℝ) ^ R * ((k : ℝ) ^ R * (k * (2 : ℝ) ^ R)) := by
      apply Finset.sum_le_sum
      intro d _
      have hd : d.val ≤ R := Nat.le_of_lt_succ d.isLt
      gcongr <;> norm_num
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem poly_geom (R : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ R) * r ^ (n + 1 - R)) atTop (𝓝 0) := by
  let a := -Real.log r
  have ha : 0 < a := neg_pos.mpr (Real.log_neg hr hr')
  have htop : Tendsto (fun n : ℕ => a * ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (b / a)
    filter_upwards [eventually_ge_atTop M] with n hn
    have hh : b / a ≤ ((n + 1 : ℕ) : ℝ) :=
      hM.trans (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    simpa only [mul_comm] using (div_le_iff₀ ha).mp hh
  have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero R).comp htop).const_mul
    (1 / (a ^ R * r ^ R))
  rw [mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop R] with n hn
  have he : Real.exp (-(a * ((n + 1 : ℕ) : ℝ))) = r ^ (n + 1) := by
    rw [show -(a * ((n + 1 : ℕ) : ℝ)) = ((n + 1 : ℕ) : ℝ) * Real.log r by simp [a, mul_comm],
      Real.exp_nat_mul, Real.exp_log hr]
  have hp : r ^ (n + 1) = r ^ (n + 1 - R) * r ^ R := by
    rw [← pow_add, Nat.sub_add_cancel (hn.trans (Nat.le_succ n))]
  simp only [Function.comp_apply, mul_pow, he, hp]
  field_simp [ne_of_gt ha, ne_of_gt hr]

theorem joint_nonneg {k n : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    {f : (Fin n → Fin k) → (Edge n → Bool) → ℝ} (h : ∀ l e, 0 ≤ f l e) :
    0 ≤ jointAvg p W f := by
  simpa only [jointAvg, piAvg, mul_zero, Finset.sum_const_zero] using
    (joint_mono hp hw (f := fun _ _ => 0) h)

theorem bad_limit {k : ℕ} (hk : 0 < k) {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1) (hs : W.IsSymm)
    (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (R : ℕ) :
    Tendsto (fun n : ℕ => jointAvg (n := n + 1) p W (fun l e => ind (¬ Good p W l e R)))
      atTop (𝓝 0) := by
  obtain ⟨β, hβ, hb, hpl, hwl⟩ := positive_lower hk p W
  let r := 1 - β ^ (R + 1)
  have hr : 0 < r := sub_pos.mpr (pow_lt_one₀ hβ.le (by linarith) (Nat.succ_ne_zero R))
  have hr' : r < 1 := sub_lt_self _ (pow_pos hβ _)
  let C := ((R + 1 : ℕ) : ℝ) * ((k : ℝ) ^ R * k * (2 : ℝ) ^ R)
  have htend : Tendsto (fun n : ℕ => C * ((((n + 1 : ℕ) : ℝ) ^ R) * r ^ (n + 1 - R)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (poly_geom R hr hr').const_mul C
  refine squeeze_zero' (.of_forall (fun n => joint_nonneg hp hw (fun l e => ind_nonneg _)))
    (.of_forall fun n => ?_) htend
  simp_rw [not_good_iff p W]
  calc
    _ ≤ ∑ j : Request k (n + 1) R, jointAvg p W (fun l e => ind (Bad p W j l e)) :=
      joint_union hp hw (Bad p W)
    _ ≤ ∑ _j : Request k (n + 1) R, r ^ (n + 1 - R) :=
      Finset.sum_le_sum fun j _ => trial_bound hp ht hs hw hβ hb hpl hwl j
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (request_bound k (n + 1) R hk (Nat.succ_pos n))
        (pow_nonneg hr.le _)

def Truth {n : ℕ} (e : Edge n → Bool) (φ : Language.graph.Sentence) : Prop :=
  @Language.Sentence.Realize _ (Fin n) (graphStructure (graphOfEdges e)) φ

theorem truth_eq_joint {k n : ℕ} (p : Fin k → ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (φ : Language.graph.Sentence) :
    sbmSentenceProbability n p W φ = jointAvg (n := n) p W (fun _ e => ind (Truth e φ)) := by
  classical
  unfold sbmSentenceProbability sbmEventProbability jointAvg piAvg
  refine Finset.sum_congr rfl fun l _ => congrArg ((∏ v, p (l v)) * ·) ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : Truth e φ
  · have he := h
    unfold Truth at he
    simp [ind, ew, bitWeight, h, he]
  · have he := h
    unfold Truth at he
    simp [ind, h, he]

theorem joint_mono_pos {k n : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    {f g : (Fin n → Fin k) → (Edge n → Bool) → ℝ}
    (h : ∀ l e, 0 < weight p W l e → f l e ≤ g l e) :
    jointAvg p W f ≤ jointAvg p W g := by
  unfold jointAvg piAvg
  simp only [Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun e _ => ?_
  change weight p W l e * f l e ≤ weight p W l e * g l e
  rcases (weight_nonneg hp hw l e).eq_or_lt with hz | hz
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (h l e hz) hz.le

theorem truth_agree {k n m : ℕ} {p : Fin k → ℝ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : W.IsSymm) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1)
    (φ : Language.graph.Sentence) {l : Fin n → Fin k} {l' : Fin m → Fin k}
    {e : Edge n → Bool} {e' : Edge m → Bool}
    (h : 0 < weight p W l e) (h' : 0 < weight p W l' e')
    (g : Good p W l e (depth φ)) (g' : Good p W l' e' (depth φ)) :
    Truth e φ ↔ Truth e' φ := by
  let a : Fin 0 → Fin n := default
  let a' : Fin 0 → Fin m := default
  have hm : Match l l' e e' a a' :=
    ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have hφ := realize_match hp hs hw h h' g g' φ a a' hm (by simp)
  have hv : (default : Empty → Fin n) = Empty.elim := Subsingleton.elim _ _
  have hv' : (default : Empty → Fin m) = Empty.elim := Subsingleton.elim _ _
  simpa only [Truth, Language.Sentence.Realize, Language.Formula.Realize, hv, hv'] using hφ

theorem event_limit_zero {k : ℕ} (hk : 0 < k) {p : Fin k → ℝ}
    {W : Matrix (Fin k) (Fin k) ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (hs : W.IsSymm) (hw : ∀ i j, W i j ∈ Set.Icc (0 : ℝ) 1) (R : ℕ)
    (P : ∀ n, (Edge n → Bool) → Prop)
    (h : ∀ n l e, 0 < weight p W l e → Good p W l e R → ¬ P n e) :
    Tendsto (fun n : ℕ => jointAvg (n := n + 1) p W (fun _ e => ind (P (n + 1) e)))
      atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun n => joint_nonneg hp hw (fun l e => ind_nonneg _))
    (.of_forall fun n => ?_) (bad_limit hk hp ht hs hw R)
  apply joint_mono_pos hp hw
  intro l e pos
  classical
  by_cases hg : Good p W l e R
  · simp [ind, hg, h _ l e pos hg]
  · by_cases he : P (n + 1) e <;> simp [ind, hg, he]

end OMA.SBMProof

open OMA.SBMProof in
theorem OMA.solution : type_of% @OMA.S_mo_460186.main := by
  intro k hk p hp W hW φ
  classical
  by_cases h : ∃ (m : ℕ) (l : Fin m → Fin k) (e : OMA.S_mo_460186.Edge m → Bool),
      0 < weight p W l e ∧ Good p W l e (depth φ) ∧ Truth e φ
  · obtain ⟨m, l', e', pos', hg', hφ⟩ := h
    refine ⟨1, Or.inr rfl, ?_⟩
    have hz := event_limit_zero hk hp.1 hp.2 hW.1 hW.2 (depth φ) (fun _ e => ¬ Truth e φ)
      (fun n l e pos hg hn => hn ((truth_agree hp.1 hW.1 hW.2 φ pos pos' hg hg').mpr hφ))
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have ht := hc.sub hz
    rw [sub_zero] at ht
    refine ht.congr (fun n => ?_)
    rw [truth_eq_joint]
    simp only [ind_not, joint_sub, joint_one hp.2, sub_sub_cancel]
  · refine ⟨0, Or.inl rfl, ?_⟩
    have hz := event_limit_zero hk hp.1 hp.2 hW.1 hW.2 (depth φ) (fun _ e => Truth e φ)
      (fun n l e pos hg hφ => h ⟨n, l, e, pos, hg, hφ⟩)
    simpa only [truth_eq_joint] using hz
