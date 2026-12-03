import OMAStatements.S_mo_426077

open Filter
open OMA.S_mo_426077

namespace OMA.Mo426077

universe u v w

abbrev Tag := Set (ℕ × ℕ)

abbrev lowerRel : Tag → Tag → Prop := WellOrderingRel

theorem lowerWf : WellFounded lowerRel := IsWellFounded.wf

noncomputable def lowerStep (s : Tag)
    (previous : (t : Tag) → lowerRel t s → Type u) : Type u :=
  PUnit ⊕ Σ t : {t : Tag // lowerRel t s}, (ℕ → Set (ℕ → previous t.1 t.2))

noncomputable def Lower (s : Tag) : Type u := lowerWf.fix lowerStep s

abbrev Fiber (s : Tag) : Type u := ℕ → Set (ℕ → Lower.{u} s)

noncomputable def lowerBase (s : Tag) : Lower.{u} s :=
  (Equiv.cast (WellFounded.fix_eq lowerWf lowerStep s).symm) (Sum.inl PUnit.unit)

noncomputable def lowerIn {t s : Tag} (h : lowerRel t s) (a : Fiber.{u} t) : Lower.{u} s :=
  (Equiv.cast (WellFounded.fix_eq lowerWf lowerStep s).symm) (Sum.inr ⟨⟨t, h⟩, a⟩)

theorem lowerIn_injective {t s : Tag} (h : lowerRel t s) :
    Function.Injective (lowerIn.{u} h) := by
  intro a b hab
  have he := (Equiv.cast (WellFounded.fix_eq lowerWf lowerStep s).symm).injective hab
  cases he
  rfl

inductive Node : Type u
  | core : ℕ × ℕ → Node
  | tag : Tag → Node
  | leaf : (s : Tag) → Fiber.{u} s → Node

def leafEdge : Node.{u} → Node.{u} → Prop
  | .tag s, .leaf t _ => s = t
  | .leaf t _, .tag s => s = t
  | _, _ => False

def testEdge : Node.{u} → Node.{u} → Prop
  | .tag s, .core p => p ∈ s
  | .core p, .tag s => p ∈ s
  | _, _ => False

noncomputable def graphDist (x y : Node.{u}) : ℝ := by
  classical
  exact if x = y then 0 else if leafEdge x y then 2 else if testEdge x y then 3 else 4

theorem graphDist_self (x : Node.{u}) : graphDist x x = 0 := by
  simp [graphDist]

theorem graphDist_comm (x y : Node.{u}) : graphDist x y = graphDist y x := by
  have h₁ : leafEdge x y = leafEdge y x := by cases x <;> cases y <;> rfl
  have h₂ : testEdge x y = testEdge y x := by cases x <;> cases y <;> rfl
  classical
  by_cases h : x = y
  · subst y
    rfl
  by_cases hl : leafEdge x y
  · have hl' : leafEdge y x := h₁ ▸ hl
    simp only [graphDist, if_neg h, if_neg (Ne.symm h), if_pos hl, if_pos hl']
  · have hl' : ¬ leafEdge y x := h₁ ▸ hl
    by_cases ht : testEdge x y
    · have ht' : testEdge y x := h₂ ▸ ht
      simp only [graphDist, if_neg h, if_neg (Ne.symm h), if_neg hl, if_neg hl', if_pos ht, if_pos ht']
    · have ht' : ¬ testEdge y x := h₂ ▸ ht
      simp only [graphDist, if_neg h, if_neg (Ne.symm h), if_neg hl, if_neg hl', if_neg ht, if_neg ht']

theorem graphDist_bounds (x y : Node.{u}) (h : x ≠ y) :
    2 ≤ graphDist x y ∧ graphDist x y ≤ 4 := by
  unfold graphDist
  rw [if_neg h]
  split <;> [norm_num; split <;> norm_num]

noncomputable instance nodeMetric : MetricSpace Node.{u} where
  dist := graphDist
  dist_self := graphDist_self
  dist_comm := graphDist_comm
  dist_triangle x y z := by
    classical
    by_cases hxy : x = y
    · subst y
      simp [graphDist_self]
    by_cases hyz : y = z
    · subst z
      simp [graphDist_self]
    have hx := (graphDist_bounds x y hxy).1
    have hy := (graphDist_bounds y z hyz).1
    by_cases hxz : x = z
    · subst z
      rw [graphDist_self]
      linarith
    have hz := (graphDist_bounds x z hxz).2
    linarith
  eq_of_dist_eq_zero := by
    intro x y he
    change graphDist x y = 0 at he
    by_contra hn
    have := (graphDist_bounds x y hn).1
    linarith

noncomputable def graphEDist (x y : Node.{u}) : ENNReal := by
  classical
  exact if x = y then 0 else if leafEdge x y then 2 else if testEdge x y then 3 else 4

theorem node_dist (x y : Node.{u}) : edist x y = graphEDist x y := by
  classical
  rw [edist_dist]
  change ENNReal.ofReal (graphDist x y) = _
  unfold graphDist graphEDist
  split_ifs <;> norm_num

theorem node_two (x y : Node.{u}) : edist x y = 2 ↔ leafEdge x y := by
  rw [node_dist]
  unfold graphEDist
  classical
  split_ifs with hxy hL hT <;> norm_num [*]
  subst y
  cases x <;> simp [leafEdge]

theorem node_three (x y : Node.{u}) : edist x y = 3 ↔ testEdge x y := by
  rw [node_dist]
  unfold graphEDist
  classical
  split_ifs with hxy hL hT <;> norm_num [*]
  · subst y
    cases x <;> simp [testEdge]
  · cases x <;> cases y <;> simp_all [leafEdge, testEdge]

class FiniteEDist (M : Type u) [EDist M] : Prop where
  values : ∀ x y : M, edist x y = 0 ∨ edist x y = 2 ∨ edist x y = 3 ∨ edist x y = 4
  zero : ∀ x y : M, edist x y = 0 ↔ x = y

instance nodeFiniteEDist : FiniteEDist Node.{u} where
  values x y := by
    rw [node_dist]
    unfold graphEDist
    split_ifs <;> simp
  zero x y := edist_eq_zero

theorem four_lim {I : Type v} (D : Ultrafilter I) (g : I → ENNReal)
    (hg : ∀ i, g i = 0 ∨ g i = 2 ∨ g i = 3 ∨ g i = 4) (r : ENNReal) :
    (D : Filter I).limUnder g = r ↔ ∀ᶠ i in (D : Filter I), g i = r := by
  have limit (a : ENNReal) (ha : ∀ᶠ i in (D : Filter I), g i = a) :
      (D : Filter I).limUnder g = a :=
    (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm ha)).limUnder_eq
  refine ⟨?_, limit r⟩
  have h := Filter.Eventually.of_forall (f := (D : Filter I)) hg
  simp only [Ultrafilter.eventually_or] at h
  rcases h with h | h | h | h <;> intro he <;> rw [← he, limit _ h] <;> exact h

def upMk {M : Type u} [EDist M] (D : Ultrafilter ℕ) (x : ℕ → M) :
    Ultrapower D M := Quot.mk _ x

theorem upMk_surjective {M : Type u} [EDist M] (D : Ultrafilter ℕ) :
    Function.Surjective (upMk (M := M) D) := fun x => ⟨Quot.out x, Quot.out_eq x⟩

theorem upMk_eq {M : Type u} [EDist M] [FiniteEDist M]
    (D : Ultrafilter ℕ) (x y : ℕ → M) :
    upMk D x = upMk D y ↔ ∀ᶠ n in (D : Filter ℕ), x n = y n := by
  have aux (a b : ℕ → M) :
      sequenceEDist D a b = 0 ↔ ∀ᶠ n in (D : Filter ℕ), a n = b n := by
    change (D : Filter ℕ).limUnder _ = 0 ↔ _
    rw [four_lim D _ (fun n => FiniteEDist.values (a n) (b n))]
    simp only [FiniteEDist.zero]
  refine ⟨?_, fun h => Quot.sound ((aux x y).mpr h)⟩
  intro h
  change Quot.mk _ _ = Quot.mk _ _ at h
  rw [Quot.eq] at h
  induction h with
  | rel a b h => exact (aux a b).mp h
  | refl => exact Filter.EventuallyEq.rfl
  | symm _ _ _ ih => exact Filter.EventuallyEq.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Filter.EventuallyEq.trans ih₁ ih₂

theorem upMk_dist {M : Type u} [EDist M] [FiniteEDist M]
    (D : Ultrafilter ℕ) (x y : ℕ → M) (r : ENNReal) :
    edist (upMk D x) (upMk D y) = r ↔
      ∀ᶠ n in (D : Filter ℕ), edist (x n) (y n) = r := by
  have hx := (upMk_eq D (Quot.out (upMk D x)) x).mp (Quot.out_eq _)
  have hy := (upMk_eq D (Quot.out (upMk D y)) y).mp (Quot.out_eq _)
  change (D : Filter ℕ).limUnder (fun n => edist
    (Quot.out (upMk D x) n) (Quot.out (upMk D y) n)) = r ↔ _
  rw [four_lim D _ (fun n => FiniteEDist.values _ _)]
  apply Filter.eventually_congr
  filter_upwards [hx, hy] with n ex ey
  rw [ex, ey]

instance upFiniteEDist {M : Type u} [EDist M] [FiniteEDist M] (D : Ultrafilter ℕ) :
    FiniteEDist (Ultrapower D M) where
  zero X Y := by
    obtain ⟨x, rfl⟩ := upMk_surjective D X
    obtain ⟨y, rfl⟩ := upMk_surjective D Y
    rw [upMk_dist, upMk_eq]
    simp only [FiniteEDist.zero]
  values X Y := by
    obtain ⟨x, rfl⟩ := upMk_surjective D X
    obtain ⟨y, rfl⟩ := upMk_surjective D Y
    have h := Filter.Eventually.of_forall (f := (D : Filter ℕ))
      (fun n => FiniteEDist.values (x n) (y n))
    simpa only [Ultrafilter.eventually_or, upMk_dist] using h

noncomputable def square (D : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  D.bind (fun n => D.map (Prod.mk n))

theorem square_eventually (D : Ultrafilter ℕ) (p : ℕ × ℕ → Prop) :
    (∀ᶠ i in (square D : Filter (ℕ × ℕ)), p i) ↔
      ∀ᶠ n in (D : Filter ℕ), ∀ᶠ m in (D : Filter ℕ), p (n,m) := by
  rfl

structure Presentation (I : Type v) (D : Ultrafilter I) (M : Type u) (X : Type w)
    [EDist M] [EDist X] where
  form : (I → M) → X
  surj : Function.Surjective form
  eq_iff : ∀ x y, form x = form y ↔ ∀ᶠ i in (D : Filter I), x i = y i
  dist_iff : ∀ x y r, edist (form x) (form y) = r ↔
    ∀ᶠ i in (D : Filter I), edist (x i) (y i) = r

def single (D : Ultrafilter ℕ) (M : Type u) [EDist M] [FiniteEDist M] :
    Presentation ℕ D M (Ultrapower D M) :=
  ⟨upMk D, upMk_surjective D, upMk_eq D, upMk_dist D⟩

noncomputable def twice (D : Ultrafilter ℕ) (M : Type u) [EDist M] [FiniteEDist M] :
    Presentation (ℕ × ℕ) (square D) M (Ultrapower D (Ultrapower D M)) where
  form x := upMk D (fun n => upMk D (fun m => x (n,m)))
  surj z := by
    obtain ⟨z, rfl⟩ := upMk_surjective D z
    exact ⟨fun i => Quot.out (z i.1) i.2, congrArg (upMk D) (funext fun n => Quot.out_eq (z n))⟩
  eq_iff x y := by
    simp only [upMk_eq, square_eventually]
  dist_iff x y r := by
    simp only [upMk_dist, square_eventually]


abbrev Neighbors {X : Type w} [EDist X] (x : X) := {y : X // edist x y = 2}

def neighborEquiv {X : Type v} {Y : Type w} [EDist X] [EDist Y] (e : X ≃ Y)
    (he : ∀ x y, edist (e x) (e y) = edist x y) (x : X) :
    Neighbors x ≃ Neighbors (e x) where
  toFun y := ⟨e y.1, (he x y.1).trans y.2⟩
  invFun y := ⟨e.symm y.1, by rw [← he, e.apply_symm_apply]; exact y.2⟩
  left_inv y := Subtype.ext (e.symm_apply_apply _)
  right_inv y := Subtype.ext (e.apply_symm_apply _)

variable {I : Type v} {D : Ultrafilter I} {X : Type w} [EDist X]

theorem neighbors_upper (P : Presentation I D Node.{u} X) (x : I → Node.{u})
    {A : Type u} (a : A)
    (h : ∀ᶠ i in (D : Filter I), ∃ f : Node.{u} → A,
      Set.InjOn f {y | leafEdge (x i) y}) :
    Nonempty (Neighbors (P.form x) ↪ (I → A)) := by
  classical
  let code (i : I) : Node.{u} → A :=
    if hi : ∃ f : Node.{u} → A, Set.InjOn f {y | leafEdge (x i) y}
    then hi.choose else fun _ => a
  have hc : ∀ᶠ i in (D : Filter I), Set.InjOn (code i) {y | leafEdge (x i) y} := by
    filter_upwards [h] with i hi
    rw [show code i = hi.choose from dif_pos hi]
    exact hi.choose_spec
  let r (y : Neighbors (P.form x)) := (P.surj y.1).choose
  have hr (y : Neighbors (P.form x)) : P.form (r y) = y.1 := (P.surj y.1).choose_spec
  have adj (y : Neighbors (P.form x)) : ∀ᶠ i in (D : Filter I), leafEdge (x i) (r y i) := by
    simpa only [node_two] using (P.dist_iff x (r y) 2).mp (by rw [hr]; exact y.2)
  refine ⟨⟨fun y i => code i (r y i), ?_⟩⟩
  intro y z he
  apply Subtype.ext
  rw [← hr y, ← hr z, P.eq_iff]
  filter_upwards [hc, adj y, adj z] with i hi hy hz
  exact hi hy hz (congrFun he i)

theorem neighbors_lower (P : Presentation I D Node.{u} X) (x : I → Node.{u})
    {A : Type u}
    (h : ∀ᶠ i in (D : Filter I), ∃ f : A ↪ Node.{u}, ∀ a, leafEdge (x i) (f a)) :
    Nonempty (A ↪ Neighbors (P.form x)) := by
  classical
  let good (i : I) := ∃ f : A ↪ Node.{u}, ∀ a, leafEdge (x i) (f a)
  let r (a : A) (i : I) : Node.{u} :=
    if hi : good i then hi.choose a else .core (0,0)
  have hr (a : A) : edist (P.form x) (P.form (r a)) = 2 := by
    apply (P.dist_iff x (r a) 2).mpr
    filter_upwards [h] with i hi
    change good i at hi
    rw [node_two, show r a i = hi.choose a from dif_pos hi]
    exact hi.choose_spec a
  refine ⟨⟨fun a => ⟨P.form (r a), hr a⟩, ?_⟩⟩
  intro a b he
  have hEq := (P.eq_iff (r a) (r b)).mp (congrArg Subtype.val he)
  have this : ∀ᶠ i in (D : Filter I), a = b := by
    filter_upwards [h, hEq] with i hi hab
    change good i at hi
    change (if hj : good i then hj.choose a else Node.core (0,0)) =
      (if hj : good i then hj.choose b else Node.core (0,0)) at hab
    rw [dif_pos hi, dif_pos hi] at hab
    exact hi.choose.injective hab
  exact this.exists.choose_spec

theorem leaf_injective (s : Tag) : Function.Injective (Node.leaf s : Fiber.{u} s → Node.{u}) := by
  intro a b h
  cases h
  rfl

theorem constant_lower (P : Presentation I D Node.{u} X) (s : Tag) :
    Nonempty (Fiber.{u} s ↪ Neighbors (P.form (fun _ => .tag s))) :=
  neighbors_lower P _ (Filter.Eventually.of_forall fun _ =>
    ⟨⟨Node.leaf s, leaf_injective s⟩, fun _ => rfl⟩)

noncomputable def fiberBase (s : Tag) : Fiber.{u} s := fun _ => ∅

noncomputable def tagCode (s : Tag) (y : Node.{u}) : Fiber.{u} s := by
  classical
  exact match y with
  | .leaf t a => if h : t = s then h ▸ a else fiberBase s
  | _ => fiberBase s

theorem tagCode_injOn (s : Tag) :
    Set.InjOn (tagCode s) {y : Node.{u} | leafEdge (.tag s) y} := by
  rintro (p | t | ⟨t,a⟩) hy (q | t' | ⟨t',a'⟩) hz he <;>
    try {contradiction}
  change s = t at hy
  change s = t' at hz
  subst t
  subst t'
  simpa [tagCode] using congrArg (Node.leaf s) he

noncomputable def smallCode (s : Tag) (y : Node.{u}) : Lower.{u} s := by
  classical
  exact match y with
  | .leaf t a => if h : lowerRel t s then lowerIn h a else lowerBase s
  | _ => lowerBase s

theorem smallCode_injOn (s : Tag) (x : Node.{u})
    (hx : ∀ t, x = .tag t → lowerRel t s) :
    Set.InjOn (smallCode s) {y : Node.{u} | leafEdge x y} := by
  cases x with
  | core p =>
    intro y hy
    cases y <;> contradiction
  | leaf t a =>
    rintro (p | s₁ | ⟨s₁,b⟩) hy (q | s₂ | ⟨s₂,c⟩) hz he <;>
      try {contradiction}
    change s₁ = t at hy
    change s₂ = t at hz
    rw [hy, hz]
  | tag t =>
    rintro (p | s₁ | ⟨s₁,b⟩) hy (q | s₂ | ⟨s₂,c⟩) hz he <;>
      try {contradiction}
    change t = s₁ at hy
    change t = s₂ at hz
    subst s₁
    subst s₂
    have ht := hx t rfl
    simp only [smallCode, dif_pos ht] at he
    exact congrArg (Node.leaf t) ((lowerIn_injective ht) he)

def constFunEmbedding (A : Type u) : A ↪ (ℕ → A) :=
  ⟨fun a _ => a, by intro a b h; exact congrFun h 0⟩

def setEmbedding {A B : Type u} (e : A ↪ B) : Set A ↪ Set B :=
  ⟨Set.image e, Set.image_injective.mpr e.injective⟩

noncomputable def largeFiber {s t : Tag} (h : lowerRel s t) : Set (Fiber.{u} s) ↪ Fiber.{u} t :=
  (setEmbedding ((⟨lowerIn h, lowerIn_injective h⟩ : Fiber.{u} s ↪ Lower.{u} t).trans
    (constFunEmbedding _))).trans (constFunEmbedding _)

noncomputable def extendEmbedding {J : Type v} (e : J ↪ ℕ) {A : Type u} (a : A) :
    (J → A) ↪ (ℕ → A) := by
  classical
  let extend (f : J → A) (n : ℕ) :=
    if h : ∃ i, e i = n then f h.choose else a
  have he (f : J → A) (i : J) : extend f (e i) = f i := by
    have h : ∃ j, e j = e i := ⟨i, rfl⟩
    rw [show extend f (e i) = f h.choose from dif_pos h]
    rw [e.injective h.choose_spec]
  refine ⟨extend, ?_⟩
  intro f g h
  funext i
  rw [← he f i, ← he g i, h]

def flattenEmbedding (A : Type u) : (ℕ → ℕ → A) ↪ (ℕ → A) :=
  ⟨fun f n => f (Nat.pairEquiv.symm n).1 (Nat.pairEquiv.symm n).2, by
    intro f g h
    funext a b
    simpa only [Equiv.symm_apply_apply] using congrFun h (Nat.pairEquiv (a,b))⟩

theorem constant_upper (P : Presentation I D Node.{u} X) (count : I ↪ ℕ) (s : Tag) :
    Nonempty (Neighbors (P.form (fun _ => .tag s)) ↪ Fiber.{u} s) := by
  obtain ⟨f⟩ := neighbors_upper P (fun _ => .tag s) (fiberBase s)
    (Filter.Eventually.of_forall fun _ => ⟨tagCode s, tagCode_injOn s⟩)
  exact ⟨f.trans ((extendEmbedding count (fiberBase s)).trans (flattenEmbedding _))⟩

theorem node_classify (s : Tag) (x : Node.{u}) :
    x = .tag s ∨ (∃ t, lowerRel s t ∧ x = .tag t) ∨ (∀ t, x = .tag t → lowerRel t s) := by
  cases x with
  | core p => exact Or.inr (Or.inr (by intro t h; contradiction))
  | leaf t a => exact Or.inr (Or.inr (by intro t' h; contradiction))
  | tag t =>
    rcases trichotomous_of lowerRel t s with h | h | h
    · exact Or.inr (Or.inr (by intro t' he; cases he; exact h))
    · exact Or.inl (congrArg Node.tag h)
    · exact Or.inr (Or.inl ⟨t, h, rfl⟩)

theorem rigid_tag {J : Type v} {D' : Ultrafilter J} {Y : Type w} [EDist Y]
    (P : Presentation I D Node.{u} X) (Q : Presentation J D' Node.{u} Y)
    (cI : I ↪ ℕ) (cJ : J ↪ ℕ)
    (e : X ≃ Y) (he : ∀ x y, edist (e x) (e y) = edist x y) (s : Tag) :
    e (P.form (fun _ => .tag s)) = Q.form (fun _ => .tag s) := by
  let x := P.form (fun _ => Node.tag s)
  obtain ⟨y, hy⟩ := Q.surj (e x)
  let E : Neighbors x ≃ Neighbors (Q.form y) :=
    (neighborEquiv e he x).trans (Equiv.cast (congrArg Neighbors hy.symm))
  have hc := Filter.Eventually.of_forall (f := (D' : Filter J)) (fun j => node_classify s (y j))
  simp only [Ultrafilter.eventually_or] at hc
  change e x = _
  rw [← hy, Q.eq_iff]
  rcases hc with h | h | h
  · exact h
  · exfalso
    obtain ⟨a⟩ := constant_upper P cI s
    obtain ⟨b⟩ := neighbors_lower Q y (A := Set (Fiber.{u} s)) (by
      filter_upwards [h] with j hj
      obtain ⟨t, ht, hyt⟩ := hj
      exact ⟨(largeFiber ht).trans ⟨Node.leaf t, leaf_injective t⟩, by
        intro z
        rw [hyt]
        rfl⟩)
    let f := b.trans (E.symm.toEmbedding.trans a)
    exact Function.cantor_injective f f.injective
  · exfalso
    obtain ⟨a⟩ := constant_lower P s
    obtain ⟨b⟩ := neighbors_upper Q y (lowerBase s) (by
      filter_upwards [h] with j hj
      exact ⟨smallCode s, smallCode_injOn s _ hj⟩)
    let f := (constFunEmbedding (Set (ℕ → Lower.{u} s))).trans
      (a.trans (E.toEmbedding.trans (b.trans (extendEmbedding cJ (lowerBase s)))))
    exact Function.cantor_injective f f.injective

theorem free_tail (D : Ultrafilter ℕ) (hD : (D : Filter ℕ) ≤ cofinite) (n : ℕ) :
    ∀ᶠ b in (D : Filter ℕ), n < b := by
  apply Filter.Eventually.filter_mono hD
  rw [Filter.eventually_cofinite]
  have h : {x : ℕ | ¬ n < x} = Set.Iic n := by
    ext x
    simp [not_lt]
  rw [h]
  exact Set.finite_Iic n

theorem free_ne (D : Ultrafilter ℕ) (hD : (D : Filter ℕ) ≤ cofinite) (a : ℕ) :
    ∀ᶠ b in (D : Filter ℕ), b ≠ a := by
  apply Filter.Eventually.filter_mono hD
  rw [Filter.eventually_cofinite]
  have h : {x : ℕ | ¬ x ≠ a} = {a} := by
    ext x
    simp
  rw [h]
  exact Set.finite_singleton a

def downColor (f : ℕ → ℕ) (n : ℕ) : Bool :=
  if f n < n then !(downColor f (f n)) else false
termination_by n
decreasing_by assumption

def upColorBound (f : ℕ → ℕ) (b n : ℕ) : Bool :=
  if n < b ∧ n < f n then !(upColorBound f b (f n)) else false
termination_by b - n
decreasing_by omega

theorem eventual_bool (D : Ultrafilter ℕ) (c : ℕ → Bool) :
    ∃ b, ∀ᶠ i in (D : Filter ℕ), c i = b := by
  have h : ∀ᶠ i in (D : Filter ℕ), c i = false ∨ c i = true := by
    exact Filter.Eventually.of_forall fun i => by cases c i <;> simp
  rcases Ultrafilter.eventually_or.mp h with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

noncomputable def upColor (D : Ultrafilter ℕ) (f : ℕ → ℕ) (n : ℕ) : Bool :=
  (eventual_bool D (fun b => upColorBound f b n)).choose

theorem upColor_ne (D : Ultrafilter ℕ) (hD : (D : Filter ℕ) ≤ cofinite)
    (f : ℕ → ℕ) (n : ℕ) (hn : n < f n) :
    upColor D f n ≠ upColor D f (f n) := by
  have h₁ : ∀ᶠ b in (D : Filter ℕ), upColorBound f b n = upColor D f n :=
    (eventual_bool D _).choose_spec
  have h₂ : ∀ᶠ b in (D : Filter ℕ), upColorBound f b (f n) = upColor D f (f n) :=
    (eventual_bool D _).choose_spec
  have h : ∀ᶠ b in (D : Filter ℕ), upColor D f n ≠ upColor D f (f n) := by
    filter_upwards [free_tail D hD n, h₁, h₂] with b hb e₁ e₂
    have e : upColorBound f b n = !(upColorBound f b (f n)) := by
      rw [upColorBound, if_pos ⟨hb, hn⟩]
    rw [e₁, e₂] at e
    rw [e]
    cases upColor D f (f n) <;> decide
  exact h.exists.choose_spec

theorem preserving_fixed (D : Ultrafilter ℕ) (hD : (D : Filter ℕ) ≤ cofinite)
    (f : ℕ → ℕ)
    (pres : ∀ S : Set ℕ, (∀ᶠ n in (D : Filter ℕ), f n ∈ S) ↔
      ∀ᶠ n in (D : Filter ℕ), n ∈ S) :
    ∀ᶠ n in (D : Filter ℕ), f n = n := by
  have same (color : ℕ → Bool) : ∀ᶠ n in (D : Filter ℕ), color (f n) = color n := by
    obtain ⟨b, hb⟩ := eventual_bool D color
    have hb' := (pres {k | color k = b}).mpr hb
    filter_upwards [hb, hb'] with n hn hn'
    exact hn'.trans hn.symm
  have h := Filter.Eventually.of_forall (f := (D : Filter ℕ)) (fun n => lt_trichotomy (f n) n)
  simp only [Ultrafilter.eventually_or] at h
  rcases h with h | h | h
  · exfalso
    have contra : ∀ᶠ n in (D : Filter ℕ), False := by
      filter_upwards [h, same (downColor f)] with n hn eq
      have flip : downColor f n = !(downColor f (f n)) := by rw [downColor, if_pos hn]
      rw [flip] at eq
      cases hcol : downColor f (f n) <;> simp [hcol] at eq
    exact contra.exists.choose_spec
  · exact h
  · exfalso
    have contra : ∀ᶠ n in (D : Filter ℕ), False := by
      filter_upwards [h, same (upColor D f)] with n hn eq
      exact upColor_ne D hD f n hn eq.symm
    exact contra.exists.choose_spec

def coreIndex : Node.{u} → ℕ × ℕ
  | .core i => i
  | _ => (0,0)

theorem no_isom (D : Ultrafilter ℕ) (hD : (D : Filter ℕ) ≤ cofinite)
    (e : Ultrapower D (Ultrapower D Node.{u}) ≃ Ultrapower D Node.{u})
    (he : ∀ x y, edist (e x) (e y) = edist x y) : False := by
  let P := twice D Node.{u}
  let Q := single D Node.{u}
  let a := P.form Node.core
  obtain ⟨y, hy⟩ := Q.surj (e a)
  have htest (S : Tag) :
      (∀ᶠ n in (D : Filter ℕ), testEdge (Node.tag S) (y n)) ↔
        ∀ᶠ i in (square D : Filter (ℕ × ℕ)), i ∈ S := by
    have htag := rigid_tag P Q Nat.pairEquiv.toEmbedding
      (Equiv.refl ℕ).toEmbedding e he S
    have hd := he (P.form (fun _ => Node.tag S)) a
    rw [htag, ← hy] at hd
    calc
      (∀ᶠ n in (D : Filter ℕ), testEdge (Node.tag S) (y n)) ↔
          edist (Q.form (fun _ => Node.tag S)) (Q.form y) = 3 := by
        rw [Q.dist_iff]
        simp only [node_three]
      _ ↔ _ := by
        rw [hd, P.dist_iff]
        simp only [node_three, testEdge]
  have hcore : ∀ᶠ n in (D : Filter ℕ), y n = Node.core (coreIndex (y n)) := by
    have h := (htest Set.univ).mpr (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
    filter_upwards [h] with n hn
    cases h : y n <;> simp_all [testEdge, coreIndex]
  let z (n : ℕ) := coreIndex (y n)
  have hz (S : Tag) : (∀ᶠ n in (D : Filter ℕ), z n ∈ S) ↔
      ∀ᶠ i in (square D : Filter (ℕ × ℕ)), i ∈ S := by
    rw [← htest S]
    apply Filter.eventually_congr
    filter_upwards [hcore] with n hn
    change z n ∈ S ↔ _
    rw [hn]
    rfl
  have hp (S : Set ℕ) : (∀ᶠ n in (D : Filter ℕ), (z n).1 ∈ S) ↔
      ∀ᶠ n in (D : Filter ℕ), n ∈ S := by
    have h := hz (Prod.fst ⁻¹' S)
    rw [square_eventually] at h
    simpa only [Set.mem_preimage, Filter.eventually_const] using h
  have hf := preserving_fixed D hD (fun n => (z n).1) hp
  let S : Tag := {i | i.2 = (z i.1).2}
  have hs : ∀ᶠ n in (D : Filter ℕ), z n ∈ S := by
    filter_upwards [hf] with n hn
    change (z n).2 = (z (z n).1).2
    rw [hn]
  have hh := (square_eventually D _).mp ((hz S).mp hs)
  obtain ⟨n, hn⟩ := hh.exists
  have hfalse : ∀ᶠ m in (D : Filter ℕ), False := by
    filter_upwards [hn, free_ne D hD (z n).2] with m heq hne
    exact hne heq
  exact hfalse.exists.choose_spec

end OMA.Mo426077

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426077.main) := by
  intro h
  obtain ⟨D, hD, hDall⟩ := h
  obtain ⟨f, hf, he⟩ := hDall OMA.Mo426077.Node
  exact OMA.Mo426077.no_isom D hD (Equiv.ofBijective f hf) he
