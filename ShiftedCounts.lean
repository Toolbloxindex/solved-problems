module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import FourRowSource
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import TableauHistories

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

section
namespace FixedRowTableaux

/-- Cells of a shifted diagram in actual row and column coordinates. -/
def ShiftCell {r : ℕ} (x : Row r) := {p : Fin r × ℕ // p.1.val ≤ p.2 ∧ p.2 < p.1.val+x p.1}

def shiftCells {r n : ℕ} {x : Row r} (bound : ∀ i, x i ≤ n) :
    Subtype (RowCells n x) ≃ ShiftCell x where
  toFun p := ⟨(p.val.1,p.val.1.val+p.val.2.val),by
    have hp := p.property
    unfold RowCells at hp
    simp only [Nat.le_add_right, Nat.add_lt_add_iff_left, true_and]
    exact hp⟩
  invFun p := ⟨(p.val.1,⟨p.val.2-p.val.1.val,by have := p.property; have := bound p.val.1; omega⟩),
    by have := p.property; change p.val.2-p.val.1.val < x p.val.1; omega⟩
  left_inv p := by apply Subtype.ext; refine Prod.ext (by rfl) ?_; apply Fin.ext; simp
  right_inv p := by apply Subtype.ext; refine Prod.ext (by rfl) ?_; dsimp; have := p.property; omega

def ShiftEdge {r : ℕ} {x : Row r} (p q : ShiftCell x) : Prop :=
  (p.val.1=q.val.1 ∧ p.val.2+1=q.val.2) ∨ (p.val.1.val+1=q.val.1.val ∧ p.val.2=q.val.2)

structure ShiftLabels {r : ℕ} (x : Row r) (k : ℕ) (M : ShiftCell x → ℕ) : Prop where
  bounds : ∀ p, 1 ≤ M p ∧ M p ≤ k
  inj : Function.Injective M
  inc : ∀ p q, ShiftEdge p q → M p < M q

/-- A positive lower row ends strictly earlier in unshifted column coordinates. -/
def StrictRows {r : ℕ} (x : Row r) : Prop :=
  ∀ i l : Fin r, i.val+1=l.val → 0<x l → x l < x i

private theorem shifted_to_source {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n)
    {p q : Subtype (RowCells n x)} (e : ShiftEdge (shiftCells b p) (shiftCells b q)) :
    CellEdge p.val q.val := by
  obtain ⟨⟨i,j⟩,hp⟩ := p
  obtain ⟨⟨l,k⟩,hq⟩ := q
  rcases e with ⟨eq,h⟩ | ⟨u,v⟩
  · change i=l at eq
    subst l
    exact .right i j k (by change i.val+j.val+1=i.val+k.val at h; omega)
  · change i.val+1=l.val at u
    exact .downLeft i l k j u (by change i.val+j.val=l.val+k.val at v; omega)

private theorem source_to_shifted {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n)
    (strict : StrictRows x) {M : ShiftCell x → ℕ}
    (inc : ∀ p q, ShiftEdge p q → M p < M q)
    (p q : Subtype (RowCells n x)) (e : CellEdge p.val q.val) :
    M (shiftCells b p) < M (shiftCells b q) := by
  have right (i : Fin r) (j k : Fin n) (v : j.val+1=k.val) (a : j.val<x i) (d : k.val<x i) :
      M (shiftCells b ⟨(i,j),a⟩) < M (shiftCells b ⟨(i,k),d⟩) :=
    inc _ _ (Or.inl ⟨rfl,by change i.val+j.val+1=i.val+k.val; omega⟩)
  have left (i l : Fin r) (j k : Fin n) (u : i.val+1=l.val) (v : j.val+1=k.val)
      (a : k.val<x i) (d : j.val<x l) :
      M (shiftCells b ⟨(i,k),a⟩) < M (shiftCells b ⟨(l,j),d⟩) :=
    inc _ _ (Or.inr ⟨u,by change i.val+k.val=l.val+j.val; omega⟩)
  have down (i l : Fin r) (j : Fin n) (u : i.val+1=l.val) (a : j.val<x i) (d : j.val<x l) :
      M (shiftCells b ⟨(i,j),a⟩) < M (shiftCells b ⟨(l,j),d⟩) := by
    have lt := strict i l u (by omega)
    let k : Fin n := ⟨j.val+1,by have := b i; omega⟩
    have ak : k.val < x i := by dsimp [k]; omega
    exact (right i j k rfl a ak).trans (left i l j k u rfl ak d)
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  cases e with
  | right i j k v => exact right i j k v hp hq
  | downLeft i l j k u v => exact left i l j k u v hp hq
  | down i l j u => exact down i l j u hp hq
  | downRight i l j k u v =>
    have d : j.val < x l := by change k.val < x l at hq; omega
    exact (down i l j u hp d).trans (right l j k v d hq)

noncomputable def shiftedLabelsEquiv {r n k : ℕ} {x : Row r} (b : ∀ i, x i ≤ n)
    (strict : StrictRows x) :
    {L // OnCells (RowCells n x) k L} ≃ {M // ShiftLabels x k M} where
  toFun L := ⟨fun p => L.val ((shiftCells b).symm p),
    functor L⟩
  invFun M := ⟨fun p => M.val (shiftCells b p),
    ⟨fun p => M.property.bounds _, M.property.inj.comp (shiftCells b).injective,
      source_to_shifted b strict M.property.inc⟩⟩
  left_inv L := by apply Subtype.ext; funext p; simp
  right_inv M := by apply Subtype.ext; funext p; simp
where
  functor (L : {L // OnCells (RowCells n x) k L}) :
      ShiftLabels x k (fun p => L.val ((shiftCells b).symm p)) := by
    refine ⟨fun _ => L.property.bounds _, L.property.inj.comp (shiftCells b).symm.injective, ?_⟩
    intro p q e
    apply L.property.inc
    apply shifted_to_source b
    simpa only [Equiv.apply_symm_apply] using e

def rowsSigma {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n) :
    Subtype (RowCells n x) ≃ (i : Fin r) × Fin (x i) where
  toFun p := ⟨p.val.1,⟨p.val.2.val,p.property⟩⟩
  invFun p := ⟨(p.1,⟨p.2.val,lt_of_lt_of_le p.2.isLt (b p.1)⟩),p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowSize {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n) [Fintype (Subtype (RowCells n x))] :
    Fintype.card (Subtype (RowCells n x)) = ∑ i, x i := by
  rw [Fintype.card_congr (rowsSigma b), Fintype.card_sigma]
  simp

end FixedRowTableaux
end

section
namespace FixedRowTableaux

private theorem label_top {r n k : ℕ} {S : Cell r n → Prop} [Fintype (Subtype S)]
    {L : Subtype S → ℕ} (h : OnCells S (k+1) L) (size : Fintype.card (Subtype S)=k+1) :
    ∃ p, L p=k+1 := by
  let f (p : Subtype S) : Fin (k+1) := ⟨L p-1,by have := h.bounds p; omega⟩
  have inj : Function.Injective f := by
    intro p q e
    have v := congrArg Fin.val e
    change L p-1=L q-1 at v
    have := h.bounds p
    have := h.bounds q
    exact h.inj (by omega)
  obtain ⟨p,e⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj,by simpa using size⟩).2 ⟨k,by omega⟩
  have val := congrArg Fin.val e
  change L p-1=k at val
  have := h.bounds p
  exact ⟨p,by omega⟩

/-- Deleting a sole sink preserves the number of consecutive bijective fillings. -/
noncomputable def deleteLastEquiv {r n k : ℕ} {S T : Cell r n → Prop} [Fintype (Subtype S)]
    (v : Subtype S) (small : ∀ p, T p ↔ S p ∧ p≠v.val)
    (size : Fintype.card (Subtype S)=k+1)
    (sink : ∀ q : Subtype S, ¬CellEdge v.val q.val)
    (next : ∀ p : Subtype S, p≠v → ∃ q : Subtype S, CellEdge p.val q.val) :
    {L // OnCells S (k+1) L} ≃ {M // OnCells T k M} := by
  classical
  let incl (p : Subtype T) : Subtype S := ⟨p.val,((small _).1 p.property).1⟩
  have away (p : Subtype T) : incl p ≠ v := fun e => ((small _).1 p.property).2 (congrArg Subtype.val e)
  have back (p : Subtype S) (h : p≠v) : T p.val := (small _).2 ⟨p.property, fun e => h (Subtype.ext e)⟩
  let ext (M : Subtype T → ℕ) (p : Subtype S) := if h : p=v then k+1 else M ⟨p.val,back p h⟩
  have atTop {L : Subtype S → ℕ} (h : OnCells S (k+1) L) : L v=k+1 := by
    obtain ⟨p,hp⟩ := label_top h size
    by_cases eq : p=v
    · exact eq ▸ hp
    · obtain ⟨q,e⟩ := next p eq
      have := h.inc p q e
      have := h.bounds q
      omega
  refine ⟨fun L => ⟨fun p => L.val (incl p),?_⟩, fun M => ⟨ext M.val,?_⟩, ?_, ?_⟩
  · refine ⟨fun p => ⟨(L.property.bounds _).1,?_⟩,?_,fun p q e => L.property.inc (incl p) (incl q) e⟩
    · have le := (L.property.bounds (incl p)).2
      have ne : L.val (incl p) ≠ L.val v := fun e => away p (L.property.inj e)
      have := atTop L.property
      omega
    · intro p q e
      exact Subtype.ext (congrArg (fun a : Subtype S => a.val) (L.property.inj e))
  · refine ⟨?_,?_,?_⟩
    · intro p
      by_cases pv : p=v
      · simp [ext,pv]
      · simp only [ext,dite_eq_right pv]
        have := M.property.bounds ⟨p.val,back p pv⟩
        omega
    · intro p q e
      by_cases pv : p=v <;> by_cases qv : q=v
      · exact pv.trans qv.symm
      · simp only [ext,dite_eq_left pv,dite_eq_right qv] at e
        have := M.property.bounds ⟨q.val,back q qv⟩
        omega
      · simp only [ext,dite_eq_left qv,dite_eq_right pv] at e
        have := M.property.bounds ⟨p.val,back p pv⟩
        omega
      · simp only [ext,dite_eq_right pv,dite_eq_right qv] at e
        exact Subtype.ext (congrArg (fun a : Subtype T => a.val) (M.property.inj e))
    · intro p q edge
      have pv : p≠v := fun e => sink q (e ▸ edge)
      by_cases qv : q=v
      · simp only [ext,dite_eq_right pv,dite_eq_left qv]
        have := M.property.bounds ⟨p.val,back p pv⟩
        omega
      · simp only [ext,dite_eq_right pv,dite_eq_right qv]
        exact M.property.inc _ _ edge
  · intro L
    apply Subtype.ext
    funext p
    change ext _ p=L.val p
    by_cases pv : p=v
    · subst p; simp [ext,atTop L.property]
    · simp only [ext,dite_eq_right pv]; rfl
  · intro M
    apply Subtype.ext
    funext p
    change ext M.val (incl p)=M.val p
    simp only [ext,dite_eq_right (away p)]
    rfl

abbrev UpperTwo (n : ℕ) := RowCells n (fourRows n n 0 0)
abbrev ShortTwo (n : ℕ) := RowCells n (fourRows n (n-1) 0 0)

private theorem two_rows {n : ℕ} (p : Cell 4 n) : UpperTwo n p ↔ p.1=0 ∨ p.1=1 := by
  obtain ⟨i,j⟩ := p
  have hj := j.isLt
  rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> simp_all [UpperTwo,RowCells,fourRows]

noncomputable def delete_equal_rows (n : ℕ) (hn : 2 ≤ n) :
    {L // OnCells (UpperTwo n) (2*n) L} ≃ {M // OnCells (ShortTwo n) (2*n-1) M} := by
  classical
  let v : Subtype (UpperTwo n) := ⟨pivot n hn,(two_rows _).2 (Or.inr rfl)⟩
  have last : 2*n=(2*n-1)+1 := by omega
  rw [last] at ⊢
  simp only [Nat.add_sub_cancel]
  apply deleteLastEquiv v
  · rintro ⟨i,j⟩
    have hj := j.isLt
    rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> simp [ShortTwo,UpperTwo,RowCells,fourRows,v,pivot,Fin.ext_iff]
    omega
  · have b : ∀ i, fourRows n n 0 0 i ≤ n := by intro i; rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> simp [fourRows]
    rw [rowSize b,RectangleFinite.sum_four]
    simp [fourRows]; omega
  · rintro ⟨⟨i,j⟩,hq⟩ edge
    rcases (two_rows _).1 hq with e | e <;> change i=_ at e <;> subst i
    all_goals change CellEdge (1,⟨n-1,_⟩) (_,j) at edge
    all_goals cases edge <;> simp_all
    have := j.isLt; omega
  · rintro ⟨⟨i,j⟩,hp⟩ ne
    rcases (two_rows _).1 hp with e | e <;> change i=_ at e <;> subst i
    · exact ⟨⟨(1,j),(two_rows _).2 (Or.inr rfl)⟩,.down _ _ _ rfl⟩
    · have notLast : j.val ≠ n-1 := fun eq => ne (Subtype.ext (Prod.ext (by rfl) (Fin.ext eq)))
      let jj : Fin n := ⟨j.val+1,by have := j.isLt; omega⟩
      exact ⟨⟨(1,jj),(two_rows _).2 (Or.inr rfl)⟩,.right _ _ _ rfl⟩

end FixedRowTableaux
end

section
namespace FixedRowTableaux

abbrev FirstShape (n c d : ℕ) := fourRows n (n-1) c d
def LastShape (n c d : ℕ) := if c=0 then fourRows n (n-1) 0 0 else fourRows (n-d) (n-c) 0 0
def firstSize (n c d : ℕ) := n+(n-1)+c+d
def lastSize (n c d : ℕ) := if c=0 then 2*n-1 else (n-d)+(n-c)

abbrev LocalLabels {r n : ℕ} (S : Cell r n → Prop) (k : ℕ) := {L // OnCells S k L}
abbrev ShiftTableaux {r : ℕ} (x : Row r) (k : ℕ) := {L // ShiftLabels x k L}

theorem shape_bound {n a b c d : ℕ} (ha : a≤n) (hb : b≤n) (hc : c≤n) (hd : d≤n) :
    ∀ i, fourRows a b c d i ≤ n := by intro i; rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> assumption

theorem first_strict {n c d : ℕ} (hn : 2≤n) (good : CutPair n c d) :
    StrictRows (FirstShape n c d) := by
  obtain ⟨hc,hd⟩ := good
  intro i l adj pos
  rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> rcases RectangleFinite.fin_four l with rfl | rfl | rfl | rfl <;> simp_all [FirstShape,fourRows] <;> omega

private theorem rot_rot {r n : ℕ} (p : Cell r n) : rotateCell (rotateCell p)=p := by
  simp [rotateCell]

private noncomputable def reverseLabels {r n k : ℕ} {S T : Cell r n → Prop}
    (e : ∀ p, S p ↔ T (rotateCell p)) : LocalLabels S k → LocalLabels T k := by
  let f (p : Subtype T) : Subtype S :=
    ⟨rotateCell p.val,(e _).2 (by simpa only [rot_rot] using p.property)⟩
  intro L
  refine ⟨fun p => k+1-L.val (f p), ⟨?_,?_,?_⟩⟩
  · intro p; have := L.property.bounds (f p); omega
  · intro p q eq
    have hp := L.property.bounds (f p)
    have hq := L.property.bounds (f q)
    dsimp only at eq
    have same : f p = f q := L.property.inj (by omega)
    have rot := congrArg (fun a : Subtype S => rotateCell a.val) same
    exact Subtype.ext (by simpa only [f,rot_rot] using rot)
  · intro p q edge
    have lt := L.property.inc (f q) (f p) (rotate_edge edge)
    have hp := L.property.bounds (f p)
    have hq := L.property.bounds (f q)
    omega

private theorem reverse_twice {r n k : ℕ} {S T : Cell r n → Prop}
    (a : ∀ p, S p ↔ T (rotateCell p)) (b : ∀ p, T p ↔ S (rotateCell p))
    (L : LocalLabels S k) : reverseLabels b (reverseLabels a L)=L := by
  apply Subtype.ext
  funext p
  change k+1-(k+1-L.val ⟨rotateCell (rotateCell p.val),_⟩)=L.val p
  have eq : (⟨rotateCell (rotateCell p.val),by simpa only [rot_rot] using p.property⟩ : Subtype S)=p := Subtype.ext (rot_rot _)
  rw [eq]
  have := L.property.bounds p
  omega

noncomputable def rotationEquiv {r n k : ℕ} {S T : Cell r n → Prop}
    (a : ∀ p, S p ↔ T (rotateCell p)) : LocalLabels S k ≃ LocalLabels T k := by
  have b (p) : T p ↔ S (rotateCell p) := by simpa only [rot_rot] using (a (rotateCell p)).symm
  exact ⟨reverseLabels a,reverseLabels b,reverse_twice a b,reverse_twice b a⟩

theorem pivot_ready {n c d : ℕ} (hn : 2≤n) (good : CutPair n c d) :
    ClosedPrefix (fun p => RowCells n (FirstShape n c d) p ∨ p=pivot n hn) := by
  have eq : (fun p => RowCells n (FirstShape n c d) p ∨ p=pivot n hn) =
      RowCells n (fourRows n n c d) := by
    funext ⟨i,j⟩
    apply propext
    have bj := j.isLt
    rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> simp [RowCells,FirstShape,fourRows,pivot,Fin.ext_iff]
    omega
  exact eq ▸ rowCells_closed (after_cut_legal hn good)

noncomputable def cutShiftEquiv {n c d : ℕ} (hn : 2≤n) (good : CutPair n c d) :
    {M // AtCut (RowCells n (FirstShape n c d)) (pivot n hn) (firstSize n c d) M} ≃
    ShiftTableaux (FirstShape n c d) (firstSize n c d) ×
    ShiftTableaux (LastShape n c d) (lastSize n c d) := by
  have hc := good.1
  have hd := good.2
  have leg := ((cutPair_iff hn _).2 ⟨c,d,good,rfl⟩).1
  have sizeLt : firstSize n c d < 4*n := by unfold firstSize; omega
  refine (cutProductEquiv sizeLt (rowCells_closed leg) (v := pivot n hn) (Nat.lt_irrefl _)
    (pivot_ready hn good)).trans ((shiftedLabelsEquiv leg.1 (first_strict hn good)).prodCongr ?_)
  refine (rotationEquiv (rotated_remainder hn good)).trans ?_
  by_cases eq : c=0
  · have ed : d=0 := by omega
    subst c; subst d
    have sz : 4*n-(firstSize n 0 0+1) = 2*n := by unfold firstSize; omega
    simp only [Nat.sub_zero,LastShape,lastSize,ite_true,sz]
    exact (delete_equal_rows n hn).trans (shiftedLabelsEquiv
      (shape_bound le_rfl (Nat.sub_le _ _) (Nat.zero_le _) (Nat.zero_le _)) (first_strict hn good))
  · have strict : StrictRows (fourRows (n-d) (n-c) 0 0) := by
      intro i l adj pos
      rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> rcases RectangleFinite.fin_four l with rfl | rfl | rfl | rfl <;> simp_all [fourRows]
      omega
    have sz : 4*n-(firstSize n c d+1)=(n-d)+(n-c) := by unfold firstSize; omega
    simp only [sz,LastShape,lastSize,ite_eq_right eq]
    exact shiftedLabelsEquiv (shape_bound (Nat.sub_le _ _) (Nat.sub_le _ _) (Nat.zero_le _) (Nat.zero_le _)) strict

end FixedRowTableaux
end

section
namespace FixedRowTableaux

abbrev CutIndex (n : ℕ) := {p : Fin n × Fin n // CutPair n p.1.val p.2.val}

abbrev CutFiber {n : ℕ} (hn : 2≤n) (z : CutIndex n) :=
  {M // AtCut (RowCells n (FirstShape n z.val.1.val z.val.2.val)) (pivot n hn)
    (firstSize n z.val.1.val z.val.2.val) M}

private theorem first_bound {n c d : ℕ} (good : CutPair n c d) : ∀ i, FirstShape n c d i ≤ n := by
  obtain ⟨hc,hd⟩ := good
  exact shape_bound le_rfl (Nat.sub_le _ _) (by omega) (by omega)

private theorem fiber_unique {n : ℕ} {hn : 2≤n} {z w : CutIndex n} (u : CutFiber hn z)
    (v : CutFiber hn w) (same : u.val=v.val) : z=w := by
  have eq : RowCells n (FirstShape n z.val.1.val z.val.2.val) =
      RowCells n (FirstShape n w.val.1.val w.val.2.val) := by
    funext p
    exact propext ((u.property.before p).trans (same ▸ (v.property.before p).symm))
  have lengths := rowCells_injective (first_bound z.property) (first_bound w.property) eq
  exact Subtype.ext (Prod.ext (Fin.ext (congrFun lengths 2)) (Fin.ext (congrFun lengths 3)))

noncomputable def fillingCutEquiv (n : ℕ) (hn : 2≤n) :
    ((z : CutIndex n) × CutFiber hn z) ≃ {M : Cell 4 n → ℕ // IsFilling M} := by
  classical
  let f (z : (z : CutIndex n) × CutFiber hn z) : {M : Cell 4 n → ℕ // IsFilling M} :=
    ⟨z.2.val,z.2.property.toIsFilling⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨z,u⟩ ⟨w,v⟩ eq
    have same : u.val=v.val := congrArg Subtype.val eq
    obtain rfl := fiber_unique u v same
    exact congrArg (Sigma.mk z) (Subtype.ext same)
  · rintro ⟨M,h⟩
    let p := pivot n hn
    obtain ⟨c,d,good,shape⟩ := before_pivot hn h
    have hc := good.1
    have hd := good.2
    let z : CutIndex n := ⟨(⟨c,by omega⟩,⟨d,by omega⟩),good⟩
    have before (q) : RowCells n (FirstShape n c d) q ↔ M q < M p := by
      change RowCells n (fourRows n (n-1) c d) q ↔ _
      rw [← shape,← below_widths h]
      have := h.bounds p
      change M q ≤ M p-1 ↔ M q < M p
      omega
    have eq : (fun q => M q < M p) = RowCells n (FirstShape n c d) := by
      funext q; exact propext (before q).symm
    have sz := before_card h p
    have size : RectangleFinite.count {q : Cell 4 n // M q < M p} = firstSize n c d := by
      rw [eq,RectangleFinite.count_fintype,rowSize (first_bound good),RectangleFinite.sum_four]
      simp [FirstShape,fourRows,firstSize]
    rw [RectangleFinite.count_fintype,sz] at size
    have bp := h.bounds p
    have cut : AtCut (RowCells n (FirstShape n c d)) p (firstSize n c d) M := ⟨h,by omega,before⟩
    exact ⟨⟨z,⟨M,cut⟩⟩,rfl⟩

private instance shiftCellFinite {r : ℕ} (x : Row r) : Finite (ShiftCell x) := by
  let f (p : ShiftCell x) : (i : Fin r) × Fin (x i) :=
    ⟨p.val.1,⟨p.val.2-p.val.1.val,by have := p.property; omega⟩⟩
  apply Finite.of_injective f
  rintro ⟨⟨i,j⟩,a⟩ ⟨⟨l,k⟩,b⟩ eq
  have il : i=l := congrArg Sigma.fst eq
  subst l
  have jk := congrArg (fun s : (i : Fin r) × Fin (x i) => s.2.val) eq
  apply Subtype.ext
  apply Prod.ext (by rfl)
  change j-i.val=k-i.val at jk
  have aj : i.val≤j := a.1
  have bk : i.val≤k := b.1
  change j=k
  omega

private instance labelsFinite {r : ℕ} (x : Row r) (k : ℕ) : Finite (ShiftTableaux x k) := by
  let f (L : ShiftTableaux x k) (p : ShiftCell x) : Fin (k+1) := ⟨L.val p,by have := L.property.bounds p; omega⟩
  apply Finite.of_injective f
  intro L M eq
  apply Subtype.ext
  funext p
  exact congrArg Fin.val (congrFun eq p)

noncomputable def shiftedCount {r : ℕ} (x : Row r) (k : ℕ) := RectangleFinite.count (ShiftTableaux x k)

noncomputable def fourRowSum (n : ℕ) : ℕ := by
  classical
  exact ∑ z : CutIndex n, shiftedCount (FirstShape n z.val.1 z.val.2) (firstSize n z.val.1 z.val.2) *
    shiftedCount (LastShape n z.val.1 z.val.2) (lastSize n z.val.1 z.val.2)

theorem fillings_eq_shiftedSum (n : ℕ) (hn : 2≤n) :
    RectangleFinite.count {M : Cell 4 n → ℕ // IsFilling M}=fourRowSum n := by
  classical
  let e := (fillingCutEquiv n hn).symm.trans (Equiv.sigmaCongrRight (fun z => cutShiftEquiv hn z.property))
  rw [RectangleFinite.count_congr e,RectangleFinite.count_sigma]
  unfold fourRowSum
  apply Finset.sum_congr rfl
  intro i _
  exact RectangleFinite.count_prod _ _

end FixedRowTableaux
end

section
namespace A181198Reduction

open FixedRowTableaux

/-- The literal catalogue count as a sum of independent straight shifted-tableau counts. -/
theorem source_eq_shiftedSum (n : ℕ) (hn : 2≤n) :
    OMA.S_oeis_a181198.a n = fourRowSum n := by
  rw [source_count_histories, ← RectangleFinite.count_congr (fillingHistoryEquiv 4 n)]
  exact fillings_eq_shiftedSum n hn

end A181198Reduction
end

section
namespace FixedRowTableaux.HookBranch

/-- Oriented denominator for a pair of strict positive row lengths. -/
def pair (x y : ℚ) := (x-y)*(x+y-1)
def upper (x y : ℚ) := (x-y-1)*(x+y)/pair x y
def lower (x y : ℚ) := (x-y+1)*(x+y)/pair x y

private theorem pair_ne {x y : ℚ} (h : y<x) (pos : 1≤y) : pair x y ≠ 0 := by
  unfold pair
  exact mul_ne_zero (by linarith) (by linarith)

/-- Decrementing an upper row that would meet the next positive row contributes zero. -/
theorem forbidden (x : ℚ) : upper (x+1) x=0 := by simp [upper]

theorem two {a b : ℚ} (ab : b<a) (hb : 1≤b) :
    a*upper a b+b*lower a b=a+b := by
  unfold upper lower
  field_simp [pair_ne ab hb]
  unfold pair
  ring

theorem three {a b c : ℚ} (ab : b<a) (bc : c<b) (hc : 1≤c) :
    a*upper a b*upper a c + b*lower a b*upper b c + c*lower a c*lower b c=a+b+c := by
  unfold upper lower
  field_simp [pair_ne ab (hc.trans bc.le),pair_ne (bc.trans ab) hc,pair_ne bc hc]
  unfold pair
  ring

set_option maxHeartbeats 1200000 in
theorem four {a b c d : ℚ} (ab : b<a) (bc : c<b) (cd : d<c) (hd : 1≤d) :
    a*upper a b*upper a c*upper a d + b*lower a b*upper b c*upper b d +
    c*lower a c*lower b c*upper c d + d*lower a d*lower b d*lower c d = a+b+c+d := by
  have hc := hd.trans cd.le
  have hb := hc.trans bc.le
  unfold upper lower
  field_simp [pair_ne ab hb,pair_ne (bc.trans ab) hc,pair_ne (cd.trans (bc.trans ab)) hd,
    pair_ne bc hc,pair_ne (cd.trans bc) hd,pair_ne cd hd]
  unfold pair
  ring

end FixedRowTableaux.HookBranch
end

section
namespace FixedRowTableaux.HookBranch

def skew (a b : ℚ) : ℚ := (a-b)/(a+b)

def normalized : List ℕ → ℚ
  | [] => 1
  | a::tail => ((a.factorial : ℚ)⁻¹ * (tail.map (fun b : ℕ => skew a b)).prod) * normalized tail

def hookValue (rows : List ℕ) : ℚ := (rows.sum.factorial : ℚ) * normalized rows

private theorem decrement_upper {x y : ℚ} (h : y<x) (hy : 1≤y) :
    skew (x-1) y=skew x y * upper x y := by
  unfold skew upper pair
  field_simp [show x-y≠0 by linarith,show x+y≠0 by linarith,
    show x+y-1≠0 by linarith,show x-1+y≠0 by linarith]
  ring

private theorem decrement_lower {x y : ℚ} (h : y<x) (hy : 1≤y) :
    skew x (y-1)=skew x y * lower x y := by
  unfold skew lower pair
  field_simp [show x-y≠0 by linarith,show x+y≠0 by linarith,
    show x+y-1≠0 by linarith,show x+(y-1)≠0 by linarith]
  ring

private theorem upper_prod (a : ℕ) (ys : List ℕ) (h : ∀ y∈ys, 1≤y ∧ y<a+1) :
    (ys.map (fun y : ℕ => skew a y)).prod =
    (ys.map (fun y : ℕ => skew (a+1 : ℕ) y)).prod *
    (ys.map (fun y : ℕ => upper (a+1 : ℕ) y)).prod := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have bounds := h y (by simp)
    have e := decrement_upper (x := ((a+1 : ℕ) : ℚ)) (y := (y:ℚ))
      (by exact_mod_cast bounds.2) (by exact_mod_cast bounds.1)
    simp only [Nat.cast_add_one,add_sub_cancel_right] at e
    simp only [List.map_cons,List.prod_cons,Nat.cast_add_one]
    rw [e,ih (fun y hy => h y (by simp [hy]))]
    push_cast
    ring

private theorem normalized_ratio (xs : List ℕ) (a : ℕ) (ys : List ℕ)
    (leftBig : ∀ x∈xs, a+1<x) (rightSmall : ∀ y∈ys, 1≤y ∧ y<a+1) :
    normalized (xs ++ a :: ys) =
      normalized (xs ++ (a+1) :: ys) * (a+1 : ℕ) *
      (xs.map (fun x : ℕ => lower x (a+1 : ℕ))).prod * (ys.map (fun y : ℕ => upper (a+1 : ℕ) y)).prod := by
  induction xs with
  | nil =>
    simp only [List.nil_append,List.map_nil,List.prod_nil,mul_one,normalized]
    rw [upper_prod a ys rightSmall, Nat.factorial_succ]
    push_cast
    field_simp
  | cons x xs ih =>
    have lt := leftBig x (by simp)
    have e := decrement_lower (x := (x:ℚ)) (y := ((a+1:ℕ) : ℚ))
      (by exact_mod_cast lt) (by exact_mod_cast (show 1≤a+1 by omega))
    simp only [Nat.cast_add_one,add_sub_cancel_right] at e
    simp only [List.cons_append,normalized,List.map_append,List.prod_append,
      List.map_cons,List.prod_cons,Nat.cast_add_one]
    rw [e,ih (fun y hy => leftBig y (by simp [hy]))]
    push_cast
    ring

/-- A single row deletion in the shifted hook product, retaining a final zero row. -/
theorem hook_ratio (xs : List ℕ) (a : ℕ) (ys : List ℕ)
    (leftBig : ∀ x∈xs, a+1<x) (rightSmall : ∀ y∈ys, 1≤y ∧ y<a+1) :
    hookValue (xs ++ a :: ys) * ((xs ++ (a+1) :: ys).sum : ℚ) =
      hookValue (xs ++ (a+1) :: ys) * (a+1 : ℕ) *
      (xs.map (fun x : ℕ => lower x (a+1 : ℕ))).prod * (ys.map (fun y : ℕ => upper (a+1 : ℕ) y)).prod := by
  have sum : (xs ++ (a+1) :: ys).sum=(xs ++ a :: ys).sum+1 := by
    simp only [List.sum_append,List.sum_cons]; omega
  unfold hookValue
  rw [sum,Nat.factorial_succ,normalized_ratio xs a ys leftBig rightSmall]
  push_cast
  ring

theorem hook_trailing_zero (xs : List ℕ) (pos : ∀ x∈xs, 0<x) :
    hookValue (xs++[0])=hookValue xs := by
  have z : normalized (xs++[0])=normalized xs := by
    induction xs with
    | nil => simp [normalized]
    | cons x xs ih =>
      have h : (x:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt (pos x (by simp)))
      simp [normalized,List.map_append,skew,h,ih (fun y hy => pos y (by simp [hy]))]
  simp [hookValue,z]

end FixedRowTableaux.HookBranch
end

section
namespace FixedRowTableaux.HookBranch

theorem branch1 (a : ℕ) :
    hookValue [a+1] = hookValue [a] := by
  have e1 := hook_ratio [] a []
    (by simp)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  simp only [List.nil_append,List.sum_cons,List.sum_nil,List.map_nil,
    List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  apply RectangleEquality.finish (RectangleEquality.negative e1); ring

theorem branch2 (a b : ℕ) (hab : b < a) :
    hookValue [a+1,b+1] = hookValue [a,b+1] + hookValue [a+1,b] := by
  have e1 := hook_ratio [] a [b+1]
    (by simp)
    (by intro t ht; simp at ht; omega)
  have e2 := hook_ratio [a+1] b []
    (by intro t ht; simp at ht; omega)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) + ((b : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  have total := two (by exact_mod_cast (show b+1<a+1 by omega) : ((b:ℚ)+1)<((a:ℚ)+1)) (by have h := Nat.cast_nonneg (α := ℚ) b; linarith : (1:ℚ) ≤ (b:ℚ)+1)
  simp only [List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  apply RectangleEquality.finish (RectangleEquality.minus (RectangleEquality.minus (RectangleEquality.negative e1) e2) (RectangleEquality.scaled (hookValue [a+1,b+1]) total)); ring

theorem branch3 (a b c : ℕ) (hab : b < a) (hbc : c < b) :
    hookValue [a+1,b+1,c+1] = hookValue [a,b+1,c+1] + hookValue [a+1,b,c+1] + hookValue [a+1,b+1,c] := by
  have e1 := hook_ratio [] a [b+1,c+1]
    (by simp)
    (by intro t ht; simp at ht; omega)
  have e2 := hook_ratio [a+1] b [c+1]
    (by intro t ht; simp at ht; omega)
    (by intro t ht; simp at ht; omega)
  have e3 := hook_ratio [a+1,b+1] c []
    (by intro t ht; simp at ht; omega)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) + ((b : ℚ)+1) + ((c : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  have total := three (by exact_mod_cast (show b+1<a+1 by omega) : ((b:ℚ)+1)<((a:ℚ)+1)) (by exact_mod_cast (show c+1<b+1 by omega) : ((c:ℚ)+1)<((b:ℚ)+1)) (by have h := Nat.cast_nonneg (α := ℚ) c; linarith : (1:ℚ) ≤ (c:ℚ)+1)
  simp only [List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  apply RectangleEquality.finish (RectangleEquality.minus (RectangleEquality.minus (RectangleEquality.minus (RectangleEquality.negative e1) e2) e3) (RectangleEquality.scaled (hookValue [a+1,b+1,c+1]) total)); ring

theorem branch4 (a b c d : ℕ) (hab : b < a) (hbc : c < b) (hcd : d < c) :
    hookValue [a+1,b+1,c+1,d+1] = hookValue [a,b+1,c+1,d+1] + hookValue [a+1,b,c+1,d+1] + hookValue [a+1,b+1,c,d+1] + hookValue [a+1,b+1,c+1,d] := by
  have e1 := hook_ratio [] a [b+1,c+1,d+1]
    (by simp)
    (by intro t ht; simp at ht; omega)
  have e2 := hook_ratio [a+1] b [c+1,d+1]
    (by intro t ht; simp at ht; omega)
    (by intro t ht; simp at ht; omega)
  have e3 := hook_ratio [a+1,b+1] c [d+1]
    (by intro t ht; simp at ht; omega)
    (by intro t ht; simp at ht; omega)
  have e4 := hook_ratio [a+1,b+1,c+1] d []
    (by intro t ht; simp at ht; omega)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) + ((b : ℚ)+1) + ((c : ℚ)+1) + ((d : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  have total := four (by exact_mod_cast (show b+1<a+1 by omega) : ((b:ℚ)+1)<((a:ℚ)+1)) (by exact_mod_cast (show c+1<b+1 by omega) : ((c:ℚ)+1)<((b:ℚ)+1)) (by exact_mod_cast (show d+1<c+1 by omega) : ((d:ℚ)+1)<((c:ℚ)+1)) (by have h := Nat.cast_nonneg (α := ℚ) d; linarith : (1:ℚ) ≤ (d:ℚ)+1)
  simp only [List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  apply RectangleEquality.finish (RectangleEquality.minus (RectangleEquality.minus (RectangleEquality.minus (RectangleEquality.minus (RectangleEquality.negative e1) e2) e3) e4) (RectangleEquality.scaled (hookValue [a+1,b+1,c+1,d+1]) total)); ring

end FixedRowTableaux.HookBranch
end

section
namespace FixedRowTableaux.HookBranch

theorem equal_rows_zero (k : ℕ) : hookValue [k,k]=0 := by
  simp [hookValue,normalized,skew]

/-- The numerical hook value of the shape obtained by deleting the forced last cell. -/
theorem short_pair_catalan (k : ℕ) : hookValue [k+1,k]=RectangleCatalan.value k := by
  have hc := RectangleCatalan.normalize k
  have hf := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2*k by omega)
  rw [show 2*k-k=k by omega] at hf
  have hfac := congrArg (fun z : ℕ => (z : ℚ)) hf
  simp only [Nat.cast_mul] at hfac
  have fac : ((k+1+k).factorial : ℚ)=((2*k : ℕ)+1 : ℚ)*( (2*k).factorial : ℚ) := by
    rw [show k+1+k=2*k+1 by omega,Nat.factorial_succ]
    push_cast
    ring
  simp only [hookValue,normalized,List.sum_cons,List.sum_nil,add_zero,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,mul_one,skew,fac]
  rw [Nat.factorial_succ]
  push_cast at *
  have pos : (k.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  apply RectangleEquality.finish (RectangleEquality.minus (RectangleEquality.scaled (-(2*(k:ℚ)+1)) hfac) (RectangleEquality.scaled ((2*(k:ℚ)+1)*(k.factorial:ℚ)^2) hc)); ring

end FixedRowTableaux.HookBranch
end

section
namespace FixedRowTableaux

/-- A removable end has neither a right neighbor nor a cell immediately below it. -/
def IsCorner {r : ℕ} (x : Row r) (i : Fin r) : Prop :=
  0 < x i ∧ ∀ j : Fin r, i.val+1 = j.val → x i = 1 ∨ x j + 1 < x i

def shorten {r : ℕ} (x : Row r) (i : Fin r) : Row r :=
  fun j => if j = i then x j - 1 else x j

/-- In a strict shape, the allowed deletions are exactly the positive row decrements
that leave a strict shape, including removal of a trailing singleton. -/
theorem corner_iff_strict_shorten {r : ℕ} {x : Row r} (strict : StrictRows x)
    (i : Fin r) (pos : 0 < x i) : IsCorner x i ↔ StrictRows (shorten x i) := by
  constructor
  · intro corner a b adj hb
    by_cases ai : a=i
    · subst a
      have bi : b≠i := by intro e; subst b; omega
      simp only [shorten,ite_eq_right bi] at hb
      simp [shorten,bi]
      have h := strict i b adj hb
      obtain h1|h1 := corner.2 b adj <;> omega
    · by_cases bi : b=i
      · subst b
        simp [shorten,ai]
        have h := strict a i adj pos
        omega
      · simpa [shorten,ai,bi] using strict a b adj (by simpa [shorten,bi] using hb)
  · intro child
    refine ⟨pos,?_⟩
    intro j adj
    have ji : j≠i := by intro e; subst j; omega
    by_cases zero : x j=0
    · omega
    · have h := child i j adj (by simp [shorten,ji]; omega)
      simp [shorten,ji] at h
      omega

private def endCell {r : ℕ} (x : Row r) (i : Fin r) (hi : 0 < x i) : ShiftCell x :=
  ⟨(i,i.val+x i-1),by constructor <;> dsimp <;> omega⟩

private theorem sink_iff {r : ℕ} {x : Row r} (p : ShiftCell x) :
    (∀ q, ¬ShiftEdge p q) ↔
    p.val.2+1 = p.val.1.val+x p.val.1 ∧ IsCorner x p.val.1 := by
  rcases p with ⟨⟨i,b⟩,lo,hi⟩
  change i.val ≤ b at lo
  change b < i.val+x i at hi
  change _ ↔ b+1=i.val+x i ∧ IsCorner x i
  constructor
  · intro sink
    have last : b+1=i.val+x i := by
      by_contra hn
      let q : ShiftCell x := ⟨(i,b+1),by constructor <;> dsimp <;> omega⟩
      exact sink q (Or.inl ⟨rfl,rfl⟩)
    refine ⟨last,by omega,?_⟩
    intro j ij
    by_contra! h
    let q : ShiftCell x := ⟨(j,b),by constructor <;> dsimp <;> omega⟩
    exact sink q (Or.inr ⟨ij,rfl⟩)
  · rintro ⟨last,_,below⟩ ⟨⟨j,c⟩,ql,qh⟩ e
    change j.val ≤ c at ql
    change c < j.val+x j at qh
    rcases e with ⟨u,v⟩ | ⟨u,v⟩
    · change i=j at u
      change b+1=c at v
      subst j
      omega
    · change i.val+1=j.val at u
      change b=c at v
      obtain h|h := below j u <;> omega

private def includeCell {r : ℕ} (x : Row r) (i : Fin r) (p : ShiftCell (shorten x i)) : ShiftCell x :=
  ⟨p.val,p.property.1,by
    have hp := p.property.2
    change p.val.2 < p.val.1.val + shorten x i p.val.1 at hp
    unfold shorten at hp
    split at hp <;> omega⟩

private theorem in_shorter {r : ℕ} (x : Row r) (i : Fin r) (hi : 0 < x i) (p : ShiftCell x) :
    p.val.2 < p.val.1.val + shorten x i p.val.1 ↔ p ≠ endCell x i hi := by
  rcases p with ⟨⟨j,b⟩,lo,ub⟩
  change b < j.val+shorten x i j ↔ _
  change b < j.val+x j at ub
  by_cases eq : j=i
  · subst j
    simp [shorten]
    constructor
    · intro h e
      have v := congrArg (fun p : ShiftCell x => p.val.2) e
      change b=i.val+x i-1 at v
      omega
    · intro ne
      by_contra! h
      apply ne
      apply Subtype.ext
      refine Prod.ext (by rfl) ?_
      change b=i.val+x i-1
      omega
  · simp only [shorten,ite_eq_right eq,ub,true_iff]
    exact fun e => eq (congrArg (fun p : ShiftCell x => p.val.1) e)

private theorem top_exists {r k : ℕ} {x : Row r} (size : ∑ i, x i = k+1)
    (L : ShiftTableaux x (k+1)) : ∃ p, L.val p=k+1 := by
  classical
  have b (i : Fin r) : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
  let _ : Fintype (ShiftCell x) := Fintype.ofEquiv _ (shiftCells b)
  have sz : Fintype.card (ShiftCell x) = k+1 := (Fintype.card_congr (shiftCells b).symm).trans ((rowSize b).trans size)
  let f (p : ShiftCell x) : Fin (k+1) := ⟨L.val p-1,by have := L.property.bounds p; omega⟩
  have inj : Function.Injective f := by
    intro p q e
    have v := congrArg Fin.val e
    change L.val p-1 = L.val q-1 at v
    have := L.property.bounds p
    have := L.property.bounds q
    exact L.property.inj (by omega)
  obtain ⟨p,e⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj,by simpa using sz⟩).2 ⟨k,by omega⟩
  have v := congrArg Fin.val e
  change L.val p-1=k at v
  have := L.property.bounds p
  exact ⟨p,by omega⟩

/-- Deleting a specified removable end carrying the greatest entry is a bijection. -/
private noncomputable def removeAt {r k : ℕ} (x : Row r) (i : Fin r) (hi : IsCorner x i) :
    {L : ShiftTableaux x (k+1) // L.val (endCell x i hi.1)=k+1} ≃ ShiftTableaux (shorten x i) k := by
  classical
  let v := endCell x i hi.1
  let incl := includeCell x i
  have exclude (p : ShiftCell (shorten x i)) : incl p ≠ v := (in_shorter x i hi.1 (incl p)).1 p.property.2
  let back (p : ShiftCell x) (h : p≠v) : ShiftCell (shorten x i) := ⟨p.val,p.property.1,(in_shorter x i hi.1 p).2 h⟩
  let ext (M : ShiftCell (shorten x i) → ℕ) (p : ShiftCell x) := if h : p=v then k+1 else M (back p h)
  have sink := (sink_iff v).2 ⟨by change i.val+x i-1+1=i.val+x i; have := hi.1; omega,hi⟩
  refine ⟨fun L => ⟨fun p => L.val.val (incl p),?_⟩,fun M => ⟨⟨ext M.val,?_⟩,by simp [ext,v]⟩,?_,?_⟩
  · refine ⟨fun p => ⟨(L.val.property.bounds _).1,?_⟩,?_,fun p q e => L.val.property.inc (incl p) (incl q) e⟩
    · have le := (L.val.property.bounds (incl p)).2
      have ne : L.val.val (incl p) ≠ L.val.val v := fun e => exclude p (L.val.property.inj e)
      have eq : L.val.val v=k+1 := L.property
      omega
    · intro p q e
      exact Subtype.ext (congrArg (fun z : ShiftCell x => z.val) (L.val.property.inj e))
  · refine ⟨?_,?_,?_⟩
    · intro p
      by_cases h : p=v
      · simp [ext,h]
      · simp only [ext,dite_eq_right h]
        have := M.property.bounds (back p h)
        omega
    · intro p q e
      by_cases pv : p=v <;> by_cases qv : q=v
      · exact pv.trans qv.symm
      · simp only [ext,dite_eq_left pv,dite_eq_right qv] at e
        have := M.property.bounds (back q qv)
        omega
      · simp only [ext,dite_eq_left qv,dite_eq_right pv] at e
        have := M.property.bounds (back p pv)
        omega
      · simp only [ext,dite_eq_right pv,dite_eq_right qv] at e
        exact Subtype.ext (congrArg (fun z : ShiftCell (shorten x i) => z.val) (M.property.inj e))
    · intro p q edge
      have pv : p≠v := fun e => sink q (e ▸ edge)
      by_cases qv : q=v
      · simp only [ext,dite_eq_right pv,dite_eq_left qv]
        have := M.property.bounds (back p pv)
        omega
      · simp only [ext,dite_eq_right pv,dite_eq_right qv]
        exact M.property.inc _ _ edge
  · intro L
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change ext _ p=L.val.val p
    by_cases pv : p=v
    · subst p; simpa [ext] using L.property.symm
    · simp only [ext,dite_eq_right pv]; rfl
  · intro M
    apply Subtype.ext
    funext p
    change ext M.val (incl p)=M.val p
    simp only [ext,dite_eq_right (exclude p)]
    rfl

noncomputable def tableauBranchEquiv {r k : ℕ} (x : Row r) (size : ∑ i, x i=k+1) :
    ShiftTableaux x (k+1) ≃ (i : {j // IsCorner x j}) × ShiftTableaux (shorten x i.val) k := by
  classical
  let top (L : ShiftTableaux x (k+1)) := (top_exists size L).choose
  have greatest (L : ShiftTableaux x (k+1)) : L.val (top L) = k+1 := (top_exists size L).choose_spec
  have sink (L) : ∀ q, ¬ShiftEdge (top L) q := by
    intro q e
    have := L.property.inc _ _ e
    have := L.property.bounds q
    have := greatest L
    omega
  let row (L) : {j // IsCorner x j} := ⟨(top L).val.1,((sink_iff _).1 (sink L)).2⟩
  have last (L) : top L = endCell x (row L).val (row L).property.1 := by
    apply Subtype.ext
    refine Prod.ext (by rfl) ?_
    change (top L).val.2 = (top L).val.1.val + x (top L).val.1 - 1
    have := ((sink_iff _).1 (sink L)).1
    omega
  refine (Equiv.sigmaFiberEquiv row).symm.trans (Equiv.sigmaCongrRight (fun i => ?_))
  refine Equiv.trans ?_ (removeAt x i.val i.property)
  apply Equiv.subtypeEquivRight
  intro L
  constructor
  · intro eq
    have h := last L
    rw [eq] at h
    exact h ▸ greatest L
  · intro h
    have e := L.property.inj ((greatest L).trans h.symm)
    exact Subtype.ext (congrArg (fun p : ShiftCell x => p.val.1) e)

open Classical in
theorem tableau_branch {r k : ℕ} (x : Row r) (size : ∑ i, x i=k+1) :
    shiftedCount x (k+1) = ∑ i : {j // IsCorner x j}, shiftedCount (shorten x i.val) k := by
  classical
  unfold shiftedCount
  rw [RectangleFinite.count_congr (tableauBranchEquiv x size),RectangleFinite.count_sigma]

end FixedRowTableaux
end

section
namespace FixedRowTableaux

open HookBranch

/-- Evaluate the strict shifted hook product after dropping trailing empty rows.
The empty diagram is represented by [0], whose hook value is one. -/
def hookFour (a b c d : ℕ) : ℚ :=
  if d ≠ 0 then hookValue [a,b,c,d] else
  if c ≠ 0 then hookValue [a,b,c] else
  if b ≠ 0 then hookValue [a,b] else hookValue [a]

def rowHook (x : Row 4) : ℚ := hookFour (x 0) (x 1) (x 2) (x 3)

theorem hookFour_pair {a : ℕ} (ha : 0<a) (b : ℕ) : hookFour a b 0 0 = hookValue [a,b] := by
  cases b with
  | zero => exact (hook_trailing_zero [a] (by simpa using ha)).symm
  | succ b => rfl

theorem hookFour_triple {a b : ℕ} (ha : 0<a) (hb : 0<b) (c : ℕ) :
    hookFour a b c 0 = hookValue [a,b,c] := by
  cases c with
  | zero =>
    rw [hookFour_pair ha]
    exact (hook_trailing_zero [a,b] (by simp [ha,hb])).symm
  | succ c => rfl

theorem hookFour_quad {a b c : ℕ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (d : ℕ) :
    hookFour a b c d = hookValue [a,b,c,d] := by
  cases d with
  | zero =>
    rw [hookFour_triple ha hb]
    exact (hook_trailing_zero [a,b,c] (by simp [ha,hb,hc])).symm
  | succ d => rfl

private theorem numeric_branch (a b c d : ℕ) (nonempty : 0<a)
    (ab : 0<b → b<a) (bc : 0<c → c<b) (cd : 0<d → d<c) :
    hookFour a b c d =
      (if 0<a then hookFour (a-1) b c d else 0) +
      (if 0<b then hookFour a (b-1) c d else 0) +
      (if 0<c then hookFour a b (c-1) d else 0) +
      (if 0<d then hookFour a b c (d-1) else 0) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  cases b with
  | zero =>
    have hc : c=0 := by omega
    have hd : d=0 := by omega
    subst c; subst d
    simpa [hookFour] using branch1 a
  | succ b =>
    cases c with
    | zero =>
      have hd : d=0 := by omega
      subst d
      simp only [Nat.zero_lt_succ, ↓reduceIte, lt_self_iff_false, Nat.add_one_sub_one, add_zero]
      rw [hookFour_pair (by omega) b]
      exact branch2 a b (by omega)
    | succ c =>
      cases d with
      | zero =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, lt_self_iff_false, Nat.add_one_sub_one, add_zero]
        rw [hookFour_triple (by omega) (by omega) c]
        exact branch3 a b c (by omega) (by omega)
      | succ d =>
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_one_sub_one]
        rw [hookFour_quad (by omega) (by omega) (by omega) d]
        exact branch4 a b c d (by omega) (by omega) (by omega)

/-- A forbidden positive decrement in a strict shape hits the next positive row. -/
theorem forbidden_tie {r : ℕ} {x : Row r} (hs : StrictRows x) (i : Fin r)
    (hp : 0 < x i) (bad : ¬IsCorner x i) :
    ∃ j : Fin r, i.val+1=j.val ∧ 0<x j ∧ x i=x j+1 := by
  by_contra! absent
  apply bad
  refine ⟨hp,?_⟩
  intro j adj
  by_cases p : 0<x j
  · have neq := absent j adj p
    have lt := hs i j adj p
    omega
  · omega

private theorem tie_top (t c d : ℕ) (ht : 0<t) : hookFour t t c d=0 := by
  simp [hookFour,hookValue,normalized,skew,ite_eq_right (Nat.ne_of_gt ht)]
private theorem tie_middle (a t d : ℕ) (ht : 0<t) : hookFour a t t d=0 := by
  simp [hookFour,hookValue,normalized,skew,ite_eq_right (Nat.ne_of_gt ht)]
private theorem tie_bottom (a b t : ℕ) (ht : 0<t) : hookFour a b t t=0 := by
  simp [hookFour,hookValue,normalized,skew,ite_eq_right (Nat.ne_of_gt ht)]

theorem forbidden_hook_zero {x : Row 4} (hs : StrictRows x) (i : Fin 4)
    (hp : 0<x i) (bad : ¬IsCorner x i) : rowHook (shorten x i)=0 := by
  obtain ⟨j,adj,hj,eq⟩ := forbidden_tie hs i hp bad
  rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> rcases RectangleFinite.fin_four j with rfl | rfl | rfl | rfl <;> norm_num at adj
  · change x 0=x 1+1 at eq
    simpa [rowHook,shorten,eq] using tie_top (x 1) (x 2) (x 3) hj
  · change x 1=x 2+1 at eq
    simpa [rowHook,shorten,eq] using tie_middle (x 0) (x 2) (x 3) hj
  · change x 2=x 3+1 at eq
    simpa [rowHook,shorten,eq] using tie_bottom (x 0) (x 1) (x 3) hj

open Classical in
theorem rowHook_branch {x : Row 4} {k : ℕ} (hs : StrictRows x) (sz : ∑ i, x i=k+1) :
    rowHook x = ∑ i : {j // IsCorner x j}, rowHook (shorten x i.val) := by
  classical
  let f (i : Fin 4) := if 0<x i then rowHook (shorten x i) else 0
  have ab := hs 0 1 (by decide)
  have bc := hs 1 2 (by decide)
  have cd := hs 2 3 (by decide)
  have pos : 0<x 0 := by rw [RectangleFinite.sum_four] at sz; omega
  calc
    rowHook x = ∑ i, f i := by
      rw [RectangleFinite.sum_four]
      simpa [f,rowHook,shorten] using numeric_branch (x 0) (x 1) (x 2) (x 3) pos ab bc cd
    _ = _ := by
      symm
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro i absent
        have bad : ¬IsCorner x i := fun h => absent ⟨⟨i,h⟩,rfl⟩
        by_cases hp : 0<x i
        · simp [f,hp,forbidden_hook_zero hs i hp bad]
        · simp [f,hp]
      · intro i
        simp [f,i.property.1]

private theorem empty_count {r : ℕ} (x : Row r) (zero : ∀ i, x i=0) :
    shiftedCount x 0=1 := by
  have empty (p : ShiftCell x) : False := by
    have lo := p.property.1
    have hi := p.property.2
    rw [zero, Nat.add_zero] at hi
    omega
  unfold shiftedCount
  apply RectangleFinite.count_one.mpr
  refine ⟨⟨fun _ => 0,⟨fun p => (empty p).elim,fun {p} => (empty p).elim,
    fun p => (empty p).elim⟩⟩,?_⟩
  intro L
  apply Subtype.ext
  funext p
  exact (empty p).elim

private theorem shorten_size {x : Row 4} (i : Fin 4) (hp : 0<x i) :
    (∑ j, shorten x i j) + 1 = ∑ j, x j := by
  rw [RectangleFinite.sum_four,RectangleFinite.sum_four]
  rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> simp [shorten]
  · change 0<x 0 at hp; omega
  · change 0<x 1 at hp; omega
  · change 0<x 2 at hp; omega
  · change 0<x 3 at hp; omega

/-- The shifted tableau count on every strict shape padded to four rows equals
the factorial hook product on its occupied rows. -/
theorem shiftedCount_eq_hookFour (k : ℕ) (x : Row 4) (hs : StrictRows x) (sz : ∑ i, x i=k) :
    (shiftedCount x k : ℚ) = rowHook x := by
  classical
  induction k generalizing x with
  | zero =>
    have zero (i : Fin 4) : x i=0 := by
      have bound : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
      omega
    simp [empty_count x zero,rowHook,zero,hookFour,hookValue,normalized]
  | succ k ih =>
    rw [tableau_branch x sz,rowHook_branch hs sz,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply ih
    · exact (corner_iff_strict_shorten hs i.val i.property.1).1 i.property
    · have small := shorten_size i.val i.property.1
      omega

end FixedRowTableaux
end

section
namespace A181198Reduction

open FixedRowTableaux FixedRowTableaux.HookBranch

/-- Contribution from a positive third row and a strictly shorter fourth row. -/
def hookTerm (n c d : ℕ) : ℚ := hookValue [n,n-1,c,d] * hookValue [n-d,n-c]

private def contribution (n : ℕ) (z : CutIndex n) : ℚ :=
  rowHook (FirstShape n z.val.1 z.val.2) * rowHook (LastShape n z.val.1 z.val.2)

open Classical in
private theorem count_eq_cut_hooks (n : ℕ) (hn : 2 ≤ n) :
    (fourRowSum n : ℚ) = ∑ z : CutIndex n, contribution n z := by
  classical
  unfold fourRowSum
  push_cast
  apply Finset.sum_congr rfl
  rintro ⟨⟨c,d⟩,good⟩ _
  unfold contribution
  apply congrArg₂ (· * ·)
  · apply shiftedCount_eq_hookFour _ _ (first_strict hn good)
    simp [RectangleFinite.sum_four,FirstShape,firstSize,fourRows]
  · apply shiftedCount_eq_hookFour
    · have bounds := good.1
      have order := good.2
      change StrictRows (LastShape n c.val d.val)
      unfold LastShape
      split <;> intro i j ij jp <;> rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> rcases RectangleFinite.fin_four j with rfl | rfl | rfl | rfl <;> simp_all [fourRows] <;> omega
    · simp only [LastShape,lastSize]
      split <;> simp [RectangleFinite.sum_four,fourRows]
      omega

abbrev PositiveCuts (n : ℕ) := (c : Fin (n-1)) × Fin c.val

private def decodeCut (n : ℕ) (hn : 2 ≤ n) : Option (PositiveCuts n) → CutIndex n
  | none => ⟨(⟨0,by omega⟩,⟨0,by omega⟩),by exact ⟨Nat.zero_le _,Or.inr ⟨rfl,rfl⟩⟩⟩
  | some ⟨c,d⟩ =>
    ⟨(⟨c.val,by have := c.isLt; omega⟩,⟨d.val,by have := c.isLt; have := d.isLt; omega⟩),
      by exact ⟨by change c.val ≤ n-2; have := c.isLt; omega,Or.inl d.isLt⟩⟩

private def encodeCut (n : ℕ) (hn : 2 ≤ n) (z : CutIndex n) : Option (PositiveCuts n) :=
  if eq : z.val.1.val=0 then none else some
    ⟨⟨z.val.1.val,by have := z.property.1; omega⟩,
     ⟨z.val.2.val,by have := z.property.2; change z.val.2.val < z.val.1.val; omega⟩⟩

private def cutsEquiv (n : ℕ) (hn : 2 ≤ n) : Option (PositiveCuts n) ≃ CutIndex n where
  toFun := decodeCut n hn
  invFun := encodeCut n hn
  left_inv
    | none => rfl
    | some ⟨c,d⟩ => by
      have h : c.val ≠ 0 := by have := d.isLt; omega
      simp [decodeCut,encodeCut,h]
  right_inv z := by
    rcases z with ⟨⟨c,d⟩,good⟩
    by_cases hc : c.val=0
    · have hd : d.val=0 := by have := good.2; change d.val<c.val ∨ c.val=0 ∧ d.val=0 at this; omega
      apply Subtype.ext
      exact Prod.ext (Fin.ext (by simp [encodeCut,decodeCut,hc])) (Fin.ext (by simp [encodeCut,decodeCut,hc,hd]))
    · apply Subtype.ext
      simp [encodeCut,decodeCut,hc]

private theorem cut_zero (n : ℕ) (hn : 2≤n) :
    contribution n (decodeCut n hn none) = RectangleCatalan.value (n-1)^2 := by
  change hookFour n (n-1) 0 0 * hookFour n (n-1) 0 0 = _
  rw [hookFour_pair (by omega)]
  have cat := short_pair_catalan (n-1)
  rw [show n-1+1=n by omega] at cat
  rw [cat,pow_two]

private theorem cut_positive (n : ℕ) (hn : 2≤n) (p : PositiveCuts n) :
    contribution n (decodeCut n hn (some p)) = hookTerm n p.1.val p.2.val := by
  rcases p with ⟨c,d⟩
  have cmax := c.isLt
  have dmax := d.isLt
  have cpos : c.val ≠ 0 := by omega
  change hookFour n (n-1) c.val d.val * rowHook (LastShape n c.val d.val) = _
  rw [hookFour_quad (by omega) (by omega) (by omega)]
  simp only [LastShape,ite_eq_right cpos]
  change _ * hookFour (n-d.val) (n-c.val) 0 0 = _
  rw [hookFour_pair (by omega)]
  rfl

/-- Corollary 3.6 and the four-row specialization of Vera López et al.,
with its exceptional Catalan-square term. -/
theorem fourRowSum_eq_hooks (n : ℕ) (hn : 2≤n) :
    (fourRowSum n : ℚ) = RectangleCatalan.value (n-1)^2 +
      ∑ c ∈ Finset.range (n-1), ∑ d ∈ Finset.range c, hookTerm n c d := by
  classical
  rw [count_eq_cut_hooks n hn]
  have e := (cutsEquiv n hn).sum_comp (contribution n)
  rw [← e,Fintype.sum_option]
  change contribution n (decodeCut n hn none) + (∑ p : PositiveCuts n, contribution n (decodeCut n hn (some p))) = _
  simp only [cut_zero n hn,cut_positive n hn]
  congr 1
  rw [Fintype.sum_sigma]
  simp only [Fin.sum_univ_eq_sum_range]
  exact Fin.sum_univ_eq_sum_range (fun c => ∑ d ∈ Finset.range c, hookTerm n c d) _

end A181198Reduction
end
