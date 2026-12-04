module

public import FourRowSource
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Equiv.Defs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

section
namespace RectangleFinite

/-- Count a finite type independently of the choice of enumeration. -/
noncomputable def count (α : Type*) : ℕ := by
  classical
  exact if _ : Finite α then @Fintype.card α (Fintype.ofFinite α) else 0

theorem count_fintype {α : Type*} [Fintype α] : count α = Fintype.card α := by
  classical
  unfold count
  rw [dite_eq_left (inferInstance : Finite α)]
  exact @Fintype.card_congr α α (Fintype.ofFinite α) inferInstance (Equiv.refl α)

theorem count_congr {α β : Type*} (e : α ≃ β) : count α = count β := by
  classical
  by_cases h : Finite α
  · let : Fintype α := Fintype.ofFinite α
    let : Fintype β := Fintype.ofEquiv α e
    rw [count_fintype, count_fintype]
    exact Fintype.card_congr e
  · have h' : ¬ Finite β := fun _ => h (Finite.of_injective e e.injective)
    simp [count, h, h']

theorem count_prod (α β : Type*) [Finite α] [Finite β] :
    count (α × β) = count α * count β := by
  let : Fintype α := Fintype.ofFinite α
  let : Fintype β := Fintype.ofFinite β
  simp only [count_fintype, Fintype.card_prod]

theorem count_sigma {α : Type*} {β : α → Type*} [Fintype α] [∀ i, Finite (β i)] :
    count (Sigma β) = ∑ i, count (β i) := by
  let (i : α) : Fintype (β i) := Fintype.ofFinite (β i)
  simp only [count_fintype, Fintype.card_sigma]

theorem count_one {α : Type*} [Finite α] : count α = 1 ↔ ∃ x : α, ∀ y, y = x := by
  let : Fintype α := Fintype.ofFinite α
  rw [count_fintype, Fintype.card_eq_one_iff]

theorem fin_four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have bound := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases h with h|h|h|h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

theorem sum_four {M : Type*} [AddCommMonoid M] (f : Fin 4 → M) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 := by
  have h : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  simp [h, add_assoc]

end RectangleFinite

namespace RectangleEquality

theorem scaled (c : ℚ) {a b : ℚ} (h : a = b) : c*a = c*b := congrArg (c*·) h
theorem plus {a b c d : ℚ} (h : a=b) (k : c=d) : a+c=b+d := congrArg₂ (·+·) h k
theorem minus {a b c d : ℚ} (h : a=b) (k : c=d) : a-c=b-d := congrArg₂ (·-·) h k
theorem negative {a b : ℚ} (h : a=b) : -a = -b := congrArg Neg.neg h
theorem finish {x y a b : ℚ} (h : a=b) (k : x-y=a-b) : x=y :=
  eq_of_sub_eq_zero (k.trans (h ▸ sub_self b))

end RectangleEquality
end

section
section
namespace FixedRowTableaux

abbrev Row (r : Nat) := Fin r → Nat

def Ordinary {r : Nat} (n : Nat) (x : Row r) : Prop :=
  (∀ i, x i ≤ n) ∧ ∀ i j, i < j → x j ≤ x i

def Legal {r : Nat} (n : Nat) (x : Row r) : Prop :=
  (∀ i, x i ≤ n) ∧ ∀ i j, i < j →
    x j < x i ∨ (x j = 0 ∧ x i = 0) ∨ (x j = n ∧ x i = n)

def Step {r : Nat} (x : Row r) (i : Fin r) (y : Row r) : Prop :=
  y i = x i + 1 ∧ ∀ j, j ≠ i → y j = x j

inductive Trace {r : Nat} (P : Row r → Prop) : Row r → List (Fin r) → Row r → Prop
  | nil {x} : P x → Trace P x [] x
  | cons {x y z i w} : P x → Step x i y → Trace P y w z → Trace P x (i::w) z

def stair {r : Nat} : Row r := fun i => i.rev.val
def shift {r : Nat} (x : Row r) : Row r := fun i => stair i + x i
def reflect {r : Nat} (n : Nat) (x : Row r) : Row r := fun i => n - x i.rev

theorem trace_append {r : Nat} {P : Row r → Prop} {x y z u v}
    (a : Trace P x u y) (b : Trace P y v z) : Trace P x (u++v) z := by
  induction a with
  | nil => exact b
  | cons h s _ ih => exact .cons h s (ih b)

theorem forget {r n : Nat} {x y : Row r} {w} (p : Trace (Legal n) x w y) :
    Trace (Ordinary n) x w y := by
  have weaken {z : Row r} (h : Legal n z) : Ordinary n z := by
    refine ⟨h.1, fun i j ij => ?_⟩
    rcases h.2 i j ij with hs | he | he <;> omega
  induction p with
  | nil h => exact .nil (weaken h)
  | cons h s _ ih => exact .cons (weaken h) s ih

theorem shift_trace {r m : Nat} {x y : Row r} {w} (p : Trace (Ordinary m) x w y) :
    Trace (Legal (m+(r-1))) (shift x) w (shift y) := by
  have legal {z : Row r} (h : Ordinary m z) : Legal (m+(r-1)) (shift z) := by
    constructor
    · intro i
      have h₁ := h.1 i
      have h₂ := i.rev.isLt
      simp only [shift, stair]
      omega
    · intro i j hij
      left
      have h₁ := h.2 i j hij
      have h₂ : j.rev.val < i.rev.val := Fin.rev_lt_rev.mpr hij
      simp only [shift, stair]
      omega
  induction p with
  | nil h => exact .nil (legal h)
  | cons h s _ ih =>
    exact .cons (legal h) ⟨by simp [shift,s.1,Nat.add_assoc],
      fun j hj => by simp [shift,s.2 j hj]⟩ ih

theorem reflect_legal {r n : Nat} {x : Row r} (h : Legal n x) : Legal n (reflect n x) := by
  constructor
  · intro i; exact Nat.sub_le _ _
  · intro i j hij
    have a := h.1 i.rev
    have b := h.1 j.rev
    rcases h.2 j.rev i.rev (Fin.rev_lt_rev.mpr hij) with hs | he | he
    · left; unfold reflect; omega
    · right; right; simp [reflect,he.1,he.2]
    · right; left; simp [reflect,he.1,he.2]

theorem reflect_trace {r n : Nat} {x y : Row r} {w} (p : Trace (Legal n) x w y) :
    Trace (Legal n) (reflect n y) (w.reverse.map Fin.rev) (reflect n x) := by
  induction p with
  | nil h => exact .nil (reflect_legal h)
  | @cons x y z i w h s rest ih =>
    have hy := (show Legal n _ from by cases rest with | nil h => exact h | cons h _ _ => exact h)
    rw [List.reverse_cons, List.map_append]
    apply trace_append ih
    apply Trace.cons (reflect_legal hy) _ (Trace.nil (reflect_legal h))
    constructor
    · simp only [reflect,Fin.rev_rev]
      have hi := hy.1 i
      obtain ⟨hs,_⟩ := s
      omega
    · intro j hj
      have hne : j.rev ≠ i := by
        intro e
        apply hj
        simpa using congrArg Fin.rev e
      simp [reflect, s.2 _ hne]

theorem staircase_lower {r m : Nat} {u v w : List (Fin r)}
    (a : Trace (Legal (m+(r-1))) (fun _ => 0) u stair)
    (b : Trace (Ordinary m) (fun _ => 0) v (fun _ => m))
    (c : Trace (Legal (m+(r-1))) (fun _ => 0) w stair) :
    Trace (Legal (m+(r-1))) (fun _ => 0) ((u++v)++w.reverse.map Fin.rev)
      (fun _ => m+(r-1)) := by
  have mid := shift_trace b
  have tail := reflect_trace c
  have first : shift (fun _ : Fin r => 0) = stair := by funext i; simp [shift]
  have last : shift (fun _ : Fin r => m) = reflect (m+(r-1)) stair := by
    funext i
    simp only [shift,reflect,stair,Fin.rev_rev,Fin.val_rev]
    have := i.isLt
    omega
  rw [first,last] at mid
  have endEq : reflect (m+(r-1)) (fun _ : Fin r => 0) = (fun _ => m+(r-1)) := by
    funext i; exact Nat.sub_zero _
  rw [endEq] at tail
  exact trace_append (trace_append a mid) tail

theorem decode_sections {r : Nat} {a b c d e f : List (Fin r)}
    (ha : a.length = d.length) (hb : b.length = e.length)
    (hw : (a++b)++c.reverse.map Fin.rev = (d++e)++f.reverse.map Fin.rev) :
    a = d ∧ b = e ∧ c = f := by
  have le : (a++b).length = (d++e).length := by simp [ha,hb]
  obtain ⟨ab,cf⟩ := List.append_inj hw le
  obtain ⟨ad,be⟩ := List.append_inj ab ha
  refine ⟨ad,be,?_⟩
  have h := congrArg (fun l : List (Fin r) => (l.map Fin.rev).reverse) cf
  simpa [List.map_map,Function.comp_def] using h

end FixedRowTableaux
end

section
namespace FixedRowTableaux

abbrev Cell (r n : ℕ) := Fin r × Fin n

inductive CellEdge {r n : ℕ} : Cell r n → Cell r n → Prop
  | right (i : Fin r) (j k : Fin n) (h : j.val + 1 = k.val) : CellEdge (i,j) (i,k)
  | down (i l : Fin r) (j : Fin n) (h : i.val + 1 = l.val) : CellEdge (i,j) (l,j)
  | downRight (i l : Fin r) (j k : Fin n) (h : i.val + 1 = l.val)
      (v : j.val + 1 = k.val) : CellEdge (i,j) (l,k)
  | downLeft (i l : Fin r) (j k : Fin n) (h : i.val + 1 = l.val)
      (v : j.val + 1 = k.val) : CellEdge (i,k) (l,j)

def ClosedPrefix {r n : ℕ} (S : Cell r n → Prop) :=
  ∀ ⦃p q⦄, CellEdge p q → S q → S p

def RowCells {r : ℕ} (n : ℕ) (x : Row r) (p : Cell r n) := p.2.val < x p.1

private theorem from_adjacent {k : ℕ} {R : Fin k → Fin k → Prop}
    (trans : ∀ a b c, R a b → R b c → R a c)
    (adj : ∀ a b, a.val + 1 = b.val → R a b)
    (a b : Fin k) (h : a.val < b.val) : R a b := by
  obtain ⟨b,hb⟩ := b
  induction b with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ b ih =>
    change a.val < b+1 at h
    by_cases e : a.val = b
    · exact adj _ _ (by simp [e])
    · exact trans _ ⟨b,by omega⟩ _ (ih (by omega) (show a.val < b by omega))
        (adj _ _ rfl)

theorem width_exists {r n : ℕ} (S : Cell r n → Prop) (i : Fin r) :
    ∃ b : ℕ, ∀ j : Fin n, b ≤ j.val → ¬S (i,j) :=
  ⟨n, fun j hj => (Nat.not_le_of_gt j.isLt hj).elim⟩

noncomputable def prefixWidth {r n : ℕ} (S : Cell r n → Prop) (i : Fin r) : ℕ := by
  classical
  exact Nat.find (width_exists S i)

theorem prefixWidth_le {r n : ℕ} (S : Cell r n → Prop) (i : Fin r) :
    prefixWidth S i ≤ n := by
  classical
  exact Nat.find_min' (width_exists S i) (fun j hj => (Nat.not_le_of_gt j.isLt hj).elim)

theorem mem_iff_width {r n : ℕ} {S : Cell r n → Prop} (hs : ClosedPrefix S)
    (i : Fin r) (j : Fin n) : S (i,j) ↔ j.val < prefixWidth S i := by
  classical
  constructor
  · intro hit
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.find_spec (width_exists S i) j h hit
  · intro hj
    by_contra miss
    have cap : ∀ k : Fin n, j.val ≤ k.val → ¬S (i,k) := by
      intro k le hit
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · exact miss ((show j = k from Fin.ext eq) ▸ hit)
      · apply miss
        exact from_adjacent (R := fun a b => S (i,b) → S (i,a))
          (fun _ _ _ f g v => f (g v)) (fun a b h => hs (.right i a b h)) j k lt hit
    exact (Nat.not_le_of_gt hj) (Nat.find_min' (width_exists S i) cap)

theorem rowCells_closed {r n : ℕ} {x : Row r} (h : Legal n x) :
    ClosedPrefix (RowCells n x) := by
  intro p q edge hit
  cases edge with
  | right i j k hk => change k.val < x i at hit; change j.val < x i; omega
  | down i l j hi =>
    change j.val < x l at hit
    change j.val < x i
    rcases h.2 i l (show i.val < l.val by omega) with a | a | a <;> omega
  | downRight i l j k hi hk =>
    change k.val < x l at hit
    change j.val < x i
    rcases h.2 i l (show i.val < l.val by omega) with a | a | a <;> omega
  | downLeft i l j k hi hk =>
    change j.val < x l at hit
    change k.val < x i
    have kb := k.isLt
    rcases h.2 i l (show i.val < l.val by omega) with a | a | a <;> omega

theorem width_legal {r n : ℕ} {S : Cell r n → Prop} (h : ClosedPrefix S) :
    Legal n (prefixWidth S) := by
  let x := prefixWidth S
  have bound (i : Fin r) : x i ≤ n := prefixWidth_le S i
  let R := fun i l : Fin r => x l < x i ∨ (x l = 0 ∧ x i = 0) ∨ (x l = n ∧ x i = n)
  have adj (i l : Fin r) (hi : i.val+1 = l.val) : R i l := by
    change x l < x i ∨ (x l = 0 ∧ x i = 0) ∨ (x l = n ∧ x i = n)
    have bi := bound i
    have bl := bound l
    by_cases zero : x l = 0
    · omega
    let j : Fin n := ⟨x l-1, by omega⟩
    have yes := (mem_iff_width h l j).2 (show j.val < x l by dsimp [j]; omega)
    have above : j.val < x i := (mem_iff_width h i j).1 (h (.down i l j hi) yes)
    by_cases full : x l = n
    · dsimp [j] at above; omega
    · let k : Fin n := ⟨x l,by omega⟩
      have v : j.val+1=k.val := by dsimp [j,k]; omega
      exact Or.inl ((mem_iff_width h i k).1 (h (.downLeft i l j k hi v) yes))
  refine ⟨bound, fun i l lt => from_adjacent (R := R) ?_ adj i l lt⟩
  intro a b c ab bc
  dsimp [R] at ab bc ⊢
  omega

theorem rowCells_injective {r n : ℕ} {x y : Row r}
    (hx : ∀ i, x i ≤ n) (hy : ∀ i, y i ≤ n) (e : RowCells n x = RowCells n y) : x = y := by
  funext i
  have cmp (j : Fin n) : j.val < x i ↔ j.val < y i :=
    Iff.of_eq (congrFun e (i,j))
  have bx := hx i
  have by' := hy i
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have bad := (cmp ⟨x i,by omega⟩).2 lt
    exact (Nat.lt_irrefl _) bad
  · have bad := (cmp ⟨y i,by omega⟩).1 lt
    exact (Nat.lt_irrefl _) bad

noncomputable def prefixShapeEquiv (r n : ℕ) :
    {S : Cell r n → Prop // ClosedPrefix S} ≃ {x : Row r // Legal n x} where
  toFun S := ⟨prefixWidth S.val, width_legal S.property⟩
  invFun x := ⟨RowCells n x.val, rowCells_closed x.property⟩
  left_inv S := by
    apply Subtype.ext
    funext p
    exact propext (mem_iff_width S.property p.1 p.2).symm
  right_inv x := by
    apply Subtype.ext
    apply rowCells_injective (fun i => prefixWidth_le _ i) x.property.1
    funext p
    exact propext (mem_iff_width (rowCells_closed x.property) p.1 p.2).symm

end FixedRowTableaux
end

section
namespace FixedRowTableaux

structure IsFilling {r n : ℕ} (M : Cell r n → ℕ) : Prop where
  bounds : ∀ p, 1 ≤ M p ∧ M p ≤ r*n
  inj : Function.Injective M
  increasing : ∀ ⦃p q⦄, CellEdge p q → M p < M q

def NewCell {r n : ℕ} (x : ℕ → Row r) (t : ℕ) (p : Cell r n) : Prop :=
  ¬RowCells n (x t) p ∧ RowCells n (x (t+1)) p

structure IsHistory {r : ℕ} (n : ℕ) (x : ℕ → Row r) : Prop where
  legal : ∀ t, Legal n (x t)
  mono : ∀ t u, t ≤ u → ∀ i, x t i ≤ x u i
  start : ∀ i, x 0 i = 0
  finish : ∀ i, x (r*n) i = n
  single : ∀ t, t < r*n → ∃! p : Cell r n, NewCell x t p

theorem label_exists {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (t : ℕ) (ht : t < r*n) :
    ∃ p, M p = t+1 := by
  let f : Cell r n → Fin (r*n) := fun p => ⟨M p-1,by have := h.bounds p; omega⟩
  have inj : Function.Injective f := by
    intro p q e
    have val := congrArg Fin.val e
    change M p-1=M q-1 at val
    have := h.bounds p
    have := h.bounds q
    exact h.inj (by omega)
  have bij := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by simp [Cell]⟩
  obtain ⟨p,e⟩ := bij.2 ⟨t,ht⟩
  have val := congrArg Fin.val e
  change M p-1=t at val
  have := h.bounds p
  exact ⟨p,by omega⟩

def below {r n : ℕ} (M : Cell r n → ℕ) (t : ℕ) (p : Cell r n) := M p ≤ t

theorem below_closed {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (t : ℕ) :
    ClosedPrefix (below M t) := fun _ _ edge hit => Nat.le_trans (Nat.le_of_lt (h.increasing edge)) hit

noncomputable def widths {r n : ℕ} (M : Cell r n → ℕ) (t : ℕ) := prefixWidth (below M t)

theorem below_widths {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (t : ℕ) (p : Cell r n) :
    M p ≤ t ↔ RowCells n (widths M t) p := mem_iff_width (below_closed h t) p.1 p.2

theorem widths_history {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) : IsHistory n (widths M) := by
  have bound (t i) : widths M t i ≤ n := prefixWidth_le _ _
  refine ⟨fun t => width_legal (below_closed h t), ?_, ?_, ?_, ?_⟩
  · intro t u le i
    by_contra! lt
    let j : Fin n := ⟨widths M u i,lt_of_lt_of_le lt (bound t i)⟩
    have hit := (below_widths h t (i,j)).2 lt
    exact (Nat.lt_irrefl _) ((below_widths h u (i,j)).1 (hit.trans le))
  · intro i
    by_contra ne
    let j : Fin n := ⟨0,by have := bound 0 i; omega⟩
    have hit := (below_widths h 0 (i,j)).2 (show 0 < widths M 0 i by omega)
    have := h.bounds (i,j)
    omega
  · intro i
    by_contra ne
    let j : Fin n := ⟨widths M (r*n) i,by have := bound (r*n) i; omega⟩
    exact (Nat.lt_irrefl _) ((below_widths h (r*n) (i,j)).1 (h.bounds (i,j)).2)
  · intro t ht
    have occurs (p : Cell r n) : NewCell (widths M) t p ↔ M p=t+1 := by
      unfold NewCell
      rw [← below_widths h, ← below_widths h]
      omega
    obtain ⟨p,hp⟩ := label_exists h t ht
    exact ⟨p,(occurs p).2 hp, fun q hq => h.inj (((occurs q).1 hq).trans hp.symm)⟩

theorem appears {r n : ℕ} {x : ℕ → Row r} (h : IsHistory n x) (p : Cell r n) :
    ∃ t, RowCells n (x t) p := ⟨r*n,by change p.2.val < x (r*n) p.1; rw [h.finish]; exact p.2.isLt⟩

noncomputable def entry {r n : ℕ} {x : ℕ → Row r} (h : IsHistory n x) (p : Cell r n) : ℕ := by
  classical
  exact Nat.find (appears h p)

theorem entry_le_iff {r n : ℕ} {x : ℕ → Row r} (h : IsHistory n x) (p : Cell r n) (t : ℕ) :
    entry h p ≤ t ↔ RowCells n (x t) p := by
  classical
  constructor
  · intro le
    exact Nat.lt_of_lt_of_le (Nat.find_spec (appears h p)) (h.mono _ _ le p.1)
  · exact Nat.find_min' (appears h p)

theorem entry_filling {r n : ℕ} {x : ℕ → Row r} (h : IsHistory n x) : IsFilling (entry h) := by
  have bounds (p : Cell r n) : 1 ≤ entry h p ∧ entry h p ≤ r*n := by
    constructor
    · by_contra! z
      have hit := (entry_le_iff h p 0).1 (by omega)
      change p.2.val < x 0 p.1 at hit
      rw [h.start] at hit
      omega
    · apply (entry_le_iff h p _).2
      change p.2.val < x (r*n) p.1
      rw [h.finish]
      exact p.2.isLt
  have newcell (p : Cell r n) (t : ℕ) (e : entry h p=t+1) : NewCell x t p := by
    unfold NewCell
    rw [← entry_le_iff h, ← entry_le_iff h, e]
    omega
  have inj : Function.Injective (entry h) := by
    intro p q e
    let t := entry h p - 1
    have hp := bounds p
    have ep : entry h p=t+1 := by dsimp [t]; omega
    have eq := e.symm.trans ep
    exact (h.single t (by omega)).unique (newcell p t ep) (newcell q t eq)
  refine ⟨bounds,inj,?_⟩
  intro p q edge
  have hit := (entry_le_iff h q (entry h q)).1 le_rfl
  have le := (entry_le_iff h p _).2 (rowCells_closed (h.legal _) edge hit)
  apply Nat.lt_of_le_of_ne le
  intro eq
  have ep := inj eq
  cases edge <;> simp_all

noncomputable def fillingHistoryEquiv (r n : ℕ) :
    {M : Cell r n → ℕ // IsFilling M} ≃ {x : ℕ → Row r // IsHistory n x} where
  toFun M := ⟨widths M.val, widths_history M.property⟩
  invFun x := ⟨entry x.property, entry_filling x.property⟩
  left_inv M := by
    apply Subtype.ext
    funext p
    apply Nat.le_antisymm
    · exact (entry_le_iff (widths_history M.property) p _).2 ((below_widths M.property _ p).1 le_rfl)
    · exact (below_widths M.property _ p).2 ((entry_le_iff (widths_history M.property) p _).1 le_rfl)
  right_inv x := by
    apply Subtype.ext
    funext t
    apply rowCells_injective (fun i => prefixWidth_le _ i) (x.property.legal t).1
    funext p
    exact propext ((below_widths (entry_filling x.property) t p).symm.trans (entry_le_iff x.property p t))

end FixedRowTableaux
end

section
namespace FixedRowTableaux

def fourRows (a b c d : ℕ) (i : Fin 4) : ℕ :=
  if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else d

def CutPair (n c d : ℕ) : Prop := c ≤ n-2 ∧ (d<c ∨ (c=0 ∧ d=0))

theorem cutPair_iff {n : ℕ} (hn : 2 ≤ n) (x : Row 4) :
    (Legal n x ∧ x 1=n-1) ↔
      ∃ c d, CutPair n c d ∧ x = fourRows n (n-1) c d := by
  constructor
  · rintro ⟨h,one⟩
    have a := h.2 0 1 (by decide)
    have b := h.2 1 2 (by decide)
    have c := h.2 2 3 (by decide)
    have hi := h.1 0
    have zero : x 0 = n := by omega
    refine ⟨x 2,x 3,⟨by omega,by omega⟩,?_⟩
    funext i
    rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl
    · exact zero
    · exact one
    · rfl
    · rfl
  · rintro ⟨c,d,⟨hc,hd⟩,rfl⟩
    refine ⟨⟨?_,?_⟩,rfl⟩
    · intro i
      rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> simp [fourRows] <;> omega
    · intro i j lt
      rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> rcases RectangleFinite.fin_four j with rfl | rfl | rfl | rfl <;> simp_all [fourRows] <;> omega

theorem after_cut_legal {n c d : ℕ} (hn : 2 ≤ n) (h : CutPair n c d) :
    Legal n (fourRows n n c d) := by
  obtain ⟨hc,hd⟩ := h
  constructor
  · intro i
    rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> simp [fourRows] <;> omega
  · intro i j lt
    rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> rcases RectangleFinite.fin_four j with rfl | rfl | rfl | rfl <;> simp_all [fourRows] <;> omega

def pivot (n : ℕ) (hn : 2 ≤ n) : Cell 4 n := (1,⟨n-1,by omega⟩)

theorem before_pivot {n : ℕ} (hn : 2 ≤ n) {M : Cell 4 n → ℕ} (h : IsFilling M) :
    ∃ c d, CutPair n c d ∧ widths M (M (pivot n hn)-1) = fourRows n (n-1) c d := by
  let p := pivot n hn
  let t := M p - 1
  have bp := h.bounds p
  have hmiss : ¬ RowCells n (widths M t) p := by
    rw [← below_widths h]; dsimp [t]; omega
  let j : Fin n := ⟨n-2,by omega⟩
  have lt : M (1,j) < M p := h.increasing (.right 1 j p.2 (by dsimp [j,p,pivot]; omega))
  have hit := (below_widths h t (1,j)).1 (show M (1,j) ≤ t by dsimp [t]; omega)
  change n-2 < widths M t 1 at hit
  change ¬n-1 < widths M t 1 at hmiss
  have row : widths M t 1 = n-1 := by omega
  exact (cutPair_iff hn (widths M t)).1 ⟨(widths_history h).legal t, row⟩

end FixedRowTableaux
end

section
namespace FixedRowTableaux

private def rowCode {r n : ℕ} (p : Cell r n) := p.2.val + n*p.1.val

private theorem code_strict {r n : ℕ} {p q : Cell r n} (e : CellEdge p q) : rowCode p < rowCode q := by
  cases e with
  | right i j k h =>
    change j.val+n*i.val < k.val+n*i.val; omega
  | down i l j h =>
    change j.val+n*i.val < j.val+n*l.val
    rw [← h, Nat.mul_succ]; have := j.isLt; omega
  | downRight i l j k h v =>
    change j.val+n*i.val < k.val+n*l.val
    rw [← h, Nat.mul_succ]; omega
  | downLeft i l j k h v =>
    change k.val+n*i.val < j.val+n*l.val
    rw [← h, Nat.mul_succ]; have := k.isLt; omega

private noncomputable def rankLabel {α : Type*} [Fintype α] (key : α → ℕ) (p : α) : ℕ :=
  (Finset.univ.filter (fun a => key a ≤ key p)).card

private theorem rank_strict {α : Type*} [Fintype α] (key : α → ℕ) {p q : α} (lt : key p < key q) :
    rankLabel key p < rankLabel key q := by
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset (fun a ha => Finset.mem_filter.mpr
    ⟨Finset.mem_univ a, ((Finset.mem_filter.mp ha).2).trans lt.le⟩)).2
  exact ⟨q,by simp,by simp [Nat.not_le_of_lt lt]⟩

/-- Place one available cell immediately after a specified closed prefix. -/
theorem realize_ideal {r n : ℕ} {S : Cell r n → Prop} (v : Cell r n)
    (hS : ClosedPrefix S) (miss : ¬S v) (ready : ClosedPrefix (fun p => S p ∨ p=v)) :
    ∃ M : Cell r n → ℕ, IsFilling M ∧ ∀ p, S p ↔ M p < M v := by
  classical
  let key (p : Cell r n) := if S p then rowCode p else if p=v then r*n else r*n+1+rowCode p
  have bound (p : Cell r n) : rowCode p < r*n := by
    calc
      rowCode p < p.1.val*n+n := by unfold rowCode; rw [Nat.mul_comm n]; have := p.2.isLt; omega
      _ = (p.1.val+1)*n := (Nat.succ_mul _ _).symm
      _ ≤ r*n := Nat.mul_le_mul_right n p.1.isLt
  have uniqueCode {p q : Cell r n} (eq : rowCode p = rowCode q) : p=q := by
    have hn : 0 < n := Nat.zero_lt_of_lt p.2.isLt
    change p.2.val+n*p.1.val = q.2.val+n*q.1.val at eq
    apply Prod.ext <;> apply Fin.ext
    · simpa only [Nat.add_mul_div_left _ _ hn,Nat.div_eq_of_lt p.2.isLt,
        Nat.div_eq_of_lt q.2.isLt,Nat.zero_add] using congrArg (· /n) eq
    · simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p.2.isLt,
        Nat.mod_eq_of_lt q.2.isLt] using congrArg (· %n) eq
  have inj : Function.Injective key := by
    intro p q eq
    have bp := bound p
    have bq := bound q
    dsimp only [key] at eq
    split at eq <;> split at eq <;> repeat first | split at eq
    all_goals first | exact uniqueCode (by omega) | grind
  have inc {p q : Cell r n} (e : CellEdge p q) : key p < key q := by
    have edge := code_strict e
    have bp := bound p
    have bq := bound q
    by_cases sq : S q
    · simp [key,sq,hS e sq,edge]
    · by_cases qv : q=v
      · have lower : S p ∨ p=v := ready e (Or.inr qv)
        have ne : p ≠ v := by intro ep; rw [ep,qv] at edge; omega
        simpa [key,qv,miss,lower.resolve_right ne] using bp
      · simp only [key,ite_eq_right sq,ite_eq_right qv]
        split <;> (repeat first | split) <;> omega
  let M := rankLabel key
  have mi : Function.Injective M := by
    intro p q eq
    rcases lt_trichotomy (key p) (key q) with lt | same | gt
    · exact ((rank_strict key lt).ne eq).elim
    · exact inj same
    · exact ((rank_strict key gt).ne eq.symm).elim
  refine ⟨M, ⟨?_, mi, fun _ _ e => rank_strict key (inc e)⟩, ?_⟩
  · intro p
    constructor
    · exact Finset.card_pos.mpr ⟨p,by simp⟩
    · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp [Cell])
  · intro p
    by_cases sp : S p
    · exact iff_of_true sp (rank_strict key (by simp [key,miss,sp,bound]))
    · apply iff_of_false sp
      by_cases eq : p=v
      · simp [eq]
      · exact (rank_strict key (p := v) (q := p) (by simp [key,miss,sp,eq]; omega)).asymm

theorem realize_cutPair {n c d : ℕ} (hn : 2 ≤ n) (good : CutPair n c d) :
    ∃ M : Cell 4 n → ℕ, IsFilling M ∧
      widths M (M (pivot n hn)-1) = fourRows n (n-1) c d := by
  let x := fourRows n (n-1) c d
  have legal : Legal n x := ((cutPair_iff hn x).2 ⟨c,d,good,rfl⟩).1
  have after : (fun p : Cell 4 n => RowCells n x p ∨ p=pivot n hn) =
      RowCells n (fourRows n n c d) := by
    funext ⟨i,j⟩
    apply propext
    have bj := j.isLt
    rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> simp [RowCells,x,fourRows,pivot,Fin.ext_iff]
    omega
  have miss : ¬RowCells n x (pivot n hn) := Nat.lt_irrefl _
  obtain ⟨M,hM,exactCut⟩ := realize_ideal (pivot n hn) (rowCells_closed legal) miss
    (after ▸ rowCells_closed (after_cut_legal hn good))
  refine ⟨M,hM,rowCells_injective (fun i => prefixWidth_le _ i) legal.1 ?_⟩
  funext p
  apply propext
  rw [← below_widths hM,exactCut]
  have := hM.bounds (pivot n hn)
  omega

end FixedRowTableaux
end

section
namespace FixedRowTableaux

structure OnCells {r n : ℕ} (S : Cell r n → Prop) (k : ℕ) (L : Subtype S → ℕ) : Prop where
  bounds : ∀ p, 1 ≤ L p ∧ L p ≤ k
  inj : Function.Injective L
  inc : ∀ p q, CellEdge p.val q.val → L p < L q

def Remainder {r n : ℕ} (S : Cell r n → Prop) (v p : Cell r n) := ¬S p ∧ p ≠ v

structure AtCut {r n : ℕ} (S : Cell r n → Prop) (v : Cell r n) (k : ℕ)
    (M : Cell r n → ℕ) : Prop extends IsFilling M where
  rank : M v=k+1
  before : ∀ p, S p ↔ M p < M v

private theorem past_rank {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    {M : Cell r n → ℕ} (h : AtCut S v k M) (p : Subtype (Remainder S v)) : k+1 < M p := by
  have ge := mt (h.before p).2 p.property.1
  have ne : M p ≠ M v := fun eq => p.property.2 (h.inj eq)
  have := h.rank
  omega

private theorem left_restriction {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    {M : Cell r n → ℕ} (h : AtCut S v k M) : OnCells S k (fun p => M p) := by
  refine ⟨fun p => ⟨(h.bounds p).1,?_⟩, fun _ _ e => Subtype.ext (h.inj e),
    fun _ _ e => h.increasing e⟩
  have := (h.before p).1 p.property
  have := h.rank
  omega

private theorem right_restriction {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    {M : Cell r n → ℕ} (h : AtCut S v k M) :
    OnCells (Remainder S v) (r*n-(k+1)) (fun p => M p-(k+1)) := by
  refine ⟨?_,?_,?_⟩
  · intro p
    have := past_rank h p
    have := (h.bounds p).2
    omega
  · intro p q eq
    apply Subtype.ext
    apply h.inj
    have := past_rank h p
    have := past_rank h q
    dsimp at eq
    omega
  · intro p q e
    have := past_rank h p
    have := h.increasing e
    omega

private noncomputable def glue {r n : ℕ} {S : Cell r n → Prop} {v : Cell r n} (k : ℕ)
    (L : Subtype S → ℕ) (R : Subtype (Remainder S v) → ℕ) (p : Cell r n) : ℕ := by
  classical
  exact if sp : S p then L ⟨p,sp⟩ else if eq : p=v then k+1 else k+1+R ⟨p,sp,eq⟩

private theorem glue_valid {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n} (hk : k < r*n)
    (hS : ClosedPrefix S) (miss : ¬S v) (ready : ClosedPrefix (fun p => S p ∨ p=v))
    {L : Subtype S → ℕ} {R : Subtype (Remainder S v) → ℕ}
    (hL : OnCells S k L) (hR : OnCells (Remainder S v) (r*n-(k+1)) R) :
    AtCut S v k (glue k L R) := by
  classical
  have pre (p) (h : S p) : glue k L R p=L ⟨p,h⟩ := by simp [glue,h]
  have mid : glue k L R v=k+1 := by simp [glue,miss]
  have post (p) (h : Remainder S v p) : glue k L R p=k+1+R ⟨p,h⟩ := by simp [glue,h.1,h.2]
  have splitAt (p : Cell r n) : S p ∨ p=v ∨ Remainder S v p := by unfold Remainder; tauto
  refine ⟨⟨?_,?_,?_⟩,mid,?_⟩
  · intro p
    rcases splitAt p with h | rfl | h
    · rw [pre p h]; have := hL.bounds ⟨p,h⟩; omega
    · rw [mid]; omega
    · rw [post p h]; have := hR.bounds ⟨p,h⟩; omega
  · intro p q eq
    rcases splitAt p with a | rfl | a <;> rcases splitAt q with b | rfl | b
    on_goal 5 => rfl
    all_goals first | rw [pre _ a] at eq | rw [post _ a] at eq | rw [mid] at eq
    all_goals first | rw [pre _ b] at eq | rw [post _ b] at eq | rw [mid] at eq
    any_goals first | exact congrArg Subtype.val (hL.inj eq) | exact congrArg Subtype.val (hR.inj (Nat.add_left_cancel eq))
    any_goals first | have := hL.bounds ⟨_,a⟩ | have := hR.bounds ⟨_,a⟩
    any_goals first | have := hL.bounds ⟨_,b⟩ | have := hR.bounds ⟨_,b⟩
    all_goals omega
  · intro p q edge
    rcases splitAt q with b | rfl | b
    · have a := hS edge b
      rw [pre _ a,pre _ b]
      exact hL.inc _ _ edge
    · have a := ready edge (Or.inr rfl)
      rcases a with a | eq
      · rw [pre _ a,mid]; have := hL.bounds ⟨_,a⟩; omega
      · subst p; cases edge <;> simp_all
    · rw [post _ b]
      rcases splitAt p with a | rfl | a
      · rw [pre _ a]; have := hL.bounds ⟨_,a⟩; omega
      · rw [mid]; have := hR.bounds ⟨_,b⟩; omega
      · rw [post _ a]; exact Nat.add_lt_add_left (hR.inc _ _ edge) _
  · intro p
    rw [mid]
    rcases splitAt p with a | rfl | a
    · rw [pre _ a]; have := hL.bounds ⟨_,a⟩; exact iff_of_true a (by omega)
    · simp [miss,mid]
    · rw [post _ a]; exact iff_of_false a.1 (by omega)

noncomputable def cutProductEquiv {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    (hk : k < r*n) (hS : ClosedPrefix S) (miss : ¬S v)
    (ready : ClosedPrefix (fun p => S p ∨ p=v)) :
    {M // AtCut S v k M} ≃
      {L // OnCells S k L} × {R // OnCells (Remainder S v) (r*n-(k+1)) R} where
  toFun M := (⟨fun p => M.val p,left_restriction M.property⟩,
              ⟨fun p => M.val p-(k+1),right_restriction M.property⟩)
  invFun z := ⟨glue k z.1.val z.2.val,glue_valid hk hS miss ready z.1.property z.2.property⟩
  left_inv M := by
    apply Subtype.ext
    funext p
    change glue k _ _ p=M.val p
    by_cases a : S p
    · simp [glue,a]
    · by_cases eq : p=v
      · subst p; simp [glue,miss,M.property.rank]
      · simp only [glue,dite_eq_right a,dite_eq_right eq]
        have pos : k+1 < M.val p := past_rank M.property ⟨p,a,eq⟩
        omega
  right_inv z := by
    apply Prod.ext <;> apply Subtype.ext <;> funext p
    · change glue k z.1.val z.2.val p.val=z.1.val p
      simp [glue,p.property]
    · change glue k z.1.val z.2.val p.val-(k+1)=z.2.val p
      simp [glue,p.property.1,p.property.2]

end FixedRowTableaux
end

section
namespace FixedRowTableaux

theorem before_card {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (v : Cell r n) :
    Fintype.card {p : Cell r n // M p < M v} = M v-1 := by
  let f (p : {p : Cell r n // M p < M v}) : Fin (M v-1) :=
    ⟨M p-1, by have := h.bounds p; have := p.property; omega⟩
  have bij : Function.Bijective f := by
    constructor
    · intro p q eq
      have val := congrArg Fin.val eq
      change M p.val-1 = M q.val-1 at val
      have := h.bounds p
      have := h.bounds q
      exact Subtype.ext (h.inj (by omega))
    · intro y
      have hy := y.isLt
      have hv := h.bounds v
      obtain ⟨p,hp⟩ := label_exists h y.val (by omega)
      exact ⟨⟨p,by omega⟩,Fin.ext (by change M p-1=y.val; omega)⟩
  rw [Fintype.card_congr (Equiv.ofBijective f bij), Fintype.card_fin]

def rotateCell {r n : ℕ} (p : Cell r n) : Cell r n := (p.1.rev,p.2.rev)

private theorem rev_adj {m : ℕ} {i j : Fin m} (h : i.val+1=j.val) :
    j.rev.val+1=i.rev.val := by
  have := j.isLt
  simp only [Fin.val_rev]
  omega

theorem rotate_edge {r n : ℕ} {p q : Cell r n} (e : CellEdge p q) :
    CellEdge (rotateCell q) (rotateCell p) := by
  cases e with
  | right i j k v => exact .right _ _ _ (rev_adj v)
  | down i l j u => exact .down _ _ _ (rev_adj u)
  | downRight i l j k u v => exact .downRight _ _ _ _ (rev_adj u) (rev_adj v)
  | downLeft i l j k u v => exact .downLeft _ _ _ _ (rev_adj u) (rev_adj v)

theorem rotated_remainder {n c d : ℕ} (hn : 2 ≤ n) (good : CutPair n c d) (p : Cell 4 n) :
    Remainder (RowCells n (fourRows n (n-1) c d)) (pivot n hn) p ↔
    RowCells n (fourRows (n-d) (n-c) 0 0) (rotateCell p) := by
  obtain ⟨i,j⟩ := p
  have hj := j.isLt
  obtain ⟨hc,hd⟩ := good
  rcases RectangleFinite.fin_four i with rfl | rfl | rfl | rfl <;> simp [Remainder,RowCells,fourRows,rotateCell,Fin.val_rev,pivot,Fin.ext_iff] <;> omega

end FixedRowTableaux
end

section
namespace A181198Reduction

open FixedRowTableaux
open OMA.S_oeis_a181198 (Incr a)

theorem edge_iff_incr {n : ℕ} (M : Fin 4 → Fin n → ℕ) :
    (∀ ⦃p q : Cell 4 n⦄, CellEdge p q → M p.1 p.2 < M q.1 q.2) ↔ Incr n M := by
  constructor
  · intro h
    exact ⟨fun i j k v => h (.right i j k v), fun i l j v => h (.down i l j v),
      fun i l j k u v => ⟨h (.downRight i l j k u v), h (.downLeft i l j k u v)⟩⟩
  · intro h p q edge
    obtain ⟨right,down,diag⟩ := h
    cases edge with
    | right i j k v => exact right i j k v
    | down i l j u => exact down i l j u
    | downRight i l j k u v => exact (diag i l j k u v).1
    | downLeft i l j k u v => exact (diag i l j k u v).2

noncomputable def sourceSet (n : ℕ) : Finset (Fin 4 → Fin n → ℕ) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin 4 => Fintype.piFinset fun _ : Fin n => Finset.Icc 1 (4*n)).filter
    (fun M => Function.Injective (fun p : Cell 4 n => M p.1 p.2) ∧ Incr n M))

theorem mem_sourceSet {n : ℕ} (M : Fin 4 → Fin n → ℕ) :
    M ∈ sourceSet n ↔ IsFilling (fun p : Cell 4 n => M p.1 p.2) := by
  classical
  simp only [sourceSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨b,inj,inc⟩
    exact ⟨fun p => b p.1 p.2, inj, (edge_iff_incr M).2 inc⟩
  · intro h
    exact ⟨fun i j => h.bounds (i,j), h.inj, (edge_iff_incr M).1 h.increasing⟩

noncomputable def sourceHistoryEquiv (n : ℕ) :
    ↥(sourceSet n) ≃ {x : ℕ → Row 4 // IsHistory n x} :=
  Equiv.trans (β := {M : Cell 4 n → ℕ // IsFilling M})
    { toFun := fun M => ⟨fun p => M.val p.1 p.2, (mem_sourceSet _).1 M.property⟩
      invFun := fun M => ⟨fun i j => M.val (i,j), (mem_sourceSet _).2 M.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fillingHistoryEquiv 4 n)

theorem source_count_histories (n : ℕ) :
    a n = RectangleFinite.count {x : ℕ → Row 4 // IsHistory n x} := by
  rw [← RectangleFinite.count_congr (sourceHistoryEquiv n), RectangleFinite.count_fintype, Fintype.card_coe]
  classical
  unfold a sourceSet
  congr 1
  ext M
  simp only [Finset.mem_filter]

end A181198Reduction
end
end
