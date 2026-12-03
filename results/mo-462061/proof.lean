import OMAStatements.S_mo_462061

namespace OMA.Mo462061

open CategoryTheory Limits

universe u v

-- Construct the coproduct from terms modulo equality in every common target.
inductive Expr (A B : Type u)
  | left : A → Expr A B
  | right : B → Expr A B
  | top : Expr A B
  | bot : Expr A B
  | sup : Expr A B → Expr A B → Expr A B
  | inf : Expr A B → Expr A B → Expr A B
  | imp : Expr A B → Expr A B → Expr A B

structure Model (A B : HeytAlg.{u}) where
  carrier : HeytAlg.{u}
  left : A ⟶ carrier
  right : B ⟶ carrier

def eval {A B : HeytAlg.{u}} (m : Model A B) : Expr A B → m.carrier
  | .left a => m.left.hom a
  | .right b => m.right.hom b
  | .top => ⊤
  | .bot => ⊥
  | .sup a b => eval m a ⊔ eval m b
  | .inf a b => eval m a ⊓ eval m b
  | .imp a b => eval m a ⇨ eval m b

def semanticEq (A B : HeytAlg.{u}) : Setoid (Expr A B) where
  r a b := ∀ m : Model A B, eval m a = eval m b
  iseqv := ⟨fun _ _ => rfl, fun h m => (h m).symm, fun h₁ h₂ m => (h₁ m).trans (h₂ m)⟩

def Cop (A B : HeytAlg.{u}) := Quotient (semanticEq A B)

def exprClass {A B : HeytAlg.{u}} (a : Expr A B) : Cop A B := Quotient.mk _ a

def readModel {A B : HeytAlg.{u}} (m : Model A B) (a : Cop A B) : m.carrier :=
  Quotient.lift (s := semanticEq A B) (eval m) (fun _ _ h => h m) a

def readAll {A B : HeytAlg.{u}} (a : Cop A B) (m : Model A B) : m.carrier :=
  readModel m a

theorem readAll_injective {A B : HeytAlg.{u}} : Function.Injective (@readAll A B) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b =>
      exact Quotient.sound (fun m => congrFun h m)

def liftBin {A B : HeytAlg.{u}} (op : Expr A B → Expr A B → Expr A B)
    (value : ∀ m : Model A B, m.carrier → m.carrier → m.carrier)
    (hvalue : ∀ m a b, eval m (op a b) = value m (eval m a) (eval m b))
    (a b : Cop A B) : Cop A B :=
  Quotient.liftOn₂ a b (fun x y => exprClass (op x y))
    (fun x y x' y' hx hy => Quotient.sound (fun m => by rw [hvalue, hvalue, hx m, hy m]))

instance {A B : HeytAlg.{u}} : Max (Cop A B) :=
  ⟨liftBin Expr.sup (fun _ a b => a ⊔ b) (fun _ _ _ => rfl)⟩

instance {A B : HeytAlg.{u}} : Min (Cop A B) :=
  ⟨liftBin Expr.inf (fun _ a b => a ⊓ b) (fun _ _ _ => rfl)⟩

instance {A B : HeytAlg.{u}} : HImp (Cop A B) :=
  ⟨liftBin Expr.imp (fun _ a b => a ⇨ b) (fun _ _ _ => rfl)⟩

instance {A B : HeytAlg.{u}} : Top (Cop A B) := ⟨exprClass .top⟩
instance {A B : HeytAlg.{u}} : Bot (Cop A B) := ⟨exprClass .bot⟩
instance {A B : HeytAlg.{u}} : Compl (Cop A B) := ⟨fun a => a ⇨ ⊥⟩
instance {A B : HeytAlg.{u}} : LE (Cop A B) := ⟨fun a b => readAll a ≤ readAll b⟩
instance {A B : HeytAlg.{u}} : LT (Cop A B) := ⟨fun a b => readAll a < readAll b⟩

theorem readAll_sup {A B : HeytAlg.{u}} (a b : Cop A B) :
    readAll (a ⊔ b) = readAll a ⊔ readAll b := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => rfl

theorem readAll_inf {A B : HeytAlg.{u}} (a b : Cop A B) :
    readAll (a ⊓ b) = readAll a ⊓ readAll b := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => rfl

theorem readAll_imp {A B : HeytAlg.{u}} (a b : Cop A B) :
    readAll (a ⇨ b) = readAll a ⇨ readAll b := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => rfl

instance {A B : HeytAlg.{u}} : HeytingAlgebra (Cop A B) :=
  Function.Injective.heytingAlgebra readAll readAll_injective Iff.rfl Iff.rfl
    readAll_sup readAll_inf rfl rfl
    (fun a => (readAll_imp a ⊥).trans (himp_bot _))
    readAll_imp

def copInl (A B : HeytAlg.{u}) : HeytingHom A (Cop A B) where
  toFun a := exprClass (.left a)
  map_sup' a b := readAll_injective (funext fun m => map_sup m.left.hom a b)
  map_inf' a b := readAll_injective (funext fun m => map_inf m.left.hom a b)
  map_bot' := readAll_injective (funext fun m => map_bot m.left.hom)
  map_himp' a b := readAll_injective (funext fun m => map_himp m.left.hom a b)

def copInr (A B : HeytAlg.{u}) : HeytingHom B (Cop A B) where
  toFun b := exprClass (.right b)
  map_sup' a b := readAll_injective (funext fun m => map_sup m.right.hom a b)
  map_inf' a b := readAll_injective (funext fun m => map_inf m.right.hom a b)
  map_bot' := readAll_injective (funext fun m => map_bot m.right.hom)
  map_himp' a b := readAll_injective (funext fun m => map_himp m.right.hom a b)

def copDesc {A B : HeytAlg.{u}} (m : Model A B) : HeytingHom (Cop A B) m.carrier where
  toFun := readModel m
  map_sup' a b := congrFun (readAll_sup a b) m
  map_inf' a b := congrFun (readAll_inf a b) m
  map_bot' := rfl
  map_himp' a b := congrFun (readAll_imp a b) m

abbrev copCofan (A B : HeytAlg.{u}) : BinaryCofan A B :=
  BinaryCofan.mk (HeytAlg.ofHom (copInl A B)) (HeytAlg.ofHom (copInr A B))

def copCofan_colimit (A B : HeytAlg.{u}) : IsColimit (copCofan A B) := by
  apply BinaryCofan.IsColimit.mk (copCofan A B)
    (fun {T} f g => HeytAlg.ofHom (copDesc (⟨T, f, g⟩ : Model A B)))
  · intro T f g
    apply HeytAlg.hom_ext
    ext a
    rfl
  · intro T f g
    apply HeytAlg.hom_ext
    ext b
    rfl
  · intro T f g m hl hr
    apply HeytAlg.hom_ext
    ext x
    let mapM : HeytingHom (Cop A B) T := m.hom
    change mapM x = readModel (⟨T, f, g⟩ : Model A B) x
    induction x using Quotient.inductionOn with
    | _ x =>
      change mapM (exprClass x) = eval (⟨T, f, g⟩ : Model A B) x
      induction x with
      | left a =>
        exact congrArg (fun k : A ⟶ T => k.hom a) hl
      | right b =>
        exact congrArg (fun k : B ⟶ T => k.hom b) hr
      | top => exact map_top mapM
      | bot => exact map_bot mapM
      | sup a b ha hb =>
        change mapM (exprClass a ⊔ exprClass b) = _
        exact (map_sup mapM (exprClass a) (exprClass b)).trans (congrArg₂ (· ⊔ ·) ha hb)
      | inf a b ha hb =>
        change mapM (exprClass a ⊓ exprClass b) = _
        exact (map_inf mapM (exprClass a) (exprClass b)).trans (congrArg₂ (· ⊓ ·) ha hb)
      | imp a b ha hb =>
        change mapM (exprClass a ⇨ exprClass b) = _
        exact (map_himp mapM (exprClass a) (exprClass b)).trans (congrArg₂ (· ⇨ ·) ha hb)

-- Node k sees itself and the nodes with indices at most k - 2.
inductive Frame : Type u
  | node : Nat → Frame

def Frame.index : Frame → Nat
  | .node n => n

instance : PartialOrder Frame.{u} where
  le a b := a.index = b.index ∨ a.index + 2 ≤ b.index
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    change a.index = b.index ∨ a.index + 2 ≤ b.index at hab
    change b.index = c.index ∨ b.index + 2 ≤ c.index at hbc
    omega
  le_antisymm a b hab hba := by
    cases a with
    | node a =>
      cases b with
      | node b =>
        change a = b ∨ a + 2 ≤ b at hab
        change b = a ∨ b + 2 ≤ a at hba
        congr 1
        omega

abbrev Stages := LowerSet Frame.{u}
abbrev Sequences := Nat → Stages.{u}

def ladder {α : Type v} [HeytingAlgebra α] (p : α) : Nat → α × α
  | 0 => (p ⇨ ⊥, p)
  | n + 1 => ((ladder p n).1 ⇨ (ladder p n).2, (ladder p n).1 ⊔ (ladder p n).2)

def start : Stages.{u} :=
  ⟨{j | j.index = 0}, by
    intro a b hab hb
    change b.index = a.index ∨ b.index + 2 ≤ a.index at hab
    change a.index = 0 at hb
    change b.index = 0
    omega⟩

def exclude (k : Nat) : Stages.{u} :=
  ⟨{j | ¬ Frame.node k ≤ j}, by
    intro a b hab ha hb
    exact ha (hb.trans hab)⟩

theorem mem_lower_imp {α : Type v} [Preorder α] (a b : LowerSet α) (j : α) :
    j ∈ a ⇨ b ↔ ∀ k ≤ j, k ∈ a → k ∈ b := by
  have principal (s : LowerSet α) : LowerSet.Iic j ≤ s ↔ j ∈ s := by
    constructor
    · intro h
      exact h (show j ∈ LowerSet.Iic j from le_rfl)
    · intro h k hk
      exact s.lower' hk h
  rw [← principal, le_himp_iff]
  constructor
  · intro h k hkj hka
    exact h (LowerSet.mem_inf_iff.mpr ⟨hkj, hka⟩)
  · intro h k hk
    obtain ⟨hkj, hka⟩ := LowerSet.mem_inf_iff.mp hk
    exact h k hkj hka

theorem ladder_index (n : Nat) :
    (∀ k : Nat, Frame.node k ∈ (ladder start.{u} n).1 ↔ k < n ∨ k = n + 1) ∧
      (∀ k : Nat, Frame.node k ∈ (ladder start.{u} n).2 ↔ k < n + 1) := by
  induction n with
  | zero =>
    constructor
    · intro k
      change Frame.node k ∈ start.{u} ⇨ ⊥ ↔ k < 0 ∨ k = 0 + 1
      rw [mem_lower_imp]
      constructor
      · intro h
        have h0 : ¬ (Frame.node 0 : Frame.{u}) ≤ Frame.node k := by
          intro hk
          have hbot := h (Frame.node 0) hk (show Frame.node 0 ∈ start.{u} from rfl)
          exact hbot
        change ¬ (0 = k ∨ 0 + 2 ≤ k) at h0
        omega
      · intro h j hj hp
        cases j with
        | node j =>
          change j = k ∨ j + 2 ≤ k at hj
          change j = 0 at hp
          omega
    · intro k
      change k = 0 ↔ k < 0 + 1
      omega
  | succ n ih =>
    obtain ⟨ha, hb⟩ := ih
    constructor
    · intro k
      change Frame.node k ∈ (ladder start.{u} n).1 ⇨ (ladder start.{u} n).2 ↔ _
      rw [mem_lower_imp]
      constructor
      · intro h
        have hnot : ¬ (Frame.node (n + 1) : Frame.{u}) ≤ Frame.node k := by
          intro hk
          have hmem := h _ hk ((ha _).2 (Or.inr rfl))
          have := (hb _).1 hmem
          omega
        change ¬ (n + 1 = k ∨ n + 1 + 2 ≤ k) at hnot
        omega
      · intro h j hj hm
        cases j with
        | node j =>
          change j = k ∨ j + 2 ≤ k at hj
          have hja := (ha j).1 hm
          apply (hb j).2
          omega
    · intro k
      change Frame.node k ∈ (ladder start.{u} n).1 ⊔ (ladder start.{u} n).2 ↔ _
      rw [LowerSet.mem_sup_iff, ha, hb]
      omega

def p : Sequences.{u} := fun _ => start

def q : Sequences.{u} := exclude

def d (n : Nat) : Sequences.{u} := (ladder p n).2 ⇨ q

theorem ladder_apply (n k : Nat) :
    ((ladder p.{u} n).1 k, (ladder p.{u} n).2 k) = ladder start.{u} n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ : (ladder p.{u} n).1 k = (ladder start.{u} n).1 := congrArg Prod.fst ih
    have h₂ : (ladder p.{u} n).2 k = (ladder start.{u} n).2 := congrArg Prod.snd ih
    change ((ladder p.{u} n).1 k ⇨ (ladder p.{u} n).2 k,
      (ladder p.{u} n).1 k ⊔ (ladder p.{u} n).2 k) = _
    rw [h₁, h₂]
    rfl

theorem d_eq_top (n k : Nat) (h : n + 1 ≤ k) : d.{u} n k = ⊤ := by
  change (ladder p.{u} n).2 k ⇨ exclude k = ⊤
  have he : (ladder p.{u} n).2 k = (ladder start.{u} n).2 :=
    congrArg Prod.snd (ladder_apply n k)
  rw [he, himp_eq_top_iff]
  intro j hj
  cases j with
  | node j =>
    have hj := (ladder_index.{u} n).2 j |>.mp hj
    change ¬ (k = j ∨ k + 2 ≤ j)
    omega

theorem d_not_top (k : Nat) : d.{u} k k ≠ ⊤ := by
  change (ladder p.{u} k).2 k ⇨ exclude k ≠ ⊤
  have he : (ladder p.{u} k).2 k = (ladder start.{u} k).2 :=
    congrArg Prod.snd (ladder_apply k k)
  rw [he]
  intro ht
  have h := himp_eq_top_iff.mp ht
  have hmem : Frame.node k ∈ (ladder start.{u} k).2 := (ladder_index.{u} k).2 k |>.mpr (by omega)
  have hexc : Frame.node k ∈ (exclude k : Stages.{u}) := h hmem
  exact hexc le_rfl

section

open Filter

abbrev Germs := Germ (atTop : Filter Nat) Stages.{u}

instance : HImp Germs.{u} := ⟨Germ.map₂ (· ⇨ ·)⟩
instance : Compl Germs.{u} := ⟨fun a => a ⇨ ⊥⟩

instance : GeneralizedHeytingAlgebra Germs.{u} where
  le_himp_iff a b c := by
    induction a using Germ.inductionOn with
    | _ a =>
      induction b using Germ.inductionOn with
      | _ b =>
        induction c using Germ.inductionOn with
        | _ c =>
          change ((a : Germs.{u}) ≤ ((fun k => b k ⇨ c k) : Nat → Stages.{u})) ↔
            (((fun k => a k ⊓ b k) : Nat → Stages.{u}) : Germs.{u}) ≤ (c : Germs.{u})
          rw [Germ.coe_le, Germ.coe_le]
          exact eventually_congr (Eventually.of_forall fun _ => le_himp_iff)

instance : HeytingAlgebra Germs.{u} where
  himp_bot _ := rfl

def germHom : HeytingHom Sequences.{u} Germs.{u} where
  toFun a := ↑a
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_bot' := rfl
  map_himp' _ _ := rfl

theorem germ_top_iff (a : Sequences.{u}) : germHom a = ⊤ ↔ ∃ k, ∀ j ≥ k, a j = ⊤ := by
  change (a : Germs.{u}) = ((fun _ => ⊤ : Sequences.{u}) : Germs.{u}) ↔ _
  rw [Germ.coe_eq]
  exact eventually_atTop

-- Each d n is eventually top, but at coordinate k the element d k is below top.
theorem germ_d (n : Nat) : germHom (d.{u} n) = ⊤ :=
  (germ_top_iff _).2 ⟨n + 1, fun k hk => d_eq_top n k hk⟩

theorem no_lower_germ (a : Sequences.{u}) (ht : germHom a = ⊤)
    (h : ∀ n : Nat, a ≤ d n) : False := by
  obtain ⟨k, hk⟩ := (germ_top_iff a).1 ht
  have hle : a k ≤ d k k := h k k
  rw [hk k le_rfl] at hle
  exact d_not_top k (top_le_iff.mp hle)


end

theorem restricted_agreement {α : Type v} [HeytingAlgebra α] {x a b : α}
    (hab : x ≤ a ⇨ b) (hba : x ≤ b ⇨ a) : x ⊓ a = x ⊓ b :=
  le_antisymm (le_inf inf_le_left (le_himp_iff.mp hab))
    (le_inf inf_le_left (le_himp_iff.mp hba))

theorem restricted_imp_le {α : Type v} [HeytingAlgebra α] {x a b a' b' : α}
    (ha : x ⊓ a = x ⊓ a') (hb : x ⊓ b = x ⊓ b') :
    x ⊓ (a ⇨ b) ≤ x ⊓ (a' ⇨ b') := by
  apply le_inf inf_le_left
  apply le_himp_iff.mpr
  calc
    (x ⊓ (a ⇨ b)) ⊓ a' = (x ⊓ a') ⊓ (a ⇨ b) := by ac_rfl
    _ = (x ⊓ a) ⊓ (a ⇨ b) := by rw [ha]
    _ ≤ x ⊓ b := by
      apply le_inf (inf_le_left.trans inf_le_left)
      exact (inf_le_inf inf_le_right le_rfl).trans
        ((inf_comm a (a ⇨ b)).le.trans (le_himp_iff.mp le_rfl))
    _ = x ⊓ b' := hb
    _ ≤ b' := inf_le_right

theorem restricted_imp {α : Type v} [HeytingAlgebra α] {x a b a' b' : α}
    (ha : x ⊓ a = x ⊓ a') (hb : x ⊓ b = x ⊓ b') :
    x ⊓ (a ⇨ b) = x ⊓ (a' ⇨ b') :=
  le_antisymm (restricted_imp_le ha hb) (restricted_imp_le ha.symm hb.symm)

theorem restricted_ladder {α : Type u} {β : Type v} [HeytingAlgebra α] [HeytingAlgebra β]
    (f g : HeytingHom α β) {p : α} {x : β} (hp : x ⊓ f p = x ⊓ g p) (n : Nat) :
    (x ⊓ f (ladder p n).1 = x ⊓ g (ladder p n).1) ∧
      (x ⊓ f (ladder p n).2 = x ⊓ g (ladder p n).2) := by
  induction n with
  | zero =>
    refine ⟨?_, hp⟩
    change x ⊓ f (p ⇨ ⊥) = x ⊓ g (p ⇨ ⊥)
    simp only [map_himp, map_bot]
    exact restricted_imp hp rfl
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih
    constructor
    · change x ⊓ f ((ladder p n).1 ⇨ (ladder p n).2) =
        x ⊓ g ((ladder p n).1 ⇨ (ladder p n).2)
      simp only [map_himp]
      exact restricted_imp h₁ h₂
    · change x ⊓ f ((ladder p n).1 ⊔ (ladder p n).2) =
        x ⊓ g ((ladder p n).1 ⊔ (ladder p n).2)
      simp only [SupHomClass.map_sup, inf_sup_left, h₁, h₂]

def agrees {α : Type v} [HeytingAlgebra α] (a b : α) : α :=
  (a ⇨ b) ⊓ (b ⇨ a)

theorem restricted_of_le_agrees {α : Type v} [HeytingAlgebra α] {x a b : α}
    (h : x ≤ agrees a b) : x ⊓ a = x ⊓ b :=
  restricted_agreement (h.trans inf_le_left) (h.trans inf_le_right)

end OMA.Mo462061

open OMA.Mo462061 CategoryTheory Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462061.main) := by
  intro adjoints
  let A := HeytAlg.of Sequences
  let B := HeytAlg.of Germs
  obtain ⟨⟨l, hl⟩, _⟩ := adjoints A B (copCofan A B) (copCofan_colimit A B)
  let f : HeytingHom Sequences (Cop A B) := copInl A B
  let g : HeytingHom Sequences (Cop A B) := (copInr A B).comp germHom
  -- The two copies of each generator agree after meeting with x.
  let x : Cop A B := agrees (f p) (g p) ⊓ agrees (f q) (g q)
  have he (a : Sequences) : l x ≤ a ↔ x ≤ f a := hl x a
  have hp : x ⊓ f p = x ⊓ g p := restricted_of_le_agrees inf_le_left
  have hq : x ⊓ f q = x ⊓ g q := restricted_of_le_agrees inf_le_right
  have hd (n : Nat) : x ≤ f (d n) := by
    have hh : x ⊓ f (d n) = x ⊓ g (d n) := by
      change x ⊓ f ((ladder p n).2 ⇨ q) = x ⊓ g ((ladder p n).2 ⇨ q)
      simp only [map_himp]
      exact restricted_imp (restricted_ladder f g hp n).2 hq
    have hg : g (d n) = ⊤ := by
      change copInr A B (germHom (d n)) = ⊤
      rw [germ_d, map_top]
    exact inf_eq_left.mp (hh.trans (by rw [hg, inf_top_eq]))
  let m : Model A B := ⟨B, HeytAlg.ofHom germHom, HeytAlg.ofHom (HeytingHom.id Germs)⟩
  let e := copDesc m
  have hf (a : Sequences) : e (f a) = germHom a := rfl
  have hg (a : Sequences) : e (g a) = germHom a := rfl
  have htop : e x = ⊤ := by
    change e (agrees (f p) (g p) ⊓ agrees (f q) (g q)) = ⊤
    simp only [agrees, map_inf, map_himp, hf, hg, himp_eq_top_iff.mpr le_rfl, inf_top_eq]
  have hbound : x ≤ f (l x) := (he (l x)).mp le_rfl
  have himage : e x ≤ e (f (l x)) := (OrderHomClass.mono e) hbound
  rw [htop, hf] at himage
  exact no_lower_germ (l x) (top_le_iff.mp himage) (fun n => (he (d n)).mpr (hd n))
