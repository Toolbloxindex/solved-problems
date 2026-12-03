-- sprint: S120
-- model: gpt-6.2-sol
-- Uses the computability lemmas, shift group, and forward implication from the prior Sol attempt.
import OMAStatements.S_mo_126392

import Mathlib.Computability.Halting
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring


namespace OMA.Mo126392

lemma re_of_dom {α β : Type} [Primcodable α] [Primcodable β]
    {p : α → Prop} {f : α →. β} (hf : Partrec f) (h : ∀ a, (f a).Dom ↔ p a) :
    REPred p :=
  hf.dom_re.of_eq h

lemma re_search {α : Type} [Primcodable α] {q : α × ℕ → Bool} (hq : Primrec q) :
    REPred fun a => ∃ n, q (a, n) = true := by
  let f (a : α) (n : ℕ) : Option Unit := bif q (a, n) then some () else none
  have hf : Primrec (fun x : α × ℕ => f x.1 x.2) :=
    Primrec.cond hq (Primrec.const _) (Primrec.const _)
  apply re_of_dom (Partrec.rfindOpt hf.to_comp)
  intro a
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, x, hx⟩
    exact ⟨n, by cases h : q (a, n) <;> simp_all [f]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, (), by simp [f, hn]⟩

lemma re_primitive {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    ∃ q : α × ℕ → Bool, Primrec q ∧
      (∀ a, p a ↔ ∃ n, q (a, n) = true) ∧
      ∀ a m n, m ≤ n → q (a, m) = true → q (a, n) = true := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.bind_decode₂_iff.mp
      (show Partrec (fun a => Part.assert (p a) (fun _ => Part.some ()) : α →. Unit) from hp))
  refine ⟨fun x => (Nat.Partrec.Code.evaln x.2 c (Encodable.encode x.1)).isSome,
    Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.const _)).pair (Primrec.encode.comp Primrec.fst))), ?_, ?_⟩
  · intro a
    have h : (c.eval (Encodable.encode a)).Dom ↔ p a := by
      rw [congrFun hc]
      simp [Encodable.decode₂, Encodable.encodek, Part.assert]
    rw [← h, Part.dom_iff_mem]
    simp only [Nat.Partrec.Code.evaln_complete]
    constructor
    · rintro ⟨x, k, hk⟩
      exact ⟨k, Option.isSome_iff_exists.mpr ⟨x, hk⟩⟩
    · rintro ⟨k, hk⟩
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk
      exact ⟨x, k, hx⟩
  · intro a m n hmn hm
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm
    exact Option.isSome_iff_exists.mpr ⟨x, Nat.Partrec.Code.evaln_mono hmn hx⟩

end OMA.Mo126392

namespace OMA.Mo126392

open OMA.S_mo_126392

abbrev Word (α : Type) := List (α × Bool)

def flipWord {α : Type} (w : Word α) : Word α :=
  w.reverse.map fun a => (a.1, !a.2)

lemma word_app {α : Type} (u v : Word α) :
    wordValue (u ++ v) = wordValue u * wordValue v := by
  induction u with
  | nil => simp [wordValue]
  | cons a u ih =>
    cases a
    simp only [List.cons_append, wordValue, List.foldr_cons] at ih ⊢
    rw [ih, mul_assoc]

lemma word_flip {α : Type} (u : Word α) :
    wordValue (flipWord u) = (wordValue u)⁻¹ := by
  induction u with
  | nil => simp [flipWord, wordValue]
  | cons a u ih =>
    rcases a with ⟨a, b⟩
    rw [show flipWord ((a, b) :: u) = flipWord u ++ [(a, !b)] by
      simp [flipWord]]
    rw [word_app, ih]
    cases b <;> simp [wordValue, mul_inv_rev]

lemma word_mk {α : Type} (w : Word α) : wordValue w = FreeGroup.mk w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨a, b⟩
    simp only [wordValue, List.foldr_cons]
    change (if b then FreeGroup.of a else (FreeGroup.of a)⁻¹) * wordValue w = _
    rw [ih]
    cases b <;> rfl

lemma word_surj (α : Type) : Function.Surjective (@wordValue α) := by
  intro x
  refine Quot.inductionOn x ?_
  intro w
  exact ⟨w, word_mk w⟩

abbrev Factor (α : Type) := Word α × Word α × Bool

def factorWord {α : Type} (f : Factor α) : Word α :=
  (f.1 ++ (bif f.2.2 then f.2.1 else flipWord f.2.1)) ++ flipWord f.1

def certWord {α : Type} (l : List (Factor α)) : Word α :=
  l.foldr (fun a w => factorWord a ++ w) []

lemma factor_value {α : Type} (f : Factor α) :
    wordValue (factorWord f) =
      wordValue f.1 * (if f.2.2 then wordValue f.2.1 else (wordValue f.2.1)⁻¹) *
        (wordValue f.1)⁻¹ := by
  cases h : f.2.2 <;> simp [factorWord, h, word_app, word_flip, mul_assoc]

lemma cert_value_cons {α : Type} (f : Factor α) (l : List (Factor α)) :
    wordValue (certWord (f :: l)) = wordValue (factorWord f) * wordValue (certWord l) :=
  word_app _ _

lemma cert_value_append {α : Type} (l m : List (Factor α)) :
    wordValue (certWord (l ++ m)) = wordValue (certWord l) * wordValue (certWord m) := by
  induction l with
  | nil => simp [certWord, wordValue]
  | cons a l ih => simp only [List.cons_append, cert_value_cons, ih, mul_assoc]

def ValidCert {α : Type} (r : Word α → Prop) (g : FreeGroup α) : Prop :=
  ∃ l : List (Factor α), (∀ a ∈ l, r a.2.1) ∧ wordValue (certWord l) = g

lemma validCert_one {α : Type} (r : Word α → Prop) : ValidCert r 1 :=
  ⟨[], by simp, rfl⟩

lemma validCert_mul {α : Type} {r : Word α → Prop} {g h : FreeGroup α}
    (hg : ValidCert r g) (hh : ValidCert r h) : ValidCert r (g * h) := by
  obtain ⟨l, hl, hle⟩ := hg
  obtain ⟨m, hm, hme⟩ := hh
  refine ⟨l ++ m, ?_, by rw [cert_value_append, hle, hme]⟩
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact hl _ hf
  · exact hm _ hf

lemma validCert_single {α : Type} {r : Word α → Prop} (f : Factor α)
    (hf : r f.2.1) : ValidCert r (wordValue (factorWord f)) :=
  ⟨[f], by simpa using hf, by simp [certWord, wordValue]⟩

lemma validCert_inv {α : Type} {r : Word α → Prop} {g : FreeGroup α}
    (hg : ValidCert r g) : ValidCert r g⁻¹ := by
  obtain ⟨l, hl, rfl⟩ := hg
  induction l with
  | nil => simpa [certWord, wordValue] using validCert_one r
  | cons a l ih =>
    rw [cert_value_cons, mul_inv_rev]
    apply validCert_mul (ih fun f hf => hl f (List.mem_cons_of_mem _ hf))
    obtain ⟨u, v, b⟩ := a
    have hv : r v := hl (u, v, b) List.mem_cons_self
    have hh := validCert_single (u, v, !b) hv
    cases b <;> simpa [factor_value, mul_inv_rev, mul_assoc] using hh

lemma normal_cert {α : Type} (r : Word α → Prop) (g : FreeGroup α) :
    g ∈ Subgroup.normalClosure (wordValue '' {w | r w}) ↔ ValidCert r g := by
  constructor
  · change g ∈ Subgroup.closure _ → _
    intro hg
    induction hg using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨_, ⟨v, hv, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp ha
      obtain ⟨c, hc⟩ := hc
      have ha' : a = (c : FreeGroup α) * wordValue v * (c : FreeGroup α)⁻¹ := by
        change (c : FreeGroup α) * wordValue v = a * (c : FreeGroup α) at hc
        rw [hc, mul_assoc, mul_inv_cancel, mul_one]
      obtain ⟨u, hu⟩ := word_surj α (c : FreeGroup α)
      rw [ha', ← hu]
      simpa [factor_value] using validCert_single (r := r) (u, v, true) hv
    | one => exact validCert_one r
    | mul _ _ _ _ ha hb => exact validCert_mul ha hb
    | inv _ _ h => exact validCert_inv h
  · rintro ⟨l, hl, rfl⟩
    let N := Subgroup.normalClosure (wordValue '' {w | r w})
    change wordValue (certWord l) ∈ N
    induction l with
    | nil => exact N.one_mem
    | cons a l ih =>
      rw [cert_value_cons, factor_value]
      apply N.mul_mem _ (ih fun f hf => hl f (List.mem_cons_of_mem _ hf))
      have ha : wordValue a.2.1 ∈ N :=
        Subgroup.subset_normalClosure ⟨_, hl _ (by simp), rfl⟩
      have hh : (if a.2.2 then wordValue a.2.1 else (wordValue a.2.1)⁻¹) ∈ N := by
        cases h : a.2.2 <;> simpa [h] using
          (show (if a.2.2 then wordValue a.2.1 else (wordValue a.2.1)⁻¹) ∈ N from
            by rw [h]; first | exact ha | exact N.inv_mem ha)
      exact Subgroup.Normal.conj_mem inferInstance _ hh _

lemma re_subst {α β : Type} [Primcodable α] [Primcodable β]
    {p : β → Prop} (hp : REPred p) {f : α → β} (hf : Computable f) :
    REPred fun x => p (f x) :=
  Partrec.comp hp hf

lemma re_pair {α : Type} [Primcodable α]
    {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun x => p x ∧ q x := by
  obtain ⟨f, hf, he, hm⟩ := re_primitive hp
  obtain ⟨g, hg, ge, gm⟩ := re_primitive hq
  apply REPred.of_eq (re_search (Primrec.and.comp hf hg))
  intro x
  simp only [Bool.and_eq_true, he, ge]
  constructor
  · rintro ⟨n, hn, hn'⟩
    exact ⟨⟨n, hn⟩, ⟨n, hn'⟩⟩
  · rintro ⟨⟨m, hm'⟩, ⟨n, hn'⟩⟩
    exact ⟨max m n, hm x m _ (le_max_left ..) hm', gm x n _ (le_max_right ..) hn'⟩

lemma re_exists {α β : Type} [Primcodable α] [Primcodable β]
    {p : α × β → Prop} (hp : REPred p) :
    REPred fun x => ∃ a : β, p (x, a) := by
  obtain ⟨q, hq, he, _⟩ := re_primitive hp
  let f (x : α × ℕ) :=
    Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := β × ℕ) x.2) false
      (fun b => q ((x.1, b.1), b.2))
  have hf : Primrec f :=
    Primrec.option_casesOn (g := fun (x : α × ℕ) (b : β × ℕ) => q ((x.1, b.1), b.2))
      (Primrec.decode.comp Primrec.snd) (Primrec.const false) (hq.comp ((Primrec.fst.comp Primrec.fst).pair
        (Primrec.fst.comp Primrec.snd) |>.pair (Primrec.snd.comp Primrec.snd)))
  apply REPred.of_eq (re_search hf)
  intro x
  constructor
  · rintro ⟨n, hn⟩
    cases h : Encodable.decode (α := β × ℕ) n with
    | none =>
      simp only [f, h] at hn
      cases hn
    | some a => exact ⟨a.1, (he _).mpr ⟨a.2, by simpa only [f, h] using hn⟩⟩
  · rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := (he _).mp ha
    exact ⟨Encodable.encode (a, n), by simp [f, Encodable.encodek, hn]⟩

lemma prim_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} (hf : Primrec f) {p : α × β → Bool} (hp : Primrec p) :
    Primrec fun a => ((f a).map fun b => p (a, b)).foldl (· && ·) true := by
  apply Primrec.list_foldl (h := fun (_ : α) (sb : Bool × Bool) => sb.1 && sb.2)
    (Primrec.list_map (g := fun a b => p (a, b)) hf hp) (Primrec.const true)
  exact Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

lemma fold_all (l : List Bool) (b : Bool) :
    l.foldl (· && ·) b = true ↔ b = true ∧ ∀ x ∈ l, x = true := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp [List.foldl_cons, ih, and_assoc]

lemma re_all {α : Type} [Primcodable α] {p : α → Prop} (hp : REPred p) :
    REPred fun l : List α => ∀ a ∈ l, p a := by
  obtain ⟨q, hq, he, hm⟩ := re_primitive hp
  have hq' := prim_all (α := List α × ℕ) (β := α) Primrec.fst
    (hq.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))
  refine (re_search hq').of_eq ?_
  intro l
  simp only [fold_all, true_and, List.forall_mem_map]
  constructor
  · rintro ⟨n, hn⟩ a ha
    exact (he a).mpr ⟨n, hn _ ha⟩
  · intro hl
    have H (l : List α) : (∀ a ∈ l, p a) → ∃ n, ∀ a ∈ l, q (a, n) = true := by
      induction l with
      | nil => exact fun _ => ⟨0, by simp⟩
      | cons a l ih =>
        intro h
        obtain ⟨n, hn⟩ := (he a).mp (h a List.mem_cons_self)
        obtain ⟨m, hm'⟩ := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
        refine ⟨max n m, ?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hm _ _ _ (le_max_left ..) hn
        · exact hm _ _ _ (le_max_right ..) (hm' _ hb)
    exact H l hl

def reduceStep {α : Type} [DecidableEq α] (a : α × Bool) (w : Word α) : Word α :=
  List.casesOn (motive := fun _ => Word α) w [a]
    (fun b l => if a = (b.1, !b.2) then l else a :: b :: l)

def reduceWord {α : Type} [DecidableEq α] (w : Word α) : Word α :=
  w.foldr reduceStep []

lemma reduceStep_red {α : Type} [DecidableEq α] (a : α × Bool) (l : Word α) :
    FreeGroup.Red (a :: l) (reduceStep a l) := by
  cases l with
  | nil => exact .refl
  | cons b l =>
    by_cases h : a = (b.1, !b.2)
    · subst a
      simp only [reduceStep, if_true]
      exact Relation.ReflTransGen.single (by
        simpa using (FreeGroup.Red.Step.not (L₁ := []) (L₂ := l) (x := b.1) (b := !b.2)))
    · change FreeGroup.Red (a :: b :: l) (if a = (b.1, !b.2) then l else a :: b :: l)
      rw [if_neg h]

lemma reduceStep_isReduced {α : Type} [DecidableEq α] (a : α × Bool) (l : Word α)
    (hl : FreeGroup.IsReduced l) : FreeGroup.IsReduced (reduceStep a l) := by
  cases l with
  | nil => exact FreeGroup.IsReduced.singleton
  | cons b l =>
    by_cases h : a = (b.1, !b.2)
    · change FreeGroup.IsReduced (if a = (b.1, !b.2) then l else a :: b :: l)
      rw [if_pos h]
      cases l with
      | nil => exact FreeGroup.IsReduced.nil
      | cons c l => exact (FreeGroup.isReduced_cons_cons.mp hl).2
    · change FreeGroup.IsReduced (if a = (b.1, !b.2) then l else a :: b :: l)
      simp only [if_neg h, FreeGroup.isReduced_cons_cons]
      refine ⟨?_, hl⟩
      intro he
      rcases a with ⟨a, c⟩
      rcases b with ⟨b, d⟩
      simp only at he
      subst b
      cases c <;> cases d <;> simp_all

lemma reduceWord_red {α : Type} [DecidableEq α] (l : Word α) :
    FreeGroup.Red l (reduceWord l) := by
  induction l with
  | nil => exact .refl
  | cons a l ih => exact (FreeGroup.Red.cons_cons ih).trans (reduceStep_red _ _)

lemma reduceWord_isReduced {α : Type} [DecidableEq α] (l : Word α) :
    FreeGroup.IsReduced (reduceWord l) := by
  induction l with
  | nil => exact FreeGroup.IsReduced.nil
  | cons a l ih => exact reduceStep_isReduced _ _ ih

lemma word_red_iff {α : Type} [DecidableEq α] (u v : Word α) :
    wordValue u = wordValue v ↔ reduceWord u = reduceWord v := by
  have h (w : Word α) : wordValue w = FreeGroup.mk (reduceWord w) := by
    rw [word_mk]
    exact FreeGroup.Red.exact.mpr ⟨_, reduceWord_red w, .refl⟩
  rw [h u, h v, FreeGroup.Red.exact]
  constructor
  · rintro ⟨z, hu, hv⟩
    exact ((reduceWord_isReduced u).red_iff_eq.mp hu).symm.trans
      ((reduceWord_isReduced v).red_iff_eq.mp hv)
  · rintro he
    exact ⟨reduceWord v, he ▸ .refl, .refl⟩

lemma prim_append {σ α : Type} [Primcodable σ] [Primcodable α]
    {f g : σ → Word α} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x ++ g x :=
  Primrec.list_append.comp hf hg

lemma prim_flip {α : Type} [Primcodable α] : Primrec (@flipWord α) :=
  Primrec.list_map Primrec.list_reverse
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.not.comp (Primrec.snd.comp Primrec.snd)))

lemma prim_factor {α : Type} [Primcodable α] : Primrec (@factorWord α) :=
  prim_append
    (prim_append Primrec.fst (Primrec.cond (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd) (prim_flip.comp (Primrec.fst.comp Primrec.snd))))
    (prim_flip.comp Primrec.fst)

lemma prim_cert {α : Type} [Primcodable α] : Primrec (@certWord α) :=
  Primrec.list_foldr (h := fun (_ : List (Factor α)) a => factorWord a.1 ++ a.2)
    Primrec.id (Primrec.const [])
    (prim_append (prim_factor.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

lemma prim_reduce {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec (@reduceWord α _) := by
  apply Primrec.list_foldr (h := fun (_ : Word α) a => reduceStep a.1 a.2)
    Primrec.id (Primrec.const [])
  change Primrec (fun p : Word α × ((α × Bool) × Word α) => reduceStep p.2.1 p.2.2)
  change Primrec (fun p : Word α × ((α × Bool) × Word α) =>
    List.casesOn (motive := fun _ => Word α) p.2.2 [p.2.1]
      (fun b l => if p.2.1 = (b.1, !b.2) then l else p.2.1 :: b :: l))
  apply Primrec.list_casesOn
    (h := fun (p : Word α × ((α × Bool) × Word α)) (q : (α × Bool) × Word α) =>
      if p.2.1 = (q.1.1, !q.1.2) then q.2 else p.2.1 :: q.1 :: q.2)
    (Primrec.snd.comp Primrec.snd)
  · exact Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const [])
  · let a : (Word α × ((α × Bool) × Word α)) × ((α × Bool) × Word α) → α × Bool :=
      fun x => x.1.2.1
    let b : (Word α × ((α × Bool) × Word α)) × ((α × Bool) × Word α) → α × Bool :=
      fun x => x.2.1
    have ha : Primrec a := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have hb : Primrec b := Primrec.fst.comp Primrec.snd
    have hb' : Primrec (fun x => ((b x).1, !(b x).2)) :=
      (Primrec.fst.comp hb).pair (Primrec.not.comp (Primrec.snd.comp hb))
    have ht : Primrec (fun x : (Word α × ((α × Bool) × Word α)) ×
        ((α × Bool) × Word α) => x.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact Primrec.ite (Primrec.eq.comp ha hb') ht
      (Primrec.list_cons.comp ha (Primrec.list_cons.comp hb ht))

lemma re_word_equal {α : Type} [Primcodable α] :
    REPred fun uv : Word α × Word α => wordValue uv.1 = wordValue uv.2 := by
  classical
  have hh : PrimrecPred (fun uv : Word α × Word α => reduceWord uv.1 = reduceWord uv.2) :=
    Primrec.eq.comp (prim_reduce.comp Primrec.fst) (prim_reduce.comp Primrec.snd)
  have hr : REPred (fun uv : Word α × Word α => reduceWord uv.1 = reduceWord uv.2) := by
    refine (re_search (hh.decide.comp (Primrec.fst : Primrec (Prod.fst : (Word α × Word α) × ℕ → _)))).of_eq ?_
    intro uv
    simp
  exact hr.of_eq (fun uv => (word_red_iff uv.1 uv.2).symm)

lemma re_presented_equal {α : Type} [Primcodable α] (r : Word α → Prop) (hr : REPred r) :
    REPred (fun uv : Word α × Word α =>
      PresentedGroup.mk (wordValue '' {w | r w}) (wordValue uv.1) =
        PresentedGroup.mk (wordValue '' {w | r w}) (wordValue uv.2)) := by
  have h₁ : REPred (fun f : Factor α => r f.2.1) :=
    re_subst hr (Primrec.fst.comp Primrec.snd).to_comp
  have hl : REPred (fun uvl : (Word α × Word α) × List (Factor α) =>
        ∀ f ∈ uvl.2, r f.2.1) :=
    re_subst (re_all h₁) Primrec.snd.to_comp
  have he : REPred (fun uvl : (Word α × Word α) × List (Factor α) =>
        wordValue (certWord uvl.2) = wordValue (uvl.1.1 ++ flipWord uvl.1.2)) :=
    re_subst re_word_equal
      ((prim_cert.comp Primrec.snd).pair (prim_append
        (Primrec.fst.comp Primrec.fst) (prim_flip.comp (Primrec.snd.comp Primrec.fst)))).to_comp
  refine (re_exists (re_pair hl he)).of_eq ?_
  intro uv
  change ValidCert r (wordValue (uv.1 ++ flipWord uv.2)) ↔ _
  rw [← normal_cert, word_app, word_flip]
  exact QuotientGroup.eq_iff_div_mem.symm

def equation {G : Type} [Group G] (d s t x y : G) (k : ℕ) : Prop :=
  ∃ f : G, f * d = d * f ∧ f * s = s * f ∧ f * t = t * f ∧
    f * x = (s ^ k * y * (s ^ k)⁻¹ * x) * f

def powWord {α : Type} (w : Word α) (n : ℕ) : Word α :=
  ((w ++ ·)^[n]) []

lemma word_pow {α : Type} (w : Word α) (n : ℕ) :
    wordValue (powWord w n) = wordValue w ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powWord, Function.iterate_succ_apply', word_app, ← powWord, ih, pow_succ']

lemma prim_pow_word {α : Type} [Primcodable α] (w : Word α) :
    Primrec (powWord w) :=
  Primrec.nat_iterate Primrec.id (Primrec.const []) (prim_append (Primrec.const w) Primrec.snd)

lemma re_equation {α G : Type} [Primcodable α] [Group G]
    (r : Word α → Prop) (hr : REPred r)
    (e : PresentedGroup (wordValue '' {w | r w}) ≃* G) (d s t x y : G) :
    REPred (equation d s t x y) := by
  let mk := PresentedGroup.mk (wordValue '' {w | r w})
  let ev (w : Word α) := e (mk (wordValue w))
  have hs : Function.Surjective ev :=
    e.surjective.comp ((PresentedGroup.mk_surjective _).comp (word_surj α))
  have ha (u v) : ev (u ++ v) = ev u * ev v := by simp [ev, word_app]
  have hi (u) : ev (flipWord u) = (ev u)⁻¹ := by simp [ev, word_flip]
  have hp (u n) : ev (powWord u n) = ev u ^ n := by simp [ev, word_pow]
  obtain ⟨dw, rfl⟩ := hs d
  obtain ⟨sw, rfl⟩ := hs s
  obtain ⟨tw, rfl⟩ := hs t
  obtain ⟨xw, rfl⟩ := hs x
  obtain ⟨yw, rfl⟩ := hs y
  let L (n : ℕ) := ((powWord sw n ++ yw) ++ flipWord (powWord sw n)) ++ xw
  have hL : Primrec L :=
    prim_append (prim_append (prim_append (prim_pow_word sw) (Primrec.const yw))
      (prim_flip.comp (prim_pow_word sw))) (Primrec.const xw)
  have he (f g : ℕ × Word α → Word α) (hf : Primrec f) (hg : Primrec g) :
      REPred fun p => ev (f p) = ev (g p) :=
    (re_subst (re_presented_equal r hr) (hf.pair hg).to_comp).of_eq
      (fun p => e.injective.eq_iff.symm)
  have hh (v : Word α) : REPred fun p : ℕ × Word α =>
      ev (p.2 ++ v) = ev (v ++ p.2) :=
    he _ _ (prim_append Primrec.snd (Primrec.const v))
      (prim_append (Primrec.const v) Primrec.snd)
  have hhx : REPred fun p : ℕ × Word α => ev (p.2 ++ xw) = ev (L p.1 ++ p.2) :=
    he _ _ (prim_append Primrec.snd (Primrec.const xw))
      (prim_append (hL.comp Primrec.fst) Primrec.snd)
  refine (re_exists (re_pair (hh dw) (re_pair (hh sw) (re_pair (hh tw) hhx)))).of_eq ?_
  intro n
  simp only [ha, L, hp, hi, equation]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨ev f, hf⟩
  · rintro ⟨f, hf⟩
    obtain ⟨w, rfl⟩ := hs f
    exact ⟨w, hf⟩

def intervalKnown (n i : ℕ) : Bool :=
  (Nat.Partrec.Code.evaln i (Denumerable.ofNat Nat.Partrec.Code n) 0).isSome

lemma prim_intervalKnown : Primrec (fun p : ℕ × ℕ => intervalKnown p.1 p.2) :=
  Primrec.option_isSome.comp
    (Nat.Partrec.Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst)).pair (Primrec.const 0)))

lemma no_re_unbounded :
    ¬ REPred (fun n : ℕ => ∀ i, intervalKnown n i = false) := by
  intro h
  have hh := re_subst h (Primrec.encode (α := Nat.Partrec.Code)).to_comp
  apply ComputablePred.halting_problem_not_re 0
  refine hh.of_eq ?_
  intro c
  simp only [intervalKnown, Denumerable.ofNat_encode]
  constructor
  · intro hn hc
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hc
    obtain ⟨i, hi⟩ := Nat.Partrec.Code.evaln_complete.mp hv
    have ht := Option.isSome_iff_exists.mpr ⟨v, hi⟩
    have hn' := hn i
    rw [ht] at hn'
    cases hn'
  · intro hc i
    cases hi : (Nat.Partrec.Code.evaln i c 0).isSome with
    | false => rfl
    | true =>
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hi
      exact (hc (Part.dom_iff_mem.mpr ⟨v, Nat.Partrec.Code.evaln_sound hv⟩)).elim

def sampleDist (i : ℕ) : ℕ := 4 ^ i

def sampleShift (n : ℕ) : ℕ := 2 * 4 ^ n

def allowedDist (d : ℕ) : Prop :=
  ∃ i n, d = sampleDist i + sampleShift n ∧ intervalKnown n i = false

lemma pow_four_mod (i : ℕ) : 4 ^ i % 4 = if i = 0 then 1 else 0 := by
  cases i with
  | zero => decide
  | succ i => simp [pow_succ]

lemma sample_pair_injective :
    Function.Injective (fun p : ℕ × ℕ => sampleDist p.1 + sampleShift p.2) := by
  have hp (i j : ℕ) (h : 4 ^ i = 4 ^ j) : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (ne_of_lt (Nat.pow_lt_pow_right (by decide) hij) h).elim
    · exact hij
    · exact (ne_of_gt (Nat.pow_lt_pow_right (by decide) hij) h).elim
  have flags (i k j l : ℕ) (h : 4 ^ i + 2 * 4 ^ k = 4 ^ j + 2 * 4 ^ l) :
      (i = 0 ↔ j = 0) ∧ (k = 0 ↔ l = 0) := by
    have H (a b : ℕ) :
        (4 ^ a + 2 * 4 ^ b) % 4 =
          ((if a = 0 then 1 else 0) + 2 * (if b = 0 then 1 else 0)) % 4 := by
      rw [Nat.add_mod (4 ^ a) (2 * 4 ^ b), Nat.mul_mod 2 (4 ^ b)]
      simp only [pow_four_mod]
      rw [Nat.add_mod ((if a = 0 then 1 else 0) : ℕ)]
      by_cases ha : a = 0 <;> simp [ha]
    have hmod := congrArg (· % 4) h
    rw [H, H] at hmod
    by_cases a : i = 0 <;> by_cases b : j = 0 <;>
      by_cases c : k = 0 <;> by_cases d : l = 0 <;> simp_all
  have aux (i k j l : ℕ) (h : 4 ^ i + 2 * 4 ^ k = 4 ^ j + 2 * 4 ^ l) :
      i = j ∧ k = l := by
    induction i generalizing k j l with
    | zero =>
      have hj := (flags 0 k j l h).1.mp rfl
      subst j
      exact ⟨rfl, hp _ _ (by omega)⟩
    | succ i ih =>
      obtain ⟨hi, hk⟩ := flags (i + 1) k j l h
      have hj : j ≠ 0 := fun h => Nat.succ_ne_zero _ (hi.mpr h)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      cases k with
      | zero =>
        have hl := hk.mp rfl
        subst l
        exact ⟨hp _ _ (by omega), rfl⟩
      | succ k =>
        have hl : l ≠ 0 := fun h => Nat.succ_ne_zero _ (hk.mpr h)
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
        have h' : 4 ^ i + 2 * 4 ^ k = 4 ^ j + 2 * 4 ^ l := by
          simp only [pow_succ] at h
          omega
        have res := ih k j l h'
        exact ⟨congrArg Nat.succ res.1, congrArg Nat.succ res.2⟩
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  exact Prod.ext (aux i k j l h).1 (aux i k j l h).2

lemma not_re_shifts : ¬ REPred (fun n : ℕ => ∀ i, allowedDist (sampleDist i + sampleShift n)) := by
  intro h
  apply no_re_unbounded
  refine h.of_eq ?_
  intro n
  constructor
  · intro hn i
    obtain ⟨j, m, hjm, hv⟩ := hn i
    have he : (i, n) = (j, m) := sample_pair_injective hjm
    cases he
    exact hv
  · intro hn i
    exact ⟨i, n, rfl, hn i⟩

lemma re_of_prim_pred {α : Type} [Primcodable α] {p : α → Prop}
    [DecidablePred p] (h : PrimrecPred p) : REPred p := by
  refine (re_search (h.decide.comp (Primrec.fst : Primrec (Prod.fst : α × ℕ → α)))).of_eq ?_
  intro a
  simp

lemma prim_sampleDist : Primrec sampleDist := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const (1 : ℕ))
    (h := fun _ x => 4 * x) (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [id_eq] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    exact (pow_succ' _ _).symm

lemma prim_sampleShift : Primrec sampleShift :=
  Primrec.nat_mul.comp (Primrec.const 2) prim_sampleDist

def requiredDist (d : ℕ) := ∃ i, d = sampleDist i

lemma re_requiredDist : REPred requiredDist :=
  re_exists (re_of_prim_pred (Primrec.eq.comp Primrec.fst (prim_sampleDist.comp Primrec.snd)))

lemma re_allowedDist : REPred allowedDist := by
  let f (p : ℕ × (ℕ × ℕ)) := sampleDist p.2.1 + sampleShift p.2.2
  have hf : Primrec f :=
    Primrec.nat_add.comp (prim_sampleDist.comp (Primrec.fst.comp Primrec.snd))
      (prim_sampleShift.comp (Primrec.snd.comp Primrec.snd))
  have hk : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => intervalKnown p.2.2 p.2.1 = false) :=
    Primrec.eq.comp (prim_intervalKnown.comp
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd))) (Primrec.const false)
  have he : PrimrecPred (fun p : ℕ × (ℕ × ℕ) => p.1 = f p) :=
    Primrec.eq.comp Primrec.fst hf
  refine (re_exists (re_pair (re_of_prim_pred he) (re_of_prim_pred hk))).of_eq ?_
  intro d
  constructor
  · rintro ⟨⟨i, n⟩, h⟩
    exact ⟨i, n, h⟩
  · rintro ⟨i, n, h⟩
    exact ⟨(i, n), h⟩

lemma sample_obstruction {G : Type} [Group G] (d s t x y : G)
    (h : ∀ k, equation d s t x y k ↔
      ∀ a : ℕ, requiredDist a → allowedDist (a + k)) :
    ¬ REPred (equation d s t x y) := by
  intro he
  apply not_re_shifts
  refine (re_subst he prim_sampleShift.to_comp).of_eq ?_
  intro n
  rw [h]
  constructor
  · intro hn i
    exact hn (sampleDist i) ⟨i, rfl⟩
  · rintro hn a ⟨i, rfl⟩
    exact hn i

lemma obstruction {G : Type} [Group G] (d s t x y : G)
    (h : ¬ REPred (equation d s t x y)) :
    ¬ RecursivelyPresented G := by
  intro hp
  apply h
  rcases hp with ⟨n, hn⟩ | hn
  · rcases hn with ⟨r, hr, ⟨e⟩⟩
    exact re_equation r hr e d s t x y
  · rcases hn with ⟨r, hr, ⟨e⟩⟩
    exact re_equation r hr e d s t x y

end OMA.Mo126392

namespace OMA.Mo126392

def bracket {G : Type} [Group G] (x y : G) : G := x * y * x⁻¹ * y⁻¹

lemma bracket_eq_one {G : Type} [Group G] {x y : G} :
    bracket x y = 1 ↔ Commute x y := by
  constructor
  · intro h
    change x * y = y * x
    calc
      x * y = bracket x y * (y * x) := by unfold bracket; group
      _ = y * x := by rw [h, one_mul]
  · intro h
    unfold bracket
    rw [h.eq]
    group

abbrev Indexed := Fin 4 × ℤ

def baseRels (A B : ℕ → Prop) : Set (FreeGroup Indexed) :=
  {u | (∃ x : FreeGroup Indexed, u = x ^ 3) ∨
    (∃ x y z : FreeGroup Indexed, u = bracket (bracket x y) z) ∨
    (∃ (i : ℤ) (d : ℕ), A d ∧ u = bracket (FreeGroup.of (1, i)) (FreeGroup.of (2, i + d))) ∨
    ∃ (i : ℤ) (d : ℕ), B d ∧ u = bracket (FreeGroup.of (0, i)) (FreeGroup.of (2, i + d))}

abbrev Base (A B : ℕ → Prop) := PresentedGroup (baseRels A B)

section

variable (A B : ℕ → Prop)

def gen (a : Fin 4) (i : ℤ) : Base A B := PresentedGroup.of (a, i)

lemma gen_def (a : Fin 4) (i : ℤ) :
    gen A B a i = PresentedGroup.mk (baseRels A B) (FreeGroup.of (a, i)) := rfl

lemma map_bracket {G H : Type} [Group G] [Group H] (f : G →* H) (x y : G) :
    f (bracket x y) = bracket (f x) (f y) := by simp [bracket]

lemma base_cube (x : Base A B) : x ^ 3 = 1 := by
  obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective _ x
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (Or.inl ⟨u, rfl⟩)

lemma base_class_two (x y z : Base A B) : bracket (bracket x y) z = 1 := by
  obtain ⟨u, rfl⟩ := PresentedGroup.mk_surjective _ x
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ y
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ z
  rw [← map_bracket, ← map_bracket]
  exact PresentedGroup.one_of_mem (Or.inr (Or.inl ⟨u, v, w, rfl⟩))

lemma base_comm_a (i : ℤ) (d : ℕ) (hd : A d) :
    Commute (gen A B 1 i) (gen A B 2 (i + d)) := by
  apply bracket_eq_one.mp
  rw [gen_def, gen_def, ← map_bracket]
  exact PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inl ⟨i, d, hd, rfl⟩)))

lemma base_comm_b (i : ℤ) (d : ℕ) (hd : B d) :
    Commute (gen A B 0 i) (gen A B 2 (i + d)) := by
  apply bracket_eq_one.mp
  rw [gen_def, gen_def, ← map_bracket]
  exact PresentedGroup.one_of_mem (Or.inr (Or.inr (Or.inr ⟨i, d, hd, rfl⟩)))

def liftBase {H : Type} [Group H] (f : Indexed → H)
    (cube : ∀ x : H, x ^ 3 = 1)
    (classTwo : ∀ x y z : H, bracket (bracket x y) z = 1)
    (ra : ∀ (i : ℤ) (d : ℕ), A d → Commute (f (1, i)) (f (2, i + d)))
    (rb : ∀ (i : ℤ) (d : ℕ), B d → Commute (f (0, i)) (f (2, i + d))) :
    Base A B →* H := by
  apply PresentedGroup.toGroup (f := f)
  intro w hw
  change _ ∨ _ ∨ _ ∨ _ at hw
  rcases hw with ⟨x, rfl⟩ | ⟨x, y, z, rfl⟩ | ⟨i, d, hd, rfl⟩ | ⟨i, d, hd, rfl⟩
  · rw [map_pow, cube]
  · simp only [map_bracket, classTwo]
  · simp only [map_bracket, FreeGroup.lift_apply_of, bracket_eq_one]
    exact ra i d hd
  · simp only [map_bracket, FreeGroup.lift_apply_of, bracket_eq_one]
    exact rb i d hd

@[simp] lemma liftBase_gen {H : Type} [Group H] (f : Indexed → H) (c ct ra rb) (a i) :
    liftBase A B f c ct ra rb (gen A B a i) = f (a,i) :=
  PresentedGroup.toGroup.of _

lemma baseHom_ext {H : Type} [Group H] {f g : Base A B →* H}
    (h : ∀ a i, f (gen A B a i) = g (gen A B a i)) : f = g :=
  PresentedGroup.ext (fun ai => h ai.1 ai.2)

lemma baseAut_ext {f g : MulAut (Base A B)}
    (h : ∀ a i, f (gen A B a i) = g (gen A B a i)) : f = g := by
  apply MulEquiv.ext
  intro n
  exact DFunLike.congr_fun (baseHom_ext A B (f := f.toMonoidHom) (g := g.toMonoidHom) h) n

def autoFromHom (f g : Base A B →* Base A B)
    (h₁ : ∀ a i, g (f (gen A B a i)) = gen A B a i)
    (h₂ : ∀ a i, f (g (gen A B a i)) = gen A B a i) :
    MulAut (Base A B) :=
  { f with
    toFun := f
    invFun := g
    left_inv := DFunLike.congr_fun (baseHom_ext A B (f := g.comp f) (g := MonoidHom.id _) h₁)
    right_inv := DFunLike.congr_fun (baseHom_ext A B (f := f.comp g) (g := MonoidHom.id _) h₂) }

def shiftBaseHom (k : ℤ) : Base A B →* Base A B :=
  liftBase A B (fun a => gen A B a.1 (a.2 + k)) (base_cube A B) (base_class_two A B)
    (fun i d h => by
      convert base_comm_a A B (i + k) d h using 2
      ring)
    (fun i d h => by
      convert base_comm_b A B (i + k) d h using 2
      ring)

@[simp] lemma shiftBaseHom_gen (k : ℤ) (a i) :
    shiftBaseHom A B k (gen A B a i) = gen A B a (i + k) :=
  liftBase_gen A B _ _ _ _ _ a i

def shiftBase (k : ℤ) : MulAut (Base A B) :=
  autoFromHom A B (shiftBaseHom A B k) (shiftBaseHom A B (-k))
    (fun a i => by simp)
    (fun a i => by simp)

@[simp] lemma shiftBase_gen (k : ℤ) (a i) :
    shiftBase A B k (gen A B a i) = gen A B a (i + k) :=
  shiftBaseHom_gen A B k a i

def shiftAction : Multiplicative ℤ →* MulAut (Base A B) where
  toFun k := shiftBase A B k.toAdd
  map_one' := baseAut_ext A B (fun a i => by simp)
  map_mul' k l := baseAut_ext A B (fun a i => by
    change shiftBase A B (k * l).toAdd (gen A B a i) =
      shiftBase A B k.toAdd (shiftBase A B l.toAdd (gen A B a i))
    simp only [shiftBase_gen]
    congr 1
    change i + (k.toAdd + l.toAdd) = i + l.toAdd + k.toAdd
    ring)

abbrev ShiftGroup := SemidirectProduct (Base A B) (Multiplicative ℤ) (shiftAction A B)

end

section

variable (A B : ℕ → Prop)

def addZSub (v : Fin 4) (k e : ℤ) (p : Indexed) : Base A B :=
  if p.1 = 3 then gen A B p.1 p.2 * (gen A B v (p.2 + k)) ^ e else gen A B p.1 p.2

def addZHom (v : Fin 4) (k e : ℤ) : Base A B →* Base A B :=
  liftBase A B (addZSub A B v k e) (base_cube A B) (base_class_two A B)
    (fun i d h => by
      simpa [addZSub, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide]
        using base_comm_a A B i d h)
    (fun i d h => by
      simpa [addZSub, show (0 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide]
        using base_comm_b A B i d h)

@[simp] lemma addZHom_gen (v : Fin 4) (k e : ℤ) (a i) :
    addZHom A B v k e (gen A B a i) = addZSub A B v k e (a, i) :=
  liftBase_gen A B _ _ _ _ _ a i

lemma addZHom_cancel (v : Fin 4) (hv : v ≠ 3) (k e : ℤ) (a : Fin 4) (i : ℤ) :
    addZHom A B v k (-e) (addZHom A B v k e (gen A B a i)) = gen A B a i := by
  by_cases ha : a = 3
  · simp [addZSub, ha, hv, mul_assoc]
  · simp [addZSub, ha]

def addZ (v : Fin 4) (hv : v ≠ 3) (k : ℤ) : MulAut (Base A B) :=
  autoFromHom A B (addZHom A B v k 1) (addZHom A B v k (-1))
    (addZHom_cancel A B v hv k 1)
    (fun a i => by simpa using addZHom_cancel A B v hv k (-1) a i)

@[simp] lemma addZ_gen (v : Fin 4) (hv : v ≠ 3) (k : ℤ) (a i) :
    addZ A B v hv k (gen A B a i) = addZSub A B v k 1 (a, i) :=
  addZHom_gen A B v k 1 a i

def moveZSub (k : ℤ) (p : Indexed) : Base A B :=
  if p.1 = 3 then gen A B p.1 (p.2 + k) else gen A B p.1 p.2

def moveZHom (k : ℤ) : Base A B →* Base A B :=
  liftBase A B (moveZSub A B k) (base_cube A B) (base_class_two A B)
    (fun i d h => by
      simpa [moveZSub, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide]
        using base_comm_a A B i d h)
    (fun i d h => by
      simpa [moveZSub, show (0 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide]
        using base_comm_b A B i d h)

@[simp] lemma moveZHom_gen (k : ℤ) (a i) :
    moveZHom A B k (gen A B a i) = moveZSub A B k (a, i) :=
  liftBase_gen A B _ _ _ _ _ a i

def moveZ (k : ℤ) : MulAut (Base A B) :=
  autoFromHom A B (moveZHom A B k) (moveZHom A B (-k))
    (fun a i => by by_cases h : a = 3 <;> simp [moveZSub, h])
    (fun a i => by by_cases h : a = 3 <;> simp [moveZSub, h])

@[simp] lemma moveZ_gen (k : ℤ) (a i) :
    moveZ A B k (gen A B a i) = moveZSub A B k (a, i) :=
  moveZHom_gen A B k a i

def shearSub (h e : ℤ) (p : Indexed) : Base A B :=
  if p.1 = 1 then (gen A B 0 (p.2 - h)) ^ e * gen A B p.1 p.2 else gen A B p.1 p.2

def shearHom (h e : ℤ)
    (hc : ∀ d : ℕ, A d → ∃ d' : ℕ, B d' ∧ (d' : ℤ) = d + h) : Base A B →* Base A B :=
  liftBase A B (shearSub A B h e) (base_cube A B) (base_class_two A B)
    (fun i d hd => by
      obtain ⟨d', hd', he⟩ := hc d hd
      have hh := base_comm_b A B (i - h) d' hd'
      rw [he, show i - h + (↑d + h) = i + ↑d by ring] at hh
      simp only [shearSub, if_neg (show (2 : Fin 4) ≠ 1 by decide)]
      exact (hh.zpow_left e).mul_left (base_comm_a A B i d hd))
    (fun i d hd => by
      simpa [shearSub, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide]
        using base_comm_b A B i d hd)

@[simp] lemma shearHom_gen (h e : ℤ) (hc) (a i) :
    shearHom A B h e hc (gen A B a i) = shearSub A B h e (a, i) :=
  liftBase_gen A B _ _ _ _ _ a i

lemma shearHom_cancel (h e : ℤ) (hc) (a : Fin 4) (i : ℤ) :
    shearHom A B h (-e) hc (shearHom A B h e hc (gen A B a i)) = gen A B a i := by
  by_cases ha : a = 1
  · simp [shearSub, ha, show (0 : Fin 4) ≠ 1 by decide, ← mul_assoc]
  · simp [shearSub, ha]

def shear (h : ℤ) (hc : ∀ d : ℕ, A d → ∃ d' : ℕ, B d' ∧ (d' : ℤ) = d + h) : MulAut (Base A B) :=
  autoFromHom A B (shearHom A B h 1 hc) (shearHom A B h (-1) hc)
    (shearHom_cancel A B h 1 hc)
    (fun a i => by simpa using shearHom_cancel A B h (-1) hc a i)

@[simp] lemma shear_gen (h : ℤ) (hc) (a i) :
    shear A B h hc (gen A B a i) = shearSub A B h 1 (a, i) :=
  shearHom_gen A B h 1 hc a i

end

section

variable (A B : ℕ → Prop)

def extendAut (u : MulAut (Base A B)) (h : ∀ k : ℤ, Commute u (shiftBase A B k)) :
    MulAut (ShiftGroup A B) where
  toFun g := ⟨u g.left, g.right⟩
  invFun g := ⟨u.symm g.left, g.right⟩
  left_inv g := SemidirectProduct.ext (u.symm_apply_apply _) rfl
  right_inv g := SemidirectProduct.ext (u.apply_symm_apply _) rfl
  map_mul' x y := by
    refine SemidirectProduct.ext ?_ ?_
    · simp only [SemidirectProduct.mul_left, map_mul]
      change u x.left * u (shiftBase A B x.right.toAdd y.left) =
        u x.left * shiftBase A B x.right.toAdd (u y.left)
      rw [show u (shiftBase A B x.right.toAdd y.left) =
        shiftBase A B x.right.toAdd (u y.left) from
          DFunLike.congr_fun (h x.right.toAdd).eq y.left]
    · rfl

lemma extendAut_left (u : MulAut (Base A B)) (h) (g : ShiftGroup A B) :
    (extendAut A B u h g).left = u g.left := rfl

lemma extendAut_right (u : MulAut (Base A B)) (h) (g : ShiftGroup A B) :
    (extendAut A B u h g).right = g.right := rfl

lemma addZ_comm (v : Fin 4) (hv : v ≠ 3) (off k : ℤ) :
    Commute (addZ A B v hv off) (shiftBase A B k) := by
  apply baseAut_ext A B
  intro a i
  simp only [MulAut.mul_apply, addZ_gen, shiftBase_gen]
  by_cases ha : a = 3
  · simp [addZSub, ha, add_right_comm]
  · simp [addZSub, ha]

lemma moveZ_comm (off k : ℤ) : Commute (moveZ A B off) (shiftBase A B k) := by
  apply baseAut_ext A B
  intro a i
  simp only [MulAut.mul_apply, moveZ_gen, shiftBase_gen]
  by_cases ha : a = 3 <;> simp [moveZSub, ha, add_right_comm]

lemma shear_comm (h : ℤ) (hc) (k : ℤ) :
    Commute (shear A B h hc) (shiftBase A B k) := by
  apply baseAut_ext A B
  intro a i
  simp only [MulAut.mul_apply, shear_gen, shiftBase_gen]
  by_cases ha : a = 1
  · simp [shearSub, ha, show i + k - h = i - h + k by ring]
  · simp [shearSub, ha]

def added (v : Fin 4) (hv : v ≠ 3) (off : ℤ) : MulAut (ShiftGroup A B) :=
  extendAut A B (addZ A B v hv off) (addZ_comm A B v hv off)

def moved (off : ℤ) : MulAut (ShiftGroup A B) :=
  extendAut A B (moveZ A B off) (moveZ_comm A B off)

def sheared (h : ℤ) (hc : ∀ d : ℕ, A d → ∃ d' : ℕ, B d' ∧ (d' : ℤ) = d + h) : MulAut (ShiftGroup A B) :=
  extendAut A B (shear A B h hc) (shear_comm A B h hc)

lemma moved_add (r s : ℤ) : moved A B (r + s) = moved A B r * moved A B s := by
  have hh : moveZ A B (r + s) = moveZ A B r * moveZ A B s := by
    apply baseAut_ext A B
    intro a i
    by_cases ha : a = 3 <;>
      simp [moveZSub, ha, MulAut.mul_apply, add_assoc, add_comm r s]
  apply MulEquiv.ext
  intro g
  exact SemidirectProduct.ext (DFunLike.congr_fun hh g.left) rfl

lemma moved_one_pow (n : ℕ) : moved A B 1 ^ n = moved A B (n : ℤ) := by
  induction n with
  | zero =>
    apply MulEquiv.ext
    intro g
    refine SemidirectProduct.ext ?_ ?_
    · have hh : (1 : MulAut (Base A B)) = moveZ A B 0 := by
        apply baseAut_ext A B
        intro a i
        simp [moveZSub]
      exact DFunLike.congr_fun hh g.left
    · rfl
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, moved_add]

lemma moved_neg (n : ℤ) : (moved A B n)⁻¹ = moved A B (-n) := by
  have hh := moved_add A B n (-n)
  rw [add_neg_cancel] at hh
  have hn := moved_one_pow A B 0
  simp at hn
  rw [← hn] at hh
  exact inv_eq_of_mul_eq_one_right hh.symm

def markD := added A B 2 (by decide) 1
def markS := moved A B 1
def markT := added A B 2 (by decide) 0
def markX := added A B 1 (by decide) 0
def markY := added A B 0 (by decide) 0

lemma shear_equations (n : ℕ)
    (hc : ∀ d : ℕ, A d → B (d + n)) :
    ∃ U : MulAut (ShiftGroup A B),
      U * markD A B = markD A B * U ∧
      U * markS A B = markS A B * U ∧
      U * markT A B = markT A B * U ∧
      U * markX A B =
        markS A B ^ n * markY A B * (markS A B ^ n)⁻¹ * markX A B * U := by
  let hb : ∀ d : ℕ, A d → ∃ d' : ℕ, B d' ∧ (d' : ℤ) = d + (n : ℤ) :=
    fun d hd => ⟨d + n, hc d hd, Nat.cast_add ..⟩
  let u := shear A B n hb
  let d := addZ A B 2 (by decide) 1
  let t := addZ A B 2 (by decide) 0
  let x := addZ A B 1 (by decide) 0
  let y := addZ A B 0 (by decide) 0
  have check (f g : MulAut (Base A B))
      (h : ∀ a i, f (gen A B a i) = g (gen A B a i)) (w : Base A B) : f w = g w :=
    DFunLike.congr_fun (baseAut_ext A B h) w
  refine ⟨sheared A B n hb, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [markD, markS, markT, markX, markY, moved_one_pow, moved_neg]
    apply MulEquiv.ext
    intro g
    refine SemidirectProduct.ext ?_ ?_
  · change (u * d) g.left = (d * u) g.left
    apply check
    intro a i
    fin_cases a <;> simp [u, d, shearSub, addZSub, MulAut.mul_apply]
  · rfl
  · change (u * moveZ A B 1) g.left = (moveZ A B 1 * u) g.left
    apply check
    intro a i
    fin_cases a <;> simp [u, shearSub, moveZSub, MulAut.mul_apply]
  · rfl
  · change (u * t) g.left = (t * u) g.left
    apply check
    intro a i
    fin_cases a <;> simp [u, t, shearSub, addZSub, MulAut.mul_apply]
  · rfl
  · change (u * x) g.left =
      (moveZ A B n * y * moveZ A B (-(n : ℤ)) * x * u) g.left
    apply check
    intro a i
    fin_cases a <;> simp [u, x, y, shearSub, addZSub, moveZSub, MulAut.mul_apply, sub_eq_add_neg, mul_assoc]
  · rfl

end


open OMA.S_mo_126392

def outerProjection (G : Type) [Group G] : MulAut G →* OuterAut G :=
  QuotientGroup.mk' _

def outD (A B : ℕ → Prop) : OuterAut (ShiftGroup A B) :=
  outerProjection _ (markD A B)

def outS (A B : ℕ → Prop) : OuterAut (ShiftGroup A B) :=
  outerProjection _ (markS A B)

def outT (A B : ℕ → Prop) : OuterAut (ShiftGroup A B) :=
  outerProjection _ (markT A B)

def outX (A B : ℕ → Prop) : OuterAut (ShiftGroup A B) :=
  outerProjection _ (markX A B)

def outY (A B : ℕ → Prop) : OuterAut (ShiftGroup A B) :=
  outerProjection _ (markY A B)

lemma out_forward (A B : ℕ → Prop) (n : ℕ) (hc : ∀ d : ℕ, A d → B (d + n)) :
    equation (outD A B) (outS A B) (outT A B) (outX A B) (outY A B) n := by
  obtain ⟨U, hD, hS, hT, hX⟩ := shear_equations A B n hc
  refine ⟨outerProjection _ U, ?_, ?_, ?_, ?_⟩
  · simpa only [outD, map_mul] using congrArg (outerProjection _) hD
  · simpa only [outS, map_mul] using congrArg (outerProjection _) hS
  · simpa only [outT, map_mul] using congrArg (outerProjection _) hT
  · simpa only [outS, outX, outY, map_mul, map_pow, map_inv] using
      congrArg (outerProjection _) hX

end OMA.Mo126392


namespace OMA.Mo126392
open OMA.S_mo_126392

abbrev IndexCode := Fin 4 × ℕ × ℕ
abbrev FinWord := Word (Fin 5)
abbrev RawWord := Word IndexCode
abbrev RelArgs := Fin 4 × (RawWord × RawWord × RawWord) × ℕ × ℕ × ℕ

def decoded (q : IndexCode) : Indexed := (q.1, (q.2.1 : ℤ) - q.2.2)

lemma decoded_surj : Function.Surjective decoded := by
  rintro ⟨a, i⟩
  cases i with
  | ofNat i => exact ⟨(a, i, 0), by simp [decoded]⟩
  | negSucc i => exact ⟨(a, 0, i+1), by simp [decoded, Int.negSucc_eq]⟩

def shiftToken (n : ℕ) : FinWord := powWord [(4, true)] n

def compiledLetter (q : IndexCode) (positive : Bool) : FinWord :=
  shiftToken q.2.1 ++ flipWord (shiftToken q.2.2) ++
    [(q.1.castSucc, positive)] ++ shiftToken q.2.2 ++ flipWord (shiftToken q.2.1)

def compiledWord (w : RawWord) : FinWord := w.flatMap (fun x => compiledLetter x.1 x.2)
def decodedWord (w : RawWord) : FreeGroup Indexed := wordValue (w.map (fun x => (decoded x.1, x.2)))

def bracketWord (u v : FinWord) : FinWord := u ++ v ++ flipWord u ++ flipWord v

lemma word_bracket (u v : FinWord) : wordValue (bracketWord u v) = bracket (wordValue u) (wordValue v) := by
  simp [bracketWord, bracket, word_app, word_flip, mul_assoc]

def fiveGen (a : Indexed) : FreeGroup (Fin 5) :=
  let t := FreeGroup.of (4 : Fin 5)
  t ^ a.2 * FreeGroup.of a.1.castSucc * t ^ (-a.2)

def compileHom : FreeGroup Indexed →* FreeGroup (Fin 5) := FreeGroup.lift fiveGen

lemma compiledLetter_value (q : IndexCode) (s : Bool) :
    wordValue (compiledLetter q s) =
      if s then fiveGen (decoded q) else (fiveGen (decoded q))⁻¹ := by
  have shiftVal (n : ℕ) : wordValue (shiftToken n) = FreeGroup.of (4 : Fin 5) ^ n := by
    rw [shiftToken, word_pow]
    simp [wordValue]
  have h (n m : ℕ) : FreeGroup.of (4 : Fin 5) ^ n * (FreeGroup.of (4 : Fin 5) ^ m)⁻¹ =
      FreeGroup.of (4 : Fin 5) ^ ((n : ℤ) - m) := by
    simp [zpow_sub]
  have hn : -(↑q.2.1 - ↑q.2.2 : ℤ) = ↑q.2.2 - ↑q.2.1 := by omega
  have letter : wordValue ([(q.1.castSucc, s)] : FinWord) =
      if s then FreeGroup.of q.1.castSucc else (FreeGroup.of q.1.castSucc)⁻¹ := by
    cases s <;> simp [wordValue]
  simp only [compiledLetter, word_app, word_flip, shiftVal, letter, fiveGen, decoded, hn, ← h]
  cases s <;> simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true, mul_inv_rev] <;> group

lemma compiledWord_value (w : RawWord) :
    wordValue (compiledWord w) = compileHom (decodedWord w) := by
  induction w with
  | nil => simp [compiledWord, decodedWord, wordValue]
  | cons a w ih =>
    rcases a with ⟨q,s⟩
    change wordValue (compiledLetter q s ++ compiledWord w) =
      compileHom (wordValue ((decoded q, s) :: w.map (fun x => (decoded x.1, x.2))))
    rw [word_app, compiledLetter_value, ih]
    cases s <;> simp [decodedWord, wordValue, compileHom, map_mul, map_inv]

lemma decodedWord_surj : Function.Surjective decodedWord := by
  intro u
  obtain ⟨w, rfl⟩ := word_surj Indexed u
  let code (a : Indexed) := (decoded_surj a).choose
  refine ⟨w.map (fun x => (code x.1, x.2)), ?_⟩
  have he (a : Indexed) : decoded (code a) = a := (decoded_surj a).choose_spec
  simp [decodedWord, List.map_map, Function.comp_def, he]

def emittedRel (q : RelArgs) : FinWord :=
  let ⟨tag, (w, v, z), i, j, d⟩ := q
  bif tag == 0 then powWord (compiledWord w) 3
  else bif tag == 1 then bracketWord (bracketWord (compiledWord w) (compiledWord v)) (compiledWord z)
  else bif tag == 2 then bracketWord (compiledLetter (1, i, j) true) (compiledLetter (2, i+d, j) true)
  else bracketWord (compiledLetter (0, i, j) true) (compiledLetter (2, i+d, j) true)

def relAllowed (A B : ℕ → Prop) (q : RelArgs) : Prop :=
  (q.1 = 2 → A q.2.2.2.2) ∧ (q.1 = 3 → B q.2.2.2.2)

def emitted (A B : ℕ → Prop) (w : FinWord) : Prop :=
  ∃ q : RelArgs, relAllowed A B q ∧ emittedRel q = w

open Primrec in
lemma prim_bracketWord : Primrec₂ bracketWord :=
  Primrec₂.uncurry.mp (prim_append (prim_append (prim_append fst snd) (prim_flip.comp fst))
    (prim_flip.comp snd))

open Primrec in
lemma prim_repeatWord {α : Type} [Primcodable α] :
    Primrec₂ (@powWord α) :=
  nat_iterate snd (const []) (to₂ (prim_append (fst.comp fst) snd))

open Primrec in
lemma prim_compiledLetter : Primrec₂ compiledLetter := by
  apply Primrec₂.uncurry.mp
  have pp : Primrec (fun p : IndexCode × Bool => shiftToken p.1.2.1) :=
    (prim_pow_word ([(4, true)] : FinWord)).comp (fst.comp (snd.comp fst))
  have pm : Primrec (fun p : IndexCode × Bool => shiftToken p.1.2.2) :=
    (prim_pow_word ([(4, true)] : FinWord)).comp (snd.comp (snd.comp fst))
  have mid : Primrec (fun p : IndexCode × Bool => [(p.1.1.castSucc, p.2)]) := list_cons.comp (((dom_finite (Fin.castSucc : Fin 4 → Fin 5)).comp (fst.comp fst)).pair snd)
    (const ([] : FinWord))
  unfold Function.uncurry compiledLetter shiftToken
  exact prim_append (prim_append (prim_append (prim_append pp (prim_flip.comp pm)) mid) pm)
    (prim_flip.comp pp)

open Primrec in
lemma prim_compiledWord : Primrec compiledWord :=
  list_flatMap Primrec.id (to₂ (prim_compiledLetter.comp (fst.comp snd) (snd.comp snd)))

open Primrec in
lemma prim_emittedRel : Primrec emittedRel := by
  have tag : Primrec (fun q : RelArgs => q.1) := fst
  have ws : Primrec (fun q : RelArgs => q.2.1) := fst.comp snd
  have ns : Primrec (fun q : RelArgs => q.2.2) := snd.comp snd
  have w := prim_compiledWord.comp (fst.comp ws)
  have v := prim_compiledWord.comp (fst.comp (snd.comp ws))
  have z := prim_compiledWord.comp (snd.comp (snd.comp ws))
  have i := fst.comp ns
  have j := fst.comp (snd.comp ns)
  have d := snd.comp (snd.comp ns)
  have tok (a : Fin 4) := prim_compiledLetter.comp ((const a).pair (i.pair j)) (const true)
  have tar := prim_compiledLetter.comp ((const 2).pair ((nat_add.comp i d).pair j)) (const true)
  unfold emittedRel
  exact cond (Primrec.beq.comp tag (const 0)) (prim_repeatWord.comp w (const 3))
    (cond (Primrec.beq.comp tag (const 1)) (prim_bracketWord.comp (prim_bracketWord.comp w v) z)
      (cond (Primrec.beq.comp tag (const 2)) (prim_bracketWord.comp (tok 1) tar)
        (prim_bracketWord.comp (tok 0) tar)))

lemma re_guard {α : Type} [Primcodable α] {b : α → Bool} (hb : Primrec b)
    {p : α → Prop} (hp : REPred p) : REPred (fun x => b x = true → p x) := by
  obtain ⟨f, hf, he, _⟩ := re_primitive hp
  refine (re_search (Primrec.or.comp (Primrec.not.comp (hb.comp Primrec.fst)) hf)).of_eq ?_
  intro x
  cases hx : b x
  · simp [hx]
  · simpa [hx] using (he x).symm

lemma re_emitted (A B : ℕ → Prop) (ha : REPred A) (hb : REPred B) : REPred (emitted A B) := by
  have pd : Primrec (fun q : RelArgs => q.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hp : REPred (relAllowed A B) := by
    apply REPred.of_eq
      (re_pair (re_guard (Primrec.beq.comp Primrec.fst (Primrec.const 2)) (re_subst ha pd.to_comp))
        (re_guard (Primrec.beq.comp Primrec.fst (Primrec.const 3)) (re_subst hb pd.to_comp)))
    intro q
    simp only [relAllowed, beq_iff_eq]
  have he : PrimrecPred (fun p : FinWord × RelArgs => emittedRel p.2 = p.1) :=
    Primrec.eq.comp (prim_emittedRel.comp Primrec.snd) Primrec.fst
  have hg : REPred (fun p : FinWord × RelArgs => emittedRel p.2 = p.1) := he.computablePred.to_re
  exact re_exists (re_pair (re_subst hp Primrec.snd.to_comp) hg)

end OMA.Mo126392

namespace OMA.Mo126392
open OMA.S_mo_126392

def finiteRels (A B : ℕ → Prop) : Set (FreeGroup (Fin 5)) :=
  wordValue '' {w | emitted A B w}

lemma int_pair (i : ℤ) : ∃ p q : ℕ, (p : ℤ) - q = i := by
  cases i with
  | ofNat i => exact ⟨i, 0, by simp⟩
  | negSucc i => exact ⟨0, i+1, by simp [Int.negSucc_eq]⟩

lemma finiteRels_eq (A B : ℕ → Prop) : finiteRels A B = compileHom '' baseRels A B := by
  ext u
  constructor
  · rintro ⟨_, ⟨⟨tag, ⟨w,v,z⟩, i,j,d⟩, h, rfl⟩, rfl⟩
    fin_cases tag
    · refine ⟨decodedWord w ^ 3, Or.inl ⟨decodedWord w, rfl⟩, ?_⟩
      simp [emittedRel, word_pow, compiledWord_value]
    · refine ⟨bracket (bracket (decodedWord w) (decodedWord v)) (decodedWord z), ?_, ?_⟩
      · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
      · simp [emittedRel, word_bracket, compiledWord_value, map_bracket]
    · let n : ℤ := (i : ℤ) - j
      refine ⟨bracket (FreeGroup.of (1,n)) (FreeGroup.of (2,n+d)), ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inl ⟨n,d,h.1 rfl,rfl⟩))
      · simp [emittedRel, word_bracket, map_bracket, compileHom, compiledLetter_value, decoded, n]
        congr 3
        omega
    · let n : ℤ := (i : ℤ) - j
      refine ⟨bracket (FreeGroup.of (0,n)) (FreeGroup.of (2,n+d)), ?_, ?_⟩
      · exact Or.inr (Or.inr (Or.inr ⟨n,d,h.2 rfl,rfl⟩))
      · simp [emittedRel, word_bracket, map_bracket, compileHom, compiledLetter_value, decoded, n]
        congr 3
        omega
  · rintro ⟨a, h, rfl⟩
    rcases h with ⟨a,rfl⟩ | ⟨a,b,c,rfl⟩ | ⟨i,d,hd,rfl⟩ | ⟨i,d,hd,rfl⟩
    · obtain ⟨w, rfl⟩ := decodedWord_surj a
      let q : RelArgs := (0, (w,[],[]), 0,0,0)
      refine ⟨emittedRel q, ⟨q, ?_, rfl⟩, ?_⟩
      · simp [relAllowed, q]
      · simp [emittedRel, q, word_pow, compiledWord_value]
    · obtain ⟨w, rfl⟩ := decodedWord_surj a
      obtain ⟨v, rfl⟩ := decodedWord_surj b
      obtain ⟨z, rfl⟩ := decodedWord_surj c
      let q : RelArgs := (1, (w,v,z), 0,0,0)
      refine ⟨emittedRel q, ⟨q, ?_, rfl⟩, ?_⟩
      · simp [relAllowed, q]
      · simp [emittedRel, q, word_bracket, compiledWord_value, map_bracket]
    · obtain ⟨m,n,hi⟩ := int_pair i
      let q : RelArgs := (2, ([],[],[]), m,n,d)
      refine ⟨emittedRel q, ⟨q, ?_, rfl⟩, ?_⟩
      · simp [relAllowed, q, hd]
      · have hk : ((m+d : ℕ) : ℤ) - n = i+d := by omega
        simp [emittedRel, q, word_bracket, map_bracket, compileHom, compiledLetter_value,
          decoded, hi, hk, show (m : ℤ) + (d : ℤ) - n = i + d by omega]
    · obtain ⟨m,n,hi⟩ := int_pair i
      let q : RelArgs := (3, ([],[],[]), m,n,d)
      refine ⟨emittedRel q, ⟨q, ?_, rfl⟩, ?_⟩
      · simp [relAllowed, q, hd]
      · have hk : ((m+d : ℕ) : ℤ) - n = i+d := by omega
        simp [emittedRel, q, word_bracket, map_bracket, compileHom, compiledLetter_value,
          decoded, hi, hk, show (m : ℤ) + (d : ℤ) - n = i + d by omega]

section
variable (A B : ℕ → Prop)
abbrev FinitePres := PresentedGroup (finiteRels A B)

def shiftG : ShiftGroup A B := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

lemma shiftG_zpow (i : ℤ) :
    shiftG A B ^ i = SemidirectProduct.inr (Multiplicative.ofAdd i) := by
  unfold shiftG
  rw [← map_zpow]
  congr 1
  change i • (1 : ℤ) = i
  simp [zsmul_eq_mul]

def finGens : Fin 5 → ShiftGroup A B :=
  Fin.lastCases (shiftG A B) (fun a => SemidirectProduct.inl (gen A B a 0))

@[simp] lemma finGens_shift : finGens A B 4 = shiftG A B := Fin.lastCases_last ..
@[simp] lemma finGens_base (a : Fin 4) :
    finGens A B a.castSucc = SemidirectProduct.inl (gen A B a 0) := Fin.lastCases_castSucc ..

lemma shiftG_conj (a : Fin 4) (i : ℤ) :
    shiftG A B ^ i * SemidirectProduct.inl (gen A B a 0) * shiftG A B ^ (-i) =
      SemidirectProduct.inl (gen A B a i) := by
  rw [shiftG_zpow, shiftG_zpow]
  calc
    _ = SemidirectProduct.inl ((shiftAction A B) (Multiplicative.ofAdd i) (gen A B a 0)) :=
      (SemidirectProduct.inl_aut (φ := shiftAction A B) (Multiplicative.ofAdd i) (gen A B a 0)).symm
    _ = _ := by
      apply congrArg (SemidirectProduct.inl (φ := shiftAction A B))
      change shiftBase A B i (gen A B a 0) = _
      simp

lemma evaluate_fiveGen (a : Fin 4) (i : ℤ) :
    FreeGroup.lift (finGens A B) (fiveGen (a,i)) = SemidirectProduct.inl (gen A B a i) := by
  simp only [fiveGen, map_mul, map_zpow, FreeGroup.lift_apply_of, finGens_shift, finGens_base]
  exact shiftG_conj A B a i

lemma evaluate_compiled :
    (FreeGroup.lift (finGens A B)).comp compileHom =
      SemidirectProduct.inl.comp (PresentedGroup.mk (baseRels A B)) := by
  apply FreeGroup.ext_hom
  rintro ⟨a,i⟩
  simpa only [MonoidHom.comp_apply, compileHom, FreeGroup.lift_apply_of, ← gen_def] using
    evaluate_fiveGen A B a i

def fromPres : FinitePres A B →* ShiftGroup A B := by
  apply PresentedGroup.toGroup (f := finGens A B)
  intro w hw
  rw [finiteRels_eq] at hw
  obtain ⟨a, ha, rfl⟩ := hw
  change ((FreeGroup.lift (finGens A B)).comp compileHom) a = 1
  rw [evaluate_compiled, MonoidHom.comp_apply, PresentedGroup.one_of_mem ha, map_one]

@[simp] lemma fromPres_gen (i : Fin 5) :
    fromPres A B (PresentedGroup.of i) = finGens A B i :=
  PresentedGroup.toGroup.of _

def padBase : Base A B →* FinitePres A B := by
  apply PresentedGroup.toGroup (f := fun a => PresentedGroup.mk (finiteRels A B) (fiveGen a))
  have he : (FreeGroup.lift fun a => PresentedGroup.mk (finiteRels A B) (fiveGen a)) =
      (PresentedGroup.mk (finiteRels A B)).comp compileHom := by
    apply FreeGroup.ext_hom
    intro a
    simp [compileHom]
  intro w hw
  rw [he, MonoidHom.comp_apply]
  apply PresentedGroup.one_of_mem
  rw [finiteRels_eq]
  exact ⟨w, hw, rfl⟩

def presShift : FinitePres A B := PresentedGroup.of (4 : Fin 5)

@[simp] lemma padBase_gen (a : Fin 4) (j : ℤ) :
    padBase A B (gen A B a j) =
      presShift A B ^ j * PresentedGroup.of a.castSucc * presShift A B ^ (-j) := by
  rw [show padBase A B (gen A B a j) = PresentedGroup.mk (finiteRels A B) (fiveGen (a,j))
    from PresentedGroup.toGroup.of _]
  simp [fiveGen, presShift, PresentedGroup.of]

def toPres : ShiftGroup A B →* FinitePres A B :=
  SemidirectProduct.lift (padBase A B) (zpowersHom (FinitePres A B) (presShift A B)) (fun k => by
    apply baseHom_ext A B
    intro a i
    change padBase A B ((shiftBase A B k.toAdd) (gen A B a i)) =
      presShift A B ^ k.toAdd * padBase A B (gen A B a i) * (presShift A B ^ k.toAdd)⁻¹
    simp only [shiftBase_gen, padBase_gen]
    rw [add_comm i, zpow_add, neg_add, add_comm (-k.toAdd), zpow_add, zpow_neg]
    group)

lemma fromPres_padBase (a : Fin 4) (i : ℤ) :
    fromPres A B (padBase A B (gen A B a i)) = SemidirectProduct.inl (gen A B a i) := by
  simp only [padBase_gen, map_mul, map_zpow, presShift, fromPres_gen, finGens_shift, finGens_base]
  have h := (fromPres_gen A B a.castSucc).trans (finGens_base A B a)
  rw [h]
  exact shiftG_conj A B a i

lemma toPres_fromPres : (toPres A B).comp (fromPres A B) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · change toPres A B (fromPres A B (PresentedGroup.of (4 : Fin 5))) = _
    simp [toPres, shiftG, presShift]
  · change toPres A B (fromPres A B (PresentedGroup.of i.castSucc)) = _
    simp [toPres]

lemma fromPres_toPres : (fromPres A B).comp (toPres A B) = MonoidHom.id _ := by
  apply SemidirectProduct.hom_ext
  · apply baseHom_ext A B
    intro a i
    simpa [toPres] using fromPres_padBase A B a i
  · apply MonoidHom.ext
    intro k
    change fromPres A B (toPres A B (SemidirectProduct.inr k)) = SemidirectProduct.inr k
    rw [toPres, SemidirectProduct.lift_inr]
    change fromPres A B (presShift A B ^ k.toAdd) = SemidirectProduct.inr k
    rw [map_zpow, presShift, fromPres_gen, finGens_shift, shiftG_zpow]
    rfl

def finitePresEquiv : FinitePres A B ≃* ShiftGroup A B where
  __ := fromPres A B
  invFun := toPres A B
  left_inv := DFunLike.congr_fun (toPres_fromPres A B)
  right_inv := DFunLike.congr_fun (fromPres_toPres A B)

theorem shift_recursive (ha : REPred A) (hb : REPred B) :
    HasRecursivePresentation (Fin 5) (ShiftGroup A B) :=
  ⟨emitted A B, re_emitted A B ha hb, ⟨finitePresEquiv A B⟩⟩

end
end OMA.Mo126392

namespace OMA.Mo126392
open OMA.S_mo_126392

noncomputable section

section

variable (A B : ℕ → Prop)

abbrev BasisVec := Indexed →₀ ZMod 3

def vecAt (i : Indexed) : BasisVec := Finsupp.single i 1

def toVec : Base A B →* Multiplicative BasisVec :=
  liftBase A B (fun i => Multiplicative.ofAdd (vecAt i))
    (fun x => by
      change Multiplicative.ofAdd (3 • x.toAdd) = Multiplicative.ofAdd 0
      congr 1
      ext i
      change (3 • x.toAdd i : ZMod 3) = 0
      rw [nsmul_eq_mul]
      change (3 : ZMod 3) * _ = 0
      rw [show (3 : ZMod 3) = 0 by decide, zero_mul])
    (fun x y z => bracket_eq_one.mpr (Commute.all _ _))
    (fun _ _ _ => Commute.all _ _)
    (fun _ _ _ => Commute.all _ _)

@[simp] lemma toVec_gen (a : Fin 4) (i : ℤ) :
    (toVec A B (gen A B a i)).toAdd = vecAt (a, i) := by
  simp [toVec]

def linearLift (f : Base A B →* Base A B) : BasisVec →ₗ[ZMod 3] BasisVec :=
  Finsupp.linearCombination (ZMod 3) (fun i => (toVec A B (f (gen A B i.1 i.2))).toAdd)

@[simp] lemma linearLift_vecAt (f : Base A B →* Base A B) (a i) :
    linearLift A B f (vecAt (a, i)) = (toVec A B (f (gen A B a i))).toAdd := by
  simp [linearLift, vecAt]

lemma linearLift_natural (f : Base A B →* Base A B) (x : Base A B) :
    linearLift A B f (toVec A B x).toAdd = (toVec A B (f x)).toAdd := by
  let l := (AddMonoidHom.toMultiplicative (linearLift A B f).toAddMonoidHom).comp (toVec A B)
  have he : l = (toVec A B).comp f := baseHom_ext A B (fun a i => by
    change Multiplicative.ofAdd (linearLift A B f (toVec A B (gen A B a i)).toAdd) = _
    simp)
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he x)

lemma linearLift_ext {f g : BasisVec →ₗ[ZMod 3] BasisVec}
    (h : ∀ a i, f (vecAt (a, i)) = g (vecAt (a, i))) : f = g := by
  apply Finsupp.lhom_ext
  rintro ⟨a,i⟩ b
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (b • ·) (h a i)

lemma linearLift_id :
    linearLift A B (MonoidHom.id _) = LinearMap.id := by
  apply linearLift_ext
  intro a i
  simp

lemma linearLift_comp (f g : Base A B →* Base A B) :
    linearLift A B (f.comp g) = (linearLift A B f).comp (linearLift A B g) := by
  apply linearLift_ext
  intro a i
  simp [linearLift_natural]

def onVec (f : MulAut (Base A B)) : MulAut (Multiplicative BasisVec) :=
  { toFun := fun x => Multiplicative.ofAdd (linearLift A B f.toMonoidHom x.toAdd)
    invFun := fun x => Multiplicative.ofAdd (linearLift A B f.symm.toMonoidHom x.toAdd)
    left_inv := fun x => by
      have hh := linearLift_comp A B f.symm.toMonoidHom f.toMonoidHom
      rw [show f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id _ by ext x; simp,
        linearLift_id] at hh
      exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hh.symm x.toAdd)
    right_inv := fun x => by
      have hh := linearLift_comp A B f.toMonoidHom f.symm.toMonoidHom
      rw [show f.toMonoidHom.comp f.symm.toMonoidHom = MonoidHom.id _ by ext x; simp,
        linearLift_id] at hh
      exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hh.symm x.toAdd)
    map_mul' := fun x y => by
      change Multiplicative.ofAdd (linearLift A B f.toMonoidHom (x.toAdd + y.toAdd)) = _
      rw [map_add]
      rfl }

lemma onVec_mul (f g : MulAut (Base A B)) :
    onVec A B (f * g) = onVec A B f * onVec A B g := by
  apply MulEquiv.ext
  intro x
  exact congrArg Multiplicative.ofAdd
    (DFunLike.congr_fun (linearLift_comp A B f.toMonoidHom g.toMonoidHom) x.toAdd)

lemma onVec_one :
    onVec A B 1 = 1 := by
  apply MulEquiv.ext
  intro x
  change Multiplicative.ofAdd (linearLift A B (MonoidHom.id _) x.toAdd) = x
  rw [linearLift_id]
  rfl

end
lemma cancel_shift_factor {G : Type} [Group G] (s l r u : G) (m : ℤ)
    (h : u * l = s ^ m * r * u) (hs : ∀ j : ℤ, s ^ j = 1 → j = 0)
    (hc : Commute s r) (hl : l ^ 3 = 1) (hr : r ^ 3 = 1) :
    u * l = r * u := by
  have hh : u * l * u⁻¹ = s ^ m * r := by rw [h, mul_assoc (s ^ m * r), mul_inv_cancel, mul_one]
  have hhh : (u * l * u⁻¹) ^ 3 = 1 := by
    calc
      (u * l * u⁻¹) ^ 3 = u * l ^ 3 * u⁻¹ := by simp only [pow_succ, pow_zero]; group
      _ = 1 := by rw [hl, mul_one, mul_inv_cancel]
  rw [hh, (hc.zpow_left m).mul_pow, hr, mul_one, ← zpow_natCast, ← zpow_mul] at hhh
  have hm := hs _ hhh
  have hm' : m = 0 := by omega
  simpa [hm'] using h

section
variable (A B : ℕ → Prop)

lemma inl_cube (n : (Base A B)) : (SemidirectProduct.inl (φ := shiftAction A B) n) ^ 3 = 1 := by
  rw [← map_pow, base_cube, map_one]

lemma cube_right (g : (ShiftGroup A B)) (hg : g ^ 3 = 1) : g.right = 1 := by
  have he := congrArg (SemidirectProduct.rightHom (φ := shiftAction A B)) hg
  rw [map_pow, map_one] at he
  change (g.right ^ 3).toAdd = (1 : Multiplicative ℤ).toAdd at he
  change 3 • g.right.toAdd = 0 at he
  change g.right.toAdd = (0 : ℤ)
  simpa [nsmul_eq_mul] using he

lemma leftAuto_right (u : MulAut (ShiftGroup A B)) (n : (Base A B)) : (u (SemidirectProduct.inl n)).right = 1 :=
  cube_right A B _ (by rw [← map_pow, inl_cube, map_one])

lemma inl_leftAuto (u : MulAut (ShiftGroup A B)) (n : (Base A B)) :
    SemidirectProduct.inl (φ := shiftAction A B) (u (SemidirectProduct.inl n)).left =
      u (SemidirectProduct.inl n) := by
  exact SemidirectProduct.ext rfl (leftAuto_right A B u n).symm

def restrictBase (u : MulAut (ShiftGroup A B)) : MulAut (Base A B) where
  toFun n := (u (SemidirectProduct.inl n)).left
  invFun n := (u.symm (SemidirectProduct.inl n)).left
  left_inv n := by
    dsimp only
    rw [inl_leftAuto, MulEquiv.symm_apply_apply, SemidirectProduct.left_inl]
  right_inv n := by
    dsimp only
    rw [inl_leftAuto, MulEquiv.apply_symm_apply, SemidirectProduct.left_inl]
  map_mul' n m := by
    apply SemidirectProduct.inl_injective (φ := shiftAction A B)
    rw [inl_leftAuto, map_mul, map_mul, map_mul, inl_leftAuto, inl_leftAuto]

@[simp] lemma restrictBase_apply (u : MulAut (ShiftGroup A B)) (n : (Base A B)) :
    restrictBase A B u n = (u (SemidirectProduct.inl n)).left := rfl

def restrictHom : MulAut (ShiftGroup A B) →* MulAut (Base A B) where
  toFun := restrictBase A B
  map_one' := MulEquiv.ext (fun _ => rfl)
  map_mul' u v := by
    apply MulEquiv.ext
    intro x
    simp only [restrictBase_apply, MulAut.mul_apply, inl_leftAuto]

def onVecHom : MulAut (Base A B) →* MulAut (Multiplicative BasisVec) :=
  ⟨⟨onVec A B, onVec_one A B⟩, onVec_mul A B⟩

def actions : MulAut (ShiftGroup A B) →* MulAut (Multiplicative BasisVec) := (onVecHom A B).comp (restrictHom A B)

def uniform : MulAut (Multiplicative BasisVec) := onVec A B (shiftBase A B 1)

lemma restrict_embed (u : MulAut (Base A B)) (h) :
    restrictHom A B (extendAut A B u h) = u := by
  apply MulEquiv.ext
  intro x
  rfl

lemma restrict_conj_inr (i : ℤ) :
    restrictHom A B (MulAut.conj (SemidirectProduct.inr (φ := shiftAction A B)
      (Multiplicative.ofAdd i))) = shiftBase A B i := by
  apply MulEquiv.ext
  intro x
  change ((SemidirectProduct.inr (Multiplicative.ofAdd i)) *
    SemidirectProduct.inl x * (SemidirectProduct.inr (Multiplicative.ofAdd i))⁻¹).left = _
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  rfl

lemma restrict_conj_inl (n : (Base A B)) :
    restrictHom A B (MulAut.conj (SemidirectProduct.inl (φ := shiftAction A B) n)) =
      MulAut.conj n := by
  apply MulEquiv.ext
  intro x
  change ((SemidirectProduct.inl n : (ShiftGroup A B)) * SemidirectProduct.inl x * (SemidirectProduct.inl n : (ShiftGroup A B))⁻¹).left =
    n * x * n⁻¹
  rw [← map_inv, ← map_mul, ← map_mul]
  rfl

lemma vec_inner (n : (Base A B)) : onVecHom A B (MulAut.conj n) = 1 := by
  have he : linearLift A B (MulAut.conj n).toMonoidHom = LinearMap.id := by
    apply linearLift_ext
    intro a i
    simp only [linearLift_vecAt, LinearMap.id_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv]
    rw [mul_comm (toVec A B n), mul_assoc, mul_inv_cancel, mul_one, toVec_gen]
  apply MulEquiv.ext
  intro x
  change Multiplicative.ofAdd (linearLift A B (MulAut.conj n).toMonoidHom x.toAdd) = x
  rw [he]
  rfl

lemma uniform_zpow (i : ℤ) : uniform A B ^ i = onVec A B (shiftBase A B i) := by
  change (onVecHom A B ((shiftAction A B) (Multiplicative.ofAdd 1))) ^ i =
    onVecHom A B ((shiftAction A B) (Multiplicative.ofAdd i))
  rw [← map_zpow, ← map_zpow]
  congr 2
  change i • (1 : ℤ) = i
  simp

lemma actions_inner (g : (ShiftGroup A B)) : actions A B (MulAut.conj g) = uniform A B ^ g.right.toAdd := by
  have h := SemidirectProduct.inl_left_mul_inr_right (φ := shiftAction A B) g
  conv_lhs => rw [← h]
  rw [map_mul, map_mul]
  change ((onVecHom A B) (restrictHom A B (MulAut.conj (SemidirectProduct.inl g.left)))) *
     ((onVecHom A B) (restrictHom A B (MulAut.conj (SemidirectProduct.inr g.right)))) = _
  rw [restrict_conj_inl, vec_inner, one_mul, uniform_zpow]
  rfl

lemma uniform_faithful (k : ℤ) (hk : uniform A B ^ k = 1) : k = 0 := by
  rw [uniform_zpow] at hk
  have h := congrArg (fun u : MulAut (Multiplicative BasisVec) =>
    (u (Multiplicative.ofAdd (vecAt (0,0)))).toAdd (0,k)) hk
  change (linearLift A B (shiftBase A B k).toMonoidHom (vecAt (0,0))) (0,k) =
    vecAt (0,0) (0,k) at h
  have hh : linearLift A B (shiftBase A B k).toMonoidHom (vecAt (0,0)) = vecAt (0,k) := by
    simp
  rw [hh] at h
  by_contra hn
  have hne : ((0 : Fin 4), k) ≠ (0,0) := by simp [hn]
  simp only [vecAt, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h
  exact one_ne_zero h

lemma outer_eq_conj {L R : MulAut (ShiftGroup A B)} (h : outerProjection (ShiftGroup A B) L = outerProjection (ShiftGroup A B) R) :
    ∃ g : (ShiftGroup A B), L = MulAut.conj g * R := by
  let I := (MulAut.conj : (ShiftGroup A B) →* MulAut (ShiftGroup A B)).range
  letI : I.Normal := ⟨fun a ha u => by
    obtain ⟨x, rfl⟩ := ha
    refine ⟨u x, ?_⟩
    apply MulEquiv.ext
    intro b
    change u x * b * (u x)⁻¹ = u (x * u.symm b * x⁻¹)
    simp⟩
  have hclosure : Subgroup.normalClosure (Set.range (MulAut.conj : (ShiftGroup A B) →* MulAut (ShiftGroup A B))) = I :=
    Subgroup.normalClosure_eq_self I
  have hm := QuotientGroup.eq_iff_div_mem.mp h
  rw [hclosure] at hm
  obtain ⟨g, hg⟩ := hm
  refine ⟨g, ?_⟩
  rw [hg, div_eq_mul_inv, mul_assoc, inv_mul_cancel, mul_one]

end
end
end OMA.Mo126392

namespace OMA.Mo126392

noncomputable section

def slide (a : Fin 4) (k : ℤ) (i : ℤ) : Indexed := (a, i + k)

lemma slide_injective (a : Fin 4) (k : ℤ) : Function.Injective (slide a k) :=
  fun i j h => by have := congrArg Prod.snd h; simp [slide] at this; exact this

noncomputable def inc (a : Fin 4) (k : ℤ) : BasisVec →ₗ[ZMod 3] BasisVec :=
  (Finsupp.lmapDomain (ZMod 3) (ZMod 3) (slide a k)).comp
    (Finsupp.lcomapDomain (R := ZMod 3) (M := ZMod 3) (slide 3 0) (slide_injective 3 0))

lemma inc_same (a : Fin 4) (k : ℤ) (w : BasisVec) (j : ℤ) :
    inc a k w (a,j) = w (3,j-k) := by
  have he : (a,j) = slide a k (j-k) := by simp [slide]
  unfold inc
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  conv_lhs => rw [he, Finsupp.mapDomain_apply (slide_injective a k)]
  simp [slide]

lemma inc_other (a b : Fin 4) (h : a ≠ b) (k : ℤ) (w : BasisVec) (j : ℤ) :
    inc a k w (b,j) = 0 := by
  unfold inc
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨i,hi⟩
  exact h (congrArg Prod.fst hi)

lemma inc_vecAt (a b : Fin 4) (k j : ℤ) :
    inc a k (vecAt (b,j)) = if b = 3 then vecAt (a,j+k) else 0 := by
  classical
  ext ⟨c,i⟩
  by_cases hc : a = c
  · subst c
    rw [inc_same]
    by_cases hb : b = 3
    · subst b
      have he : j = i-k ↔ j+k = i := by omega
      simp only [if_pos rfl, vecAt, Finsupp.single_apply, Prod.mk.injEq, true_and, ite_true, he]
    · simp [vecAt, Finsupp.single_apply, hb]
  · rw [inc_other _ _ hc]
    by_cases hb : b = 3 <;> simp [vecAt, Finsupp.single_apply, hb, hc]

section
variable (A B : ℕ → Prop)
abbrev VecAut := MulAut (Multiplicative BasisVec)

def vectorMark (a : Fin 4) (ha : a ≠ 3) (k : ℤ) : VecAut :=
  onVec A B (addZ A B a ha k)

lemma vectorMark_apply (a : Fin 4) (ha : a ≠ 3) (k : ℤ) (w : BasisVec) :
    (vectorMark A B a ha k (Multiplicative.ofAdd w)).toAdd = w + inc a k w := by
  have he : linearLift A B (addZ A B a ha k).toMonoidHom =
      LinearMap.id + inc a k := by
    apply linearLift_ext
    intro b j
    simp only [linearLift_vecAt, MulEquiv.coe_toMonoidHom, addZ_gen, addZSub, LinearMap.add_apply,
      LinearMap.id_apply, inc_vecAt]
    by_cases hb : b = 3 <;> simp [hb, map_mul, toVec_gen]
  change linearLift A B (addZ A B a ha k).toMonoidHom w = _
  rw [he]
  rfl

lemma vectorMark_actions (a : Fin 4) (ha : a ≠ 3) (k : ℤ) :
    actions A B (added A B a ha k) = vectorMark A B a ha k := by
  unfold actions added vectorMark
  rw [MonoidHom.comp_apply, restrict_embed]
  rfl

lemma vectorMark_commutes (a : Fin 4) (ha : a ≠ 3) (k : ℤ) :
    Commute (uniform A B) (vectorMark A B a ha k) :=
  ((addZ_comm A B a ha k 1).map (onVecHom A B)).symm

lemma addZ_triple (a b : Fin 4) (ha : a ≠ 3) (hb : b ≠ 3) (k l : ℤ) :
    (addZ A B a ha k * addZ A B b hb l) ^ 3 = 1 := by
  let f := addZ A B a ha k * addZ A B b hb l
  have action (v : Fin 4) (j : ℤ) :
      f (gen A B v j) = if v = 3 then
        gen A B v j * (gen A B a (j+k) * gen A B b (j+l)) else gen A B v j := by
    by_cases h : v = 3 <;> simp [f, MulAut.mul_apply, addZSub, h, hb, mul_assoc]
  apply baseAut_ext A B
  intro v j
  change (f ^ 3) (gen A B v j) = _
  simp only [show (3 : ℕ) = 2+1 by rfl, pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply]
  by_cases h : v = 3
  · have hfixed : f (gen A B a (j+k) * gen A B b (j+l)) =
        gen A B a (j+k) * gen A B b (j+l) := by simp [action, ha, hb]
    have cube := base_cube A B (gen A B a (j+k) * gen A B b (j+l))
    subst v
    have hc : (gen A B a (j+k) * gen A B b (j+l)) *
        ((gen A B a (j+k) * gen A B b (j+l)) * (gen A B a (j+k) * gen A B b (j+l))) = 1 := by
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using cube
    have hfa : f (gen A B a (j+k)) = gen A B a (j+k) := by simp [action, ha]
    have hfb : f (gen A B b (j+l)) = gen A B b (j+l) := by simp [action, hb]
    simp only [action 3 j, ite_true, map_mul, hfa, hfb, mul_assoc]
    simpa only [mul_assoc, mul_one] using congrArg (gen A B 3 j * ·) hc
  · simp [action, h]

lemma addZ_order (a : Fin 4) (ha : a ≠ 3) (k : ℤ) :
    (addZ A B a ha k) ^ 3 = 1 := by
  apply baseAut_ext A B
  intro v j
  let f := addZ A B a ha k
  change (f ^ 3) (gen A B v j) = _
  have act (b : Fin 4) (i : ℤ) : f (gen A B b i) =
      if b = 3 then gen A B b i * gen A B a (i+k) else gen A B b i := by
    simp [f, addZSub]
  simp only [show (3 : ℕ) = 2+1 by rfl, pow_succ, pow_zero, one_mul, MulAut.mul_apply, MulAut.one_apply]
  by_cases h : v = 3
  · have cube := base_cube A B (gen A B a (j+k))
    simp only [act, ha, h, if_true, if_false, map_mul]
    have hc : gen A B a (j+k) * (gen A B a (j+k) * gen A B a (j+k)) = 1 := by
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using cube
    rw [mul_assoc, mul_assoc, hc, mul_one]
  · simp [act, h]

lemma vectorMark_order (a : Fin 4) (ha : a ≠ 3) (k : ℤ) :
    (vectorMark A B a ha k) ^ 3 = 1 := by
  change (onVecHom A B (addZ A B a ha k)) ^ 3 = _
  rw [← map_pow, addZ_order, map_one]

lemma vectorMark_pair_order (a b : Fin 4) (ha : a ≠ 3) (hb : b ≠ 3) (k l : ℤ) :
    (vectorMark A B a ha k * vectorMark A B b hb l) ^ 3 = 1 := by
  change (onVecHom A B (addZ A B a ha k) * onVecHom A B (addZ A B b hb l)) ^ 3 = _
  rw [← map_mul, ← map_pow, addZ_triple, map_one]

lemma shifted_Y (k : ℕ) :
    markS A B ^ k * markY A B * (markS A B ^ k)⁻¹ = added A B 0 (by decide) (-(k : ℤ)) := by
  rw [markS, moved_one_pow, moved_neg]
  have hb : moveZ A B (k : ℤ) * addZ A B 0 (by decide) 0 * moveZ A B (-(k : ℤ)) =
      addZ A B 0 (by decide) (-(k : ℤ)) := by
    apply baseAut_ext A B
    intro a i
    by_cases ha : a = 3 <;>
      simp [MulAut.mul_apply, moveZSub, addZSub, ha, sub_eq_add_neg]
  apply MulEquiv.ext
  intro g
  exact SemidirectProduct.ext (DFunLike.congr_fun hb g.left) rfl

lemma projected_cancel (U L R : MulAut (ShiftGroup A B)) (hout : outerProjection (ShiftGroup A B) (U*L) = outerProjection (ShiftGroup A B) (R*U))
    (hr : Commute (uniform A B) (actions A B R))
    (hl3 : (actions A B L) ^ 3 = 1) (hr3 : (actions A B R) ^ 3 = 1) :
    actions A B U * actions A B L = actions A B R * actions A B U := by
  obtain ⟨g, hg⟩ := outer_eq_conj A B hout
  have h := congrArg (actions A B) hg
  simp only [map_mul, actions_inner] at h
  exact cancel_shift_factor _ _ _ _ _ h (uniform_faithful A B) hr hl3 hr3

end
end
end OMA.Mo126392

namespace OMA.Mo126392

structure TinyHeis where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3

lemma tiny_ext {a b : TinyHeis} (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

def tinyMul (a b : TinyHeis) : TinyHeis :=
  ⟨a.x+b.x, a.y+b.y, a.z+b.z+a.x*b.y⟩

def tinyOne : TinyHeis := ⟨0,0,0⟩

def tinyInv (a : TinyHeis) : TinyHeis := ⟨-a.x,-a.y,-a.z+a.x*a.y⟩

instance : Group TinyHeis where
  mul := tinyMul
  one := tinyOne
  inv := tinyInv
  mul_assoc a b c := by
    change tinyMul (tinyMul a b) c = tinyMul a (tinyMul b c)
    apply tiny_ext <;> simp [tinyMul] <;> ring
  one_mul a := by
    change tinyMul tinyOne a = a
    apply tiny_ext <;> simp [tinyMul, tinyOne]
  mul_one a := by
    change tinyMul a tinyOne = a
    apply tiny_ext <;> simp [tinyMul, tinyOne]
  inv_mul_cancel a := by
    change tinyMul (tinyInv a) a = tinyOne
    apply tiny_ext <;> simp [tinyMul, tinyOne, tinyInv] <;> ring

@[simp] lemma tiny_mul_x (a b : TinyHeis) : (a*b).x = a.x+b.x := rfl
@[simp] lemma tiny_mul_y (a b : TinyHeis) : (a*b).y = a.y+b.y := rfl
@[simp] lemma tiny_mul_z (a b : TinyHeis) : (a*b).z = a.z+b.z+a.x*b.y := rfl
@[simp] lemma tiny_one_x : (1 : TinyHeis).x = 0 := rfl
@[simp] lemma tiny_one_y : (1 : TinyHeis).y = 0 := rfl
@[simp] lemma tiny_one_z : (1 : TinyHeis).z = 0 := rfl
@[simp] lemma tiny_inv_x (a : TinyHeis) : a⁻¹.x = -a.x := rfl
@[simp] lemma tiny_inv_y (a : TinyHeis) : a⁻¹.y = -a.y := rfl
@[simp] lemma tiny_inv_z (a : TinyHeis) : a⁻¹.z = -a.z+a.x*a.y := rfl

lemma tiny_cube (a : TinyHeis) : a ^ 3 = 1 := by
  have h3 : (3 : ZMod 3) = 0 := by decide
  apply tiny_ext <;> simp only [show (3 : ℕ) = 2+1 by rfl, pow_succ, pow_zero, one_mul,
    tiny_mul_x, tiny_mul_y, tiny_mul_z, tiny_one_x, tiny_one_y, tiny_one_z]
  · linear_combination a.x * h3
  · linear_combination a.y * h3
  · linear_combination (a.z + a.x*a.y) * h3

lemma tiny_bracket (a b : TinyHeis) : bracket a b = ⟨0,0,a.x*b.y-b.x*a.y⟩ := by
  apply tiny_ext <;> simp [bracket] <;> ring

lemma tiny_class (a b c : TinyHeis) : bracket (bracket a b) c = 1 := by
  rw [tiny_bracket (bracket a b) c, tiny_bracket a b]
  apply tiny_ext <;> simp

def tinyA : TinyHeis := ⟨1,0,0⟩
def tinyB : TinyHeis := ⟨0,1,0⟩

def tinyGen (p q : ℤ) (a : Indexed) : TinyHeis :=
  if a = (0,p) then tinyA else if a = (2,q) then tinyB else 1

def detectMap (A B : ℕ → Prop) (p q : ℤ) (miss : ∀ d : ℕ, B d → p+d ≠ q) :
    Base A B →* TinyHeis :=
  liftBase A B (tinyGen p q) tiny_cube tiny_class
    (fun i d _ => by
      have h₁ : ((1 : Fin 4), i) ≠ (0,p) := by simp
      have h₂ : ((1 : Fin 4), i) ≠ (2,q) := by simp
      simp [tinyGen, h₁, h₂])
    (fun i d hd => by
      have h₁ : ((0 : Fin 4), i) ≠ (2,q) := by simp
      have h₂ : ((2 : Fin 4), i+(d:ℤ)) ≠ (0,p) := by simp
      by_cases hi : i=p
      · subst i
        have h₃ : ((2 : Fin 4), p+(d:ℤ)) ≠ (2,q) := by simp [miss d hd]
        simp [tinyGen, h₂, h₃]
      · simp [tinyGen, h₁, hi])

def tinyX : TinyHeis →* Multiplicative (ZMod 3) where
  toFun a := Multiplicative.ofAdd a.x
  map_one' := rfl
  map_mul' _ _ := rfl

def tinyY : TinyHeis →* Multiplicative (ZMod 3) where
  toFun a := Multiplicative.ofAdd a.y
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def vecEval (b : Indexed) : Multiplicative BasisVec →* Multiplicative (ZMod 3) where
  toFun w := Multiplicative.ofAdd (w.toAdd b)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma detect_x (A B : ℕ → Prop) (p q : ℤ) (miss) (n : Base A B) :
    (detectMap A B p q miss n).x = (toVec A B n).toAdd (0,p) := by
  have he : tinyX.comp (detectMap A B p q miss) = (vecEval (0,p)).comp (toVec A B) := by
    apply baseHom_ext A B
    intro a i
    change Multiplicative.ofAdd (detectMap A B p q miss (gen A B a i)).x =
      Multiplicative.ofAdd ((toVec A B (gen A B a i)).toAdd (0,p))
    rw [toVec_gen]
    conv_lhs => rw [detectMap, liftBase_gen]
    by_cases h : (a,i)=(0,p)
    · simp [tinyGen, h, tinyA, vecAt]
    · by_cases h' : (a,i)=(2,q) <;> simp [tinyGen, h, h', tinyB, vecAt, Finsupp.single_eq_of_ne' h]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he n)

lemma detect_y (A B : ℕ → Prop) (p q : ℤ) (miss) (n : Base A B) :
    (detectMap A B p q miss n).y = (toVec A B n).toAdd (2,q) := by
  have he : tinyY.comp (detectMap A B p q miss) = (vecEval (2,q)).comp (toVec A B) := by
    apply baseHom_ext A B
    intro a i
    change Multiplicative.ofAdd (detectMap A B p q miss (gen A B a i)).y =
      Multiplicative.ofAdd ((toVec A B (gen A B a i)).toAdd (2,q))
    rw [toVec_gen]
    conv_lhs => rw [detectMap, liftBase_gen]
    by_cases h : (a,i)=(2,q)
    · simp [tinyGen, h, tinyB, vecAt]
    · by_cases h' : (a,i)=(0,p) <;> simp [tinyGen, h, h', tinyA, vecAt, Finsupp.single_eq_of_ne' h]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun he n)

lemma detect_product (A B : ℕ → Prop) (p q : ℤ)
    (miss : ∀ d : ℕ, B d → p+d ≠ q) (b c : Base A B)
    (hbc : Commute b c) (hc : (toVec A B c).toAdd (0,p) = 0) :
    (toVec A B b).toAdd (0,p) * (toVec A B c).toAdd (2,q) = 0 := by
  let f := detectMap A B p q miss
  have h := bracket_eq_one.mpr (hbc.map f)
  rw [tiny_bracket] at h
  have hz := congrArg TinyHeis.z h
  simpa only [detect_x, detect_y, tiny_one_z, hc, zero_mul, sub_zero, f] using hz

end OMA.Mo126392

namespace OMA.Mo126392
open OMA.S_mo_126392

lemma vec_toAdd (v : BasisVec) : (Multiplicative.ofAdd v).toAdd = v := rfl

lemma vectorMark_plain (A B : ℕ → Prop) (a : Fin 4) (ha : a ≠ 3) (k : ℤ)
    (w : BasisVec) :
    vectorMark A B a ha k (Multiplicative.ofAdd w) = Multiplicative.ofAdd (w + inc a k w) :=
  vectorMark_apply A B a ha k w

lemma commute_image (A B : ℕ → Prop) (a : Fin 4) (ha : a ≠ 3) (k i : ℤ)
    {V : VecAut} {F : BasisVec →ₗ[ZMod 3] BasisVec}
    (act : ∀ v, V (Multiplicative.ofAdd v) = Multiplicative.ofAdd (F v))
    (h : V * vectorMark A B a ha k = vectorMark A B a ha k * V) :
    F (vecAt (a,i+k)) = inc a k (F (vecAt (3,i))) := by
  have he := congrArg (fun u : VecAut => (u (Multiplicative.ofAdd (vecAt (3,i)))).toAdd) h
  simpa only [MulAut.mul_apply, vectorMark_plain, act, inc_vecAt, ite_true,
    vec_toAdd, map_add, add_right_inj] using he

lemma multiply_image_coeff (A B : ℕ → Prop) (k i j : ℤ)
    {V : VecAut} {F : BasisVec →ₗ[ZMod 3] BasisVec}
    (act : ∀ v, V (Multiplicative.ofAdd v) = Multiplicative.ofAdd (F v))
    (h : V * vectorMark A B 1 (by decide) 0 =
      (vectorMark A B 0 (by decide) (-k) * vectorMark A B 1 (by decide) 0) * V) :
    F (vecAt (1,i)) (0,j-k) = F (vecAt (3,i)) (3,j) := by
  have he := congrArg (fun u : VecAut => (u (Multiplicative.ofAdd (vecAt (3,i)))).toAdd (0,j-k)) h
  simpa only [MulAut.mul_apply, vectorMark_plain, act, inc_vecAt, ite_true,
    vec_toAdd, map_add, add_zero, Finsupp.add_apply,
    inc_other 1 0 (by decide), inc_same, sub_neg_eq_add, sub_add_cancel,
    inc_other 1 3 (by decide), add_right_inj] using he

set_option maxHeartbeats 750000 in
lemma out_backward (A B : ℕ → Prop) (k : ℕ) :
    equation (outD A B) (outS A B) (outT A B) (outX A B) (outY A B) k →
      ∀ d : ℕ, A d → B (d+k) := by
  rintro ⟨u, hD, _, hT, hX⟩ d hd
  let G := ShiftGroup A B
  obtain ⟨U, rfl⟩ : ∃ U : MulAut G, outerProjection G U = u :=
    QuotientGroup.mk'_surjective _ u
  let t := vectorMark A B 2 (by decide) 0
  let s := vectorMark A B 2 (by decide) 1
  let x := vectorMark A B 1 (by decide) 0
  let y := vectorMark A B 0 (by decide) (-(k : ℤ))
  let V := actions A B U
  have pD : V * s = s * V := by
    have hh : outerProjection G (U * markD A B) = outerProjection G (markD A B * U) := by
      simpa only [map_mul, outD] using hD
    have hs : actions A B (markD A B) = s := vectorMark_actions A B 2 (by decide) 1
    have hs3 : (actions A B (markD A B)) ^ 3 = 1 := by rw [hs]; exact vectorMark_order A B 2 _ 1
    have hc : Commute (uniform A B) (actions A B (markD A B)) := by
      rw [hs]
      exact vectorMark_commutes A B 2 _ 1
    simpa only [hs] using projected_cancel A B U _ _ hh hc hs3 hs3
  have pT : V * t = t * V := by
    have hh : outerProjection G (U * markT A B) = outerProjection G (markT A B * U) := by
      simpa only [map_mul, outT] using hT
    have hs : actions A B (markT A B) = t := vectorMark_actions A B 2 (by decide) 0
    have hs3 : (actions A B (markT A B)) ^ 3 = 1 := by rw [hs]; exact vectorMark_order A B 2 _ 0
    have hc : Commute (uniform A B) (actions A B (markT A B)) := by
      rw [hs]
      exact vectorMark_commutes A B 2 _ 0
    simpa only [hs] using projected_cancel A B U _ _ hh hc hs3 hs3
  have pX : V * x = (y * x) * V := by
    have hh : outerProjection G (U * markX A B) = outerProjection G
        ((markS A B ^ k * markY A B * (markS A B ^ k)⁻¹ * markX A B) * U) := by
      simpa only [map_mul, map_inv, map_pow, outS, outX, outY] using hX
    rw [shifted_Y] at hh
    have hx : actions A B (markX A B) = x := vectorMark_actions A B 1 (by decide) 0
    have hy : actions A B (added A B 0 (by decide) (-(k : ℤ))) = y :=
      vectorMark_actions A B 0 (by decide) _
    have hl3 : (actions A B (markX A B)) ^ 3 = 1 := by rw [hx]; exact vectorMark_order A B 1 _ 0
    have hr3 : (actions A B (added A B 0 (by decide) (-(k : ℤ)) * markX A B)) ^ 3 = 1 := by
      rw [map_mul, hx, hy]
      exact vectorMark_pair_order A B 0 1 _ _ _ _
    have hc : Commute (uniform A B)
        (actions A B (added A B 0 (by decide) (-(k : ℤ)) * markX A B)) := by
      rw [map_mul, hx, hy]
      exact (vectorMark_commutes A B 0 _ _).mul_right (vectorMark_commutes A B 1 _ _)
    simpa only [map_mul, hx, hy] using projected_cancel A B U _ _ hh hc hl3 hr3
  let W := restrictBase A B U
  let F := linearLift A B W.toMonoidHom
  have action (v : BasisVec) : V (Multiplicative.ofAdd v) = Multiplicative.ofAdd (F v) := rfl
  have t_image (i : ℤ) : F (vecAt (2,i)) = inc 2 0 (F (vecAt (3,i))) := by
    simpa only [add_zero] using commute_image A B 2 (by decide) 0 i action pT
  have s_image (i : ℤ) : F (vecAt (2,i+1)) = inc 2 1 (F (vecAt (3,i))) :=
    commute_image A B 2 (by decide) 1 i action pD
  have x_coeff (i j : ℤ) : F (vecAt (1,i)) (0,j-(k : ℤ)) = F (vecAt (3,i)) (3,j) :=
    multiply_image_coeff A B (k : ℤ) i j action pX
  have diag (i j : ℤ) : F (vecAt (2,i+1)) (2,j+1) = F (vecAt (2,i)) (2,j) := by
    rw [s_image, t_image, inc_same, inc_same, add_sub_cancel_right, sub_zero]
  have F_injective : Function.Injective F := by
    intro a b hab
    have he := (action a).trans ((congrArg Multiplicative.ofAdd hab).trans (action b).symm)
    exact congrArg Multiplicative.toAdd (V.injective he)
  have F_nonzero : F (vecAt (2,0)) ≠ 0 := by
    intro hz
    have he := F_injective (hz.trans F.map_zero.symm)
    have h := congrArg (fun v : BasisVec => v (2,0)) he
    simpa [vecAt] using h
  obtain ⟨j, hj⟩ : ∃ j : ℤ, F (vecAt (3,0)) (3,j) ≠ 0 := by
    by_contra! h
    apply F_nonzero
    rw [t_image]
    ext ⟨a,j⟩
    by_cases ha : a = 2
    · subst a
      rw [inc_same, sub_zero, Finsupp.zero_apply]
      exact h j
    · rw [inc_other _ _ (Ne.symm ha), Finsupp.zero_apply]
  have hdg (d : ℕ) : F (vecAt (2,(d : ℤ))) (2,j+d) = F (vecAt (3,0)) (3,j) := by
    induction d with
    | zero => simp [t_image, inc_same]
    | succ d ih =>
      rw [Nat.cast_succ, ← add_assoc, diag, ih]
  by_contra miss
  let p := j-(k : ℤ)
  let q := j+(d : ℤ)
  have miss' : ∀ e : ℕ, B e → p+e ≠ q := by
    intro e he h
    have eq : e = d+k := by dsimp [p,q] at h; omega
    exact miss (eq ▸ he)
  have hab : Commute (W (gen A B 1 0)) (W (gen A B 2 (0+d))) :=
    (base_comm_a A B 0 d hd).map W
  rw [zero_add] at hab
  have hc : F (vecAt (2,(d : ℤ))) (0,p) = 0 := by
    rw [t_image, inc_other 2 0 (by decide)]
  have coord (a : Fin 4) (i : ℤ) : F (vecAt (a,i)) = (toVec A B (W (gen A B a i))).toAdd :=
    linearLift_vecAt A B W.toMonoidHom a i
  rw [coord] at hc
  have h := detect_product A B p q miss' _ _ hab hc
  rw [← coord 1 0, ← coord 2 (d : ℤ)] at h
  rw [show p = j-(k : ℤ) from rfl, x_coeff 0 j, show q = j+(d : ℤ) from rfl, hdg] at h
  exact hj ((mul_eq_zero.mp h).elim id id)

end OMA.Mo126392

open OMA.S_mo_126392 OMA.Mo126392

theorem OMA.solution : type_of% @OMA.S_mo_126392.main := by
  let A := requiredDist
  let B := allowedDist
  refine ⟨ShiftGroup A B, inferInstance, ⟨5, shift_recursive A B re_requiredDist re_allowedDist⟩, ?_⟩
  apply obstruction (outD A B) (outS A B) (outT A B) (outX A B) (outY A B)
  apply sample_obstruction
  intro k
  exact ⟨out_backward A B k, out_forward A B k⟩
