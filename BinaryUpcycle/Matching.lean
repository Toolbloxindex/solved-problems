module

public import BinaryUpcycle.Basic
import Mathlib.Tactic.Tauto

/-
Copyright (c) 2026 Tomás Correia.
Released under MIT license (adapted from Apache 2.0 original).
Formalized with AI assistance (OpenAI Codex, GPT-6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace BinaryUpcycle

/-- A word hits a context when a register rotation has that context as its prefix.
A unique hit in a register period says that the rotated wildcard edges match
each binary word exactly once. -/
def Hit {n : ℕ} {ι : Type*} (label : ι → Word n)
    (w : Word (n + 1)) (r : Fin ((n + 1) + (n + 1))) : Prop :=
  ∃ b, initial (rotate (! ·) (Nat.succ_pos n) w r.val) = label b

def Matching {n : ℕ} {ι : Type*} (label : ι → Word n) : Prop :=
  ∀ w, ∃! r, Hit label w r

abbrev LiftDim (n : ℕ) := (n + 1) + n

def leftIndex {n : ℕ} (i : Fin n) : Fin (LiftDim n) :=
  Fin.castAdd n i.castSucc

def middleIndex (n : ℕ) : Fin (LiftDim n) :=
  Fin.castAdd n (Fin.last n)

def rightIndex {n : ℕ} (i : Fin n) : Fin (LiftDim n) :=
  Fin.natAdd (n + 1) i

def pack {n : ℕ} (p : Word n) (t : Bool) (q : Word n) : Word (LiftDim n) :=
  Fin.addCases (Fin.lastCases t p) q

@[simp] theorem pack_left {n : ℕ} (p q : Word n) (t : Bool) (i : Fin n) :
    pack p t q (leftIndex i) = p i := by simp [pack, leftIndex]

@[simp] theorem pack_middle {n : ℕ} (p q : Word n) (t : Bool) :
    pack p t q (middleIndex n) = t := by simp [pack, middleIndex]

@[simp] theorem pack_right {n : ℕ} (p q : Word n) (t : Bool) (i : Fin n) :
    pack p t q (rightIndex i) = q i := by simp [pack, rightIndex, Fin.addCases_right]

theorem context_ext {n : ℕ} {x y : Word (LiftDim n)}
    (hl : ∀ i, x (leftIndex i) = y (leftIndex i))
    (hm : x (middleIndex n) = y (middleIndex n))
    (hr : ∀ i, x (rightIndex i) = y (rightIndex i)) : x = y := by
  funext i
  exact Fin.addCases (Fin.lastCases hm hl) hr i

theorem complement_pack {n : ℕ} (p q : Word n) (t : Bool) :
    complement (pack p t q) = pack (complement p) (!t) (complement q) := by
  apply context_ext
  · intro i
    simp [complement]
  · simp [complement]
  · intro i
    simp [complement]

def foldContext {n : ℕ} (x : Word (LiftDim n)) : Word n :=
  fun i => x (leftIndex i) ^^ x (rightIndex i)

theorem foldContext_complement {n : ℕ} (x : Word (LiftDim n)) :
    foldContext (complement x) = foldContext x := by
  funext i
  simp only [foldContext, complement]
  cases x (leftIndex i) <;> cases x (rightIndex i) <;> rfl

theorem foldContext_initial {n : ℕ} (w : Word (LiftDim n + 1)) :
    foldContext (initial w) = initial (fold (m := n + 1) w) := by
  funext i
  simp only [foldContext, initial, fold]
  congr 2
  apply Fin.ext
  simp [rightIndex, doubleIndex]

theorem pack_foldContext {n : ℕ} (x : Word (LiftDim n)) :
    pack (fun i => x (leftIndex i)) (x (middleIndex n))
      (xorWord (fun i => x (leftIndex i)) (foldContext x)) = x := by
  apply context_ext
  · intro i
    simp
  · simp
  · intro i
    simp only [pack_right, xorWord, foldContext]
    cases x (leftIndex i) <;> cases x (rightIndex i) <;> rfl

def zeroWord (n : ℕ) : Word n := fun _ => false

/-- Use the middle-zero representative except at one designated context. -/
noncomputable def liftLabel {n : ℕ} {ι : Type*} (label : ι → Word n) (leaf : ι)
    (e : ι × Word n) : Word (LiftDim n) := by
  classical
  exact let v := pack e.2 false (xorWord e.2 (label e.1))
    if e = (leaf, zeroWord n) then complement v else v

theorem foldContext_liftLabel {n : ℕ} {ι : Type*}
    (label : ι → Word n) (leaf : ι) (e : ι × Word n) :
    foldContext (liftLabel label leaf e) = label e.1 := by
  simp only [liftLabel]
  split
  all_goals
    try rw [foldContext_complement]
    funext i
    simp only [foldContext, pack_left, pack_right, xorWord]
    cases e.2 i <;> cases label e.1 i <;> rfl

theorem liftLabel_injective {n : ℕ} {ι : Type*}
    {label : ι → Word n} (hinj : Function.Injective label) (leaf : ι) :
    Function.Injective (liftLabel label leaf) := by
  intro e f h
  have hb : e.1 = f.1 := hinj (by
    rw [← foldContext_liftLabel label leaf e, ← foldContext_liftLabel label leaf f, h])
  have ht := congrFun h (middleIndex n)
  by_cases he : e = (leaf, zeroWord n) <;> by_cases hf : f = (leaf, zeroWord n)
  · exact he.trans hf.symm
  · simp [liftLabel, he, hf, complement] at ht
  · simp [liftLabel, he, hf, complement] at ht
  · refine Prod.ext hb ?_
    funext i
    simpa [liftLabel, he, hf] using congrFun h (leftIndex i)

/-- A complement pair has exactly one selected member when its fold is a lower context. -/
theorem lift_pair {n : ℕ} {ι : Type*}
    (label : ι → Word n) (leaf : ι) (x : Word (LiftDim n))
    (hinj : Function.Injective label) (b : ι) (hb : foldContext x = label b) :
    (∃ e, x = liftLabel label leaf e) ↔ ¬ (∃ e, complement x = liftLabel label leaf e) := by
  let y := if x (middleIndex n) then complement x else x
  have hmid : y (middleIndex n) = false := by
    unfold y
    cases h : x (middleIndex n) <;> simp [h, complement]
  have hfold : foldContext y = label b := by
    unfold y
    split
    · rwa [foldContext_complement]
    · exact hb
  let p : Word n := fun i => y (leftIndex i)
  have hy : pack p false (xorWord p (label b)) = y := by
    rw [← hfold, ← hmid]
    exact pack_foldContext y
  have hchoose : liftLabel label leaf (b, p) = y ∨
      liftLabel label leaf (b, p) = complement y := by
    by_cases h : (b, p) = (leaf, zeroWord n)
    · right
      simp only [liftLabel, ite_eq_left h, hy]
    · left
      simp [liftLabel, h, hy]
  have hex : (∃ e, y = liftLabel label leaf e) ∨ (∃ e, complement y = liftLabel label leaf e) :=
    hchoose.elim (fun h => Or.inl ⟨_, h.symm⟩) (fun h => Or.inr ⟨_, h.symm⟩)
  have hdis : ¬ ((∃ e, y = liftLabel label leaf e) ∧
      (∃ e, complement y = liftLabel label leaf e)) := by
    rintro ⟨⟨e, he⟩, ⟨f, hf⟩⟩
    have hes : e.1 = b := hinj (by rw [← foldContext_liftLabel label leaf e, ← he, hfold])
    have hfs : f.1 = b := hinj (by
      rw [← foldContext_liftLabel label leaf f, ← hf, foldContext_complement, hfold])
    have hem := congrFun he (middleIndex n)
    have hfm := congrFun hf (middleIndex n)
    have hn : e ≠ (leaf, zeroWord n) := by
      intro h
      simp [h, hmid, liftLabel, complement] at hem
    have hz : f = (leaf, zeroWord n) := by
      by_contra h
      simp [h, hmid, liftLabel, complement] at hfm
    have hep : e.2 = p := by
      funext i
      simpa [p, liftLabel, hn] using (congrFun he (leftIndex i)).symm
    have hfp : f.2 = p := by
      funext i
      have hh := congrFun hf (leftIndex i)
      simp only [liftLabel, ite_eq_left hz, complement, pack_left] at hh
      exact not_involutive.injective hh.symm
    exact hn ((Prod.ext (hes.trans hfs.symm) (hep.trans hfp.symm)).trans hz)
  have h₁ : (∃ e, y = liftLabel label leaf e) ↔ ¬ (∃ e, complement y = liftLabel label leaf e) := by
    tauto
  have h₂ : (∃ e, complement y = liftLabel label leaf e) ↔ ¬ (∃ e, y = liftLabel label leaf e) := by
    tauto
  cases h : x (middleIndex n)
  · simpa [y, h] using h₁
  · simpa [y, h] using h₂

theorem rotate_add_order_bool {m : ℕ} (hm : 0 < m) (w : Word m) (r : ℕ) :
    rotate (! ·) hm w (r + m) = complement (rotate (! ·) hm w r) := by
  funext i
  simp only [rotate, complement, ← Nat.add_assoc, read_add_order _ hm not_involutive]

theorem initial_complement {n : ℕ} (w : Word (n + 1)) :
    initial (complement w) = complement (initial w) := rfl

theorem foldContext_rotate {n : ℕ} (w : Word (LiftDim n + 1)) (r : ℕ) :
    foldContext (initial (rotate (! ·) (Nat.succ_pos _) w r)) =
      initial (rotate (! ·) (Nat.succ_pos n) (fold (m := n + 1) w) r) := by
  rw [foldContext_initial, fold_rotate (Nat.succ_pos n)]

/-- The selected upper contexts retain unique matching hits. -/
theorem matching_lift {n : ℕ} {ι : Type*} {label : ι → Word n}
    (hinj : Function.Injective label) (hmatch : Matching label) (leaf : ι) :
    Matching (liftLabel label leaf) := by
  intro w
  let P := (n + 1) + (n + 1)
  obtain ⟨r, ⟨b, hb⟩, hunique⟩ := hmatch (fold (m := n + 1) w)
  let r₀ : Fin (P + P) := ⟨r.val, by have := r.isLt; omega⟩
  let r₁ : Fin (P + P) := ⟨r.val + P, by have := r.isLt; omega⟩
  have hb' : foldContext (initial (rotate (! ·) (Nat.succ_pos _) w r.val)) = label b := by
    rwa [foldContext_rotate]
  have hpair : Hit (liftLabel label leaf) w r₀ ↔ ¬ Hit (liftLabel label leaf) w r₁ := by
    change (∃ e, _ = liftLabel label leaf e) ↔ ¬ (∃ e, _ = liftLabel label leaf e)
    simp only [r₀, r₁]
    rw [@rotate_add_order_bool P (Nat.succ_pos _) w, initial_complement]
    exact lift_pair label leaf _ hinj b hb'
  have hcand (s : Fin (P + P)) (hs : Hit (liftLabel label leaf) w s) :
      s = r₀ ∨ s = r₁ := by
    obtain ⟨e, he⟩ := hs
    have hfold := congrArg foldContext he
    rw [foldContext_rotate, foldContext_liftLabel] at hfold
    by_cases h : s.val < P
    · have eq := hunique (⟨s.val, h⟩ : Fin P) ⟨e.1, hfold⟩
      exact Or.inl (Fin.ext (congrArg (fun z : Fin P => z.val) eq))
    · have hs' : s.val - P < P := by have := s.isLt; omega
      have hsplit : s.val - P + P = s.val := by omega
      rw [← hsplit, rotate_add_period (! ·) (Nat.succ_pos n) not_involutive] at hfold
      have eq := hunique (⟨s.val - P, hs'⟩ : Fin P) ⟨e.1, hfold⟩
      right
      apply Fin.ext
      have heq : s.val - P = r.val := congrArg Fin.val eq
      change s.val = r.val + P
      omega
  by_cases h : Hit (liftLabel label leaf) w r₀
  · exact ⟨r₀, h, fun s hs => (hcand s hs).resolve_right (fun e => hpair.mp h (e ▸ hs))⟩
  · have hh : Hit (liftLabel label leaf) w r₁ := by
      by_contra hn
      exact h (hpair.mpr hn)
    exact ⟨r₁, hh, fun s hs => (hcand s hs).resolve_left (fun e => h (e ▸ hs))⟩

end BinaryUpcycle
