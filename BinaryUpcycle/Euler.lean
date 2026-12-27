module

public import BinaryUpcycle.Connected
public import BinaryUpcycle.OverlapTour

/-
Copyright (c) 2026 Tomás Correia.
Released under MIT license (adapted from Apache 2.0 original).
Formalized with AI assistance (OpenAI Codex, GPT-6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace BinaryUpcycle

open Relation (ReflTransGen)

abbrev Period (n : ℕ) := (n + 1) + (n + 1)

def stamp {n : ℕ} (b : Word n) : Pattern (n + 1) :=
  Fin.lastCases none (fun i => some (b i))

theorem stamp_none {n : ℕ} (b : Word n) (i : Fin (n + 1)) :
    stamp b i = none ↔ i = Fin.last n := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [stamp]
  · simp [stamp, Fin.castSucc_ne_last]

theorem stamp_covers {n : ℕ} (b : Word n) (w : Word (n + 1)) :
    Covers (stamp b) w ↔ initial w = b := by
  constructor
  · intro h
    funext j
    have hh := h j.castSucc
    simpa [stamp, initial, eq_comm] using hh
  · intro h i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [stamp]
    · have hh := congrFun h j
      simp [stamp, initial] at hh ⊢
      exact hh.symm

theorem read_none {m : ℕ} (hm : 0 < m) (p : Pattern m) (t : ℕ) :
    read flipSymbol hm p t = none ↔ p ⟨t % m, Nat.mod_lt _ hm⟩ = none := by
  unfold read
  dsimp only
  split
  · rfl
  · cases p ⟨t % m, Nat.mod_lt _ hm⟩ <;> simp [flipSymbol]

theorem rotate_stamp_one {n : ℕ} (b : Word n) (t : ℕ) :
    ∃! i : Fin (n + 1), rotate flipSymbol (Nat.succ_pos n) (stamp b) t i = none := by
  let m := n + 1
  let shift : Equiv.Perm (Fin m) := finCycle ⟨t % m, Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hs (i : Fin m) : (shift i).val = (i.val + t) % m := by
    change (i.val + t % m) % m = _
    exact Nat.add_mod_mod _ _ _
  have h (i : Fin m) : rotate flipSymbol (Nat.succ_pos n) (stamp b) t i = none ↔
      shift i = Fin.last n := by
    rw [rotate, read_none, stamp_none]
    exact Iff.of_eq (congrArg (fun z => z = Fin.last n) (Fin.ext (hs i).symm))
  refine ⟨shift.symm (Fin.last n), (h _).mpr (shift.apply_symm_apply _), ?_⟩
  intro i hi
  exact shift.injective ((h i).mp hi |>.trans (shift.apply_symm_apply _).symm)

theorem covers_rotate {m : ℕ} (hm : 0 < m) {p : Pattern m} {w : Word m}
    (h : Covers p w) (t : ℕ) :
    Covers (rotate flipSymbol hm p t) (rotate (! ·) hm w t) := by
  intro i
  let j : Fin m := ⟨(i.val + t) % m, Nat.mod_lt _ hm⟩
  have hj := h j
  change p ⟨(i.val + t) % m, _⟩ = none ∨ p ⟨(i.val + t) % m, _⟩ =
    some (w ⟨(i.val + t) % m, _⟩) at hj
  rcases hj with hj | hj
  · left
    simpa only [rotate, read_none] using hj
  · right
    simp only [rotate, read, hj]
    split <;> rfl

/-- Reverse a phase modulo the full register period. -/
def reversePhase {n : ℕ} (s : Fin (Period n)) : Fin (Period n) :=
  if h : s.val = 0 then s else ⟨Period n - s.val, by have := s.isLt; omega⟩

theorem reverse_rotate {α : Type*} (flip : α → α) (hf : Function.Involutive flip)
    {n : ℕ} (w : Fin (n + 1) → α) (s : Fin (Period n)) :
    rotate flip (Nat.succ_pos n) (rotate flip (Nat.succ_pos n) w s.val)
      (reversePhase s).val = w := by
  by_cases hs : s.val = 0
  · simp [reversePhase, hs, rotate_zero]
  · have hh : s.val + (Period n - s.val) = Period n := by have := s.isLt; omega
    rw [rotate_add flip _ hf, reversePhase, dite_eq_right hs]
    change rotate flip (Nat.succ_pos n) w (s.val + (Period n - s.val)) = w
    rw [hh, rotate_period flip _ hf]

theorem reversePhase_twice {n : ℕ} (s : Fin (Period n)) : reversePhase (reversePhase s) = s := by
  by_cases h : s.val = 0
  · simp [reversePhase, h]
  · have hp : (reversePhase s).val = Period n - s.val := by simp [reversePhase, h]
    have hn : (reversePhase s).val ≠ 0 := by rw [hp]; have := s.isLt; omega
    apply Fin.ext
    rw [reversePhase, dite_eq_right hn]
    change Period n - (reversePhase s).val = s.val
    rw [hp]
    have := s.isLt
    omega

theorem finNext_val {L : ℕ} (i : Fin L) :
    (finRotate L i).val = (i.val + 1) % L := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add]
  change (i.val + 1 % L) % L = _
  exact Nat.add_mod_mod _ _ _

namespace Seed

variable {n : ℕ} {ι : Type*} (S : Seed n ι)

abbrev Edge (n : ℕ) (ι : Type*) := ι × Fin (Period n)

def edgeWord (e : Edge n ι) : Pattern (n + 1) :=
  rotate flipSymbol (Nat.succ_pos n) (stamp (S.label e.1)) e.2.val

def source (e : Edge n ι) : Pattern n := initial (S.edgeWord e)

def target (e : Edge n ι) : Pattern n := fun i => S.edgeWord e i.succ

def nextEdge : Equiv.Perm (Edge n ι) := Equiv.prodCongr (Equiv.refl _) (finRotate _)

theorem register_overlap (e : Edge n ι) : S.target e = S.source (nextEdge e) := by
  funext i
  change read flipSymbol (Nat.succ_pos n) (stamp (S.label e.1)) (i.val + 1 + e.2.val) =
    read flipSymbol (Nat.succ_pos n) (stamp (S.label e.1)) (i.val + (finRotate _ e.2).val)
  rw [finNext_val]
  have hlt : e.2.val < Period n := e.2.isLt
  by_cases h : e.2.val + 1 < Period n
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + e.2.val = i.val + (e.2.val + 1) by omega]
  · have hh : e.2.val + 1 = Period n := by omega
    rw [show i.val + 1 + e.2.val = i.val + (e.2.val + 1) by omega, hh,
      Nat.mod_self, Nat.add_zero, read_add_period _ _ flipSymbol_involutive]

theorem hamming_overlap {j : Fin n} {a b : ι} (h : S.edge j a b) :
    S.target (a, ⟨j.val, by have := j.isLt; simp only [Period]; omega⟩) =
      S.target (b, ⟨j.val, by have := j.isLt; simp only [Period]; omega⟩) := by
  funext i
  have hm := Nat.succ_pos n
  let t := i.val + 1 + j.val
  let k : Fin (n + 1) := ⟨t % (n + 1), Nat.mod_lt _ hm⟩
  have hk : k.val ≠ j.val := by
    intro he
    have hj : j.val % (n + 1) = j.val := Nat.mod_eq_of_lt (by have := j.isLt; omega)
    have hmod : i.val + 1 + j.val ≡ 0 + j.val [MOD n + 1] := by
      change k.val = (0 + j.val) % (n + 1)
      rw [Nat.zero_add, hj, he]
    have hi := Nat.ModEq.add_right_cancel' j.val hmod
    change (i.val + 1) % (n + 1) = 0 % (n + 1) at hi
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega), Nat.zero_mod] at hi
    omega
  have hstamp : stamp (S.label a) k = stamp (S.label b) k := by
    have ht (l : Fin (n + 1)) (hl : l.val ≠ j.val) :
        stamp (S.label a) l = stamp (S.label b) l := by
      refine Fin.lastCases ?_ (fun d hd => ?_) l hl
      · intro _
        simp [stamp]
      · have hdj : d ≠ j := by intro he; subst d; exact hd rfl
        simp [stamp, S.edge_flip h, toggle, hdj]
    exact ht k hk
  change read flipSymbol hm (stamp (S.label a)) t =
    read flipSymbol hm (stamp (S.label b)) t
  change (if (t / (n + 1)) % 2 = 0 then stamp (S.label a) k
      else flipSymbol (stamp (S.label a) k)) =
    (if (t / (n + 1)) % 2 = 0 then stamp (S.label b) k
      else flipSymbol (stamp (S.label b) k))
  rw [hstamp]

def TourStep (e f : Edge n ι) : Prop :=
  f = nextEdge e ∨ S.target e = S.target f

theorem phases_connected (b : ι) (s t : Fin (Period n)) :
    ReflTransGen S.TourStep (b, s) (b, t) := by
  have : NeZero (Period n) := ⟨by simp [Period]⟩
  have walk (k : ℕ) : ReflTransGen S.TourStep (b, s) (b, (finRotate _)^[k] s) := by
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.tail (Or.inl rfl)
  let d := t - s
  have he : (finRotate (Period n))^[d.val] s = t := by
    rw [← finCycle_eq_finRotate_iterate, finCycle_apply]
    exact add_sub_cancel s t
  rw [← he]
  exact walk d.val

theorem edges_connected (e f : Edge n ι) : ReflTransGen S.TourStep e f := by
  obtain ⟨a, s⟩ := e
  obtain ⟨b, t⟩ := f
  have h : ReflTransGen S.TourStep (a, 0) (b, 0) := (S.connected a b).lift'
    (fun c => (c, 0)) (fun c d ⟨j, hj⟩ => by
      let r : Fin (Period n) := ⟨j.val, by have := j.isLt; simp only [Period]; omega⟩
      exact (((S.phases_connected c 0 r).tail (Or.inr (S.hamming_overlap hj))).trans
        (S.phases_connected d r 0)))
  exact ((S.phases_connected a s 0).trans h).trans (S.phases_connected b 0 t)

theorem edge_covers (e : Edge n ι) (w : Word (n + 1)) :
    Covers (S.edgeWord e) w ↔
      initial (rotate (! ·) (Nat.succ_pos n) w (reversePhase e.2).val) = S.label e.1 := by
  rw [← stamp_covers]
  constructor
  · intro h
    have hh := covers_rotate (Nat.succ_pos n) h (reversePhase e.2).val
    rwa [edgeWord, reverse_rotate _ flipSymbol_involutive] at hh
  · intro h
    have hh := covers_rotate (Nat.succ_pos n) h e.2.val
    have he := reverse_rotate (! ·) not_involutive w (reversePhase e.2)
    rw [reversePhase_twice] at he
    rwa [he] at hh

theorem matching_coverage (w : Word (n + 1)) : ∃! e, Covers (S.edgeWord e) w := by
  obtain ⟨r, ⟨b, hb⟩, hr⟩ := S.matching w
  have h : initial (rotate (! ·) (Nat.succ_pos n) w
      (reversePhase (reversePhase r)).val) = S.label b := by
    rwa [reversePhase_twice]
  refine ⟨(b, reversePhase r), (S.edge_covers _ _).mpr h, ?_⟩
  intro e he
  have hh := (S.edge_covers e w).mp he
  have eq := hr (reversePhase e.2) ⟨e.1, hh⟩
  have he₂ : e.2 = reversePhase r := by rw [← eq, reversePhase_twice]
  refine Prod.ext (S.inj ?_) he₂
  rw [← hb, ← hh, eq]

include S in
/-- An admissible context family gives a circular word by a single overlap tour. -/
theorem seed_upcycle [Fintype ι] : ExistsUpcycle (n + 1) := by
  obtain ⟨p, hp, hall⟩ := overlap_tour S.source S.target nextEdge (S.leaf, 0)
    S.register_overlap S.edges_connected
  obtain ⟨L, hL, enum, henum⟩ := cyclic_enumeration p (S.leaf, 0) hall
  let u : Fin L → Option Bool := fun s => S.edgeWord (enum s) 0
  have overlap (s : Fin L) (i : Fin n) :
      S.edgeWord (enum s) i.succ = S.edgeWord (enum (finRotate L s)) i.castSucc := by
    rw [henum]
    exact congrFun (hp (enum s)) i
  have recon (i : ℕ) (hi : i < n + 1) (s : Fin L) :
      S.edgeWord (enum s) ⟨i, hi⟩ = window u s ⟨i, hi⟩ := by
    induction i generalizing s with
    | zero =>
      have he : ⟨0, hi⟩ = (0 : Fin (n + 1)) := rfl
      have hs : (⟨(s.val + 0) % L, Nat.mod_lt _ hL⟩ : Fin L) = s :=
        Fin.ext (by change (s.val + 0) % L = s.val; rw [Nat.add_zero, Nat.mod_eq_of_lt s.isLt])
      exact (congrArg (S.edgeWord (enum s)) he).trans (congrArg u hs.symm)
    | succ j ih =>
      let k : Fin n := ⟨j, by omega⟩
      have hk : k.succ = (⟨j + 1, hi⟩ : Fin (n + 1)) := rfl
      rw [← hk, overlap]
      have he := ih (by omega) (finRotate L s)
      refine he.trans ?_
      apply congrArg u
      apply Fin.ext
      change ((finRotate L s).val + j) % L = (s.val + (j + 1)) % L
      rw [finNext_val, Nat.mod_add_mod, show s.val + 1 + j = s.val + (j + 1) by omega]
  have hwindow (s : Fin L) : window u s = S.edgeWord (enum s) :=
    funext (fun i => (recon i.val i.isLt s).symm)
  refine ⟨L, hL, u, fun s => ?_, fun w => ?_⟩
  · rw [hwindow]
    exact rotate_stamp_one _ _
  · obtain ⟨e, he, hu⟩ := S.matching_coverage w
    refine ⟨enum.symm e, ?_, ?_⟩
    · change Covers (window u (enum.symm e)) w
      rwa [hwindow, enum.apply_symm_apply]
    · intro s hs
      change Covers (window u s) w at hs
      rw [hwindow] at hs
      exact enum.injective ((hu _ hs).trans (enum.apply_symm_apply _).symm)

end Seed
end BinaryUpcycle
