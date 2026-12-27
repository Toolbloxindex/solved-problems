module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Data.Finset.Max

/-
Copyright (c) 2026 Tomás Correia.
Released under MIT license (adapted from Apache 2.0 original).
Formalized with AI assistance (OpenAI Codex, GPT-6).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace BinaryUpcycle

open Equiv Equiv.Perm
open Relation (ReflTransGen)

section CycleJoining

variable {E : Type*} [Fintype E] {V : Type*}

/-- Swapping successors in different cycles puts the two entire old cycles
in one new cycle. -/
theorem join_cycles [DecidableEq E] (p : Equiv.Perm E) (a b : E)
    (hab : ¬ p.SameCycle a b) :
    let q := p * Equiv.swap a b
    ∀ x, p.SameCycle a x ∨ p.SameCycle b x → q.SameCycle a x := by
  dsimp only
  intro x hx
  let q := p * Equiv.swap a b
  change q.SameCycle a x
  have hva : a ≠ b := fun he => hab (he.sameCycle p)
  have hqa : q a = p b := by simp [q, mul_apply]
  have hqb : q b = p a := by simp [q, mul_apply]
  have hother (y : E) (hy₁ : y ≠ a) (hy₂ : y ≠ b) : q y = p y := by
    simp [q, mul_apply, Equiv.swap_apply_of_ne_of_ne hy₁ hy₂]
  have hpb : q.SameCycle a (p b) := by
    rw [← hqa]
    exact sameCycle_apply_right.mpr (SameCycle.refl q a)
  have hbq : q.SameCycle a b := by
    by_contra hn
    obtain ⟨k, hk⟩ := (sameCycle_apply_left.mpr (SameCycle.refl p b)).exists_nat_pow_eq
    have walk (j : ℕ) : q.SameCycle a ((p ^ j) (p b)) := by
      induction j with
      | zero => simpa using hpb
      | succ j ih =>
        let y := (p ^ j) (p b)
        have hby : p.SameCycle b y :=
          sameCycle_pow_right.mpr (sameCycle_apply_right.mpr (SameCycle.refl p b))
        have hya : y ≠ a := fun e => hab ((e ▸ hby).symm)
        have hyb : y ≠ b := fun e => hn (e ▸ ih)
        rw [pow_succ', mul_apply]
        change q.SameCycle a (p y)
        rw [← hother y hya hyb]
        exact sameCycle_apply_right.mpr ih
    exact hn (hk ▸ walk k)
  have closed (y : E) (hy : q.SameCycle a y) : q.SameCycle a (p y) := by
    by_cases h₁ : y = a
    · rw [h₁, ← hqb]
      exact sameCycle_apply_right.mpr hbq
    · by_cases h₂ : y = b
      · rwa [h₂]
      · rw [← hother y h₁ h₂]
        exact sameCycle_apply_right.mpr hy
  have along (y : E) (hy : q.SameCycle a y) (k : ℕ) :
      q.SameCycle a ((p ^ k) y) := by
    induction k with
    | zero => simpa using hy
    | succ k ih => rw [pow_succ', mul_apply]; exact closed _ ih
  rcases hx with hx | hx <;> obtain ⟨k, rfl⟩ := hx.exists_nat_pow_eq
  · exact along a (SameCycle.refl q a) k
  · exact along b hbq k

/-- A finite collection of overlapping edges that starts with a compatible
cycle cover admits a single compatible tour if the cover cycles are linked
by shared terminal vertices. -/
theorem overlap_tour (head tail : E → V) (p₀ : Equiv.Perm E) (root : E)
    (h₀ : ∀ x, tail x = head (p₀ x))
    (hconn : ∀ x y, ReflTransGen (fun a b => b = p₀ a ∨ tail a = tail b) x y) :
    ∃ p : Equiv.Perm E, (∀ x, tail x = head (p x)) ∧ ∀ x, p.SameCycle root x := by
  classical
  let C (p : Equiv.Perm E) := Finset.univ.filter (p.SameCycle root)
  let feasible := Finset.univ.filter (fun p : Equiv.Perm E => ∀ x, tail x = head (p x))
  have p₀_mem : p₀ ∈ feasible := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image feasible (fun q => (C q).card) ⟨p₀, p₀_mem⟩
  have hcompat := (Finset.mem_filter.mp hp).2
  have share (a b : E) (ha : p.SameCycle root a) (hab : tail a = tail b) :
      p.SameCycle root b := by
    by_contra hb
    have hsep : ¬ p.SameCycle a b := fun h => hb (ha.trans h)
    let q := p * Equiv.swap a b
    have hqa : q a = p b := by simp [q, mul_apply]
    have hqb : q b = p a := by simp [q, mul_apply]
    have hq : q ∈ feasible := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      intro y
      by_cases hya : y = a
      · rw [hya, hqa, hab, hcompat]
      · by_cases hyb : y = b
        · rw [hyb, hqb, ← hab, hcompat]
        · simpa [q, mul_apply, Equiv.swap_apply_of_ne_of_ne hya hyb] using hcompat y⟩
    have join := join_cycles p a b hsep
    have hqr : q.SameCycle a root := join root (Or.inl ha.symm)
    have hsub : C p ⊆ C q := by
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hqr.symm.trans (join y (Or.inl (ha.symm.trans hy')))⟩
    have hqb' : b ∈ C q := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hqr.symm.trans (join b (Or.inr (SameCycle.refl p b)))⟩
    have hpb : b ∉ C p := fun h => hb (Finset.mem_filter.mp h).2
    exact (not_lt_of_ge (hmax q hq)) (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun e => hpb (e ▸ hqb')⟩))
  refine ⟨p, hcompat, ?_⟩
  intro y
  have path := hconn root y
  induction path with
  | refl => exact SameCycle.refl p root
  | @tail a b _ step ih =>
    rcases step with rfl | hs
    · let c := p.symm (p₀ a)
      have hc : p c = p₀ a := p.apply_symm_apply _
      have hshare : tail a = tail c := by rw [h₀ a, hcompat c, hc]
      have h := sameCycle_apply_right.mpr (share a c ih hshare)
      rwa [hc] at h
    · exact share a b ih hs

/-- Enumerate every element of a transitive permutation once, in cyclic order. -/
theorem cyclic_enumeration (p : Equiv.Perm E) (root : E)
    (h : ∀ x, p.SameCycle root x) :
    ∃ (L : ℕ) (_ : 0 < L) (enum : Fin L ≃ E), ∀ s,
      enum (finRotate L s) = p (enum s) := by
  classical
  let U : Finset E := Finset.univ
  have hroot : root ∈ U := Finset.mem_univ _
  have cycle : p.IsCycleOn (↑U : Set E) := by
    simp only [U, Finset.coe_univ, IsCycleOn]
    exact ⟨Set.bijOn_univ.mpr p.bijective, fun x _ y _ => (h x).symm.trans (h y)⟩
  let L := U.card
  have hL : 0 < L := Finset.card_pos.mpr ⟨root, hroot⟩
  let f : Fin L → E := fun i => (p ^ i.val) root
  have inj : Function.Injective f := by
    intro i j hij
    have eq := (cycle.pow_apply_eq_pow_apply hroot).mp hij
    change i.val % L = j.val % L at eq
    exact Fin.ext (by simpa only [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using eq)
  have sur : Function.Surjective f := by
    intro x
    obtain ⟨k, hk, he⟩ := cycle.exists_pow_eq hroot (show x ∈ U from Finset.mem_univ _)
    exact ⟨⟨k, hk⟩, he⟩
  let enum := Equiv.ofBijective f ⟨inj, sur⟩
  refine ⟨L, hL, enum, fun s => ?_⟩
  have : NeZero L := ⟨hL.ne'⟩
  change (p ^ (finRotate L s).val) root = p ((p ^ s.val) root)
  have hs : (finRotate L s).val = (s.val + 1) % L := by
    rw [finRotate_apply, Fin.val_add]
    change (s.val + 1 % L) % L = _
    exact Nat.add_mod_mod _ _ _
  rw [hs, ← mul_apply, ← pow_succ']
  exact (cycle.pow_apply_eq_pow_apply hroot).mpr (Nat.mod_mod _ _)

end CycleJoining
end BinaryUpcycle
