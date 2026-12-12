module

public import Bunkbed54v.Darts

@[expose] public section

/-! A face has a constant label. Away from its representative a natural
number decreases on every application of the face permutation. -/
namespace Bunkbed.Planar
open Equiv.Perm
local instance : BEq Vertex := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq Vertex where
  rfl := by intro a; exact decide_eq_true rfl
  eq_of_beq := by intro a b h; exact of_decide_eq_true h


def checkArc (d : Arc) : Bool :=
  let e := nextArc d
  decide (faceID e = faceID d) &&
    (decide (d = root (faceID d)) || decide (distance e < distance d))

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem checked : darts.all checkArc = true := by decide +kernel

theorem roots_valid (i : Face) :
    G.Adj (root i).1 (root i).2 ∧ faceID (root i) = i := by
  have check : (List.ofFn (fun j : Face => j)).all (fun j =>
      decide ((root j).2 ∈ rotation (root j).1 ∧ faceID (root j) = j)) = true := by
    decide +kernel
  have hi := of_decide_eq_true (List.all_eq_true.mp check i (List.mem_ofFn.mpr ⟨i,rfl⟩))
  exact ⟨(rotation_exact _ _).mp hi.1, hi.2⟩

def rep (i : Face) : G.Dart := ⟨root i, (roots_valid i).1⟩
def label (d : G.Dart) := faceID d.toProd
def dist (d : G.Dart) := distance d.toProd

theorem face_step (d : G.Dart) : label (faceMap d) = label d ∧
    (d = rep (label d) ∨ dist (faceMap d) < dist d) := by
  have h := List.all_eq_true.mp checked d.toProd ((mem_darts _ _).mpr d.adj)
  simp only [checkArc,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  unfold label dist
  rw [faceMap_spec]
  exact ⟨h.1,h.2.imp_left (fun e => SimpleGraph.Dart.ext _ _ e)⟩

theorem reaches_rep (d : G.Dart) : faceMap.SameCycle d (rep (label d)) := by
  suffices ∀ k : ℕ, ∀ e : G.Dart, dist e < k → faceMap.SameCycle e (rep (label e)) from
    this (dist d + 1) d (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro e h; omega
  | succ k ih =>
    intro e h
    obtain ⟨le, he|he⟩ := face_step e
    · exact he.sameCycle faceMap
    · have hp := ih (faceMap e) (by omega)
      rw [le, sameCycle_apply_left] at hp
      exact hp

theorem same_face (d e : G.Dart) : faceMap.SameCycle d e ↔ label d = label e := by
  constructor
  · intro h
    let : Finite G.Dart := Finite.of_injective _ SimpleGraph.Dart.toProd_injective
    obtain ⟨i,rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', mul_apply, (face_step _).1]
      exact ih
  · intro h
    have q := reaches_rep d
    rw [h] at q
    exact q.trans (reaches_rep e).symm

abbrev Faces := Quotient (SameCycle.setoid faceMap)

def faceEquiv : Faces ≃ Face where
  toFun := Quotient.lift label (fun d e h => (same_face d e).mp h)
  invFun i := Quotient.mk _ (rep i)
  left_inv := by
    intro q
    induction q using Quotient.inductionOn with
    | _ d => exact Quotient.sound (reaches_rep d).symm
  right_inv i := (roots_valid i).2

theorem face_count : Nat.card Faces = 76 := by
  rw [Nat.card_congr faceEquiv, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem euler : (Fintype.card Vertex : ℤ) - Nat.card G.edgeSet + Nat.card Faces = 2 := by
  rw [pSize.1,pSize.2.1,face_count]
  decide

theorem planar_certificate :
    G.Connected ∧ Nat.card G.Dart = 262 ∧
    (∀ x, (rotation x).Nodup ∧ ∀ y, y ∈ rotation x ↔ G.Adj x y) ∧
    Nat.card Faces = 76 ∧ (Fintype.card Vertex : ℤ) - Nat.card G.edgeSet + Nat.card Faces = 2 :=
  ⟨connected,dart_count,fun x => ⟨rotation_nodup x,rotation_exact x⟩,face_count,euler⟩

end Bunkbed.Planar
