/-
Copyright (c) 2026 Tomás Correia.
Released under Apache 2.0 license.
Formalized with AI assistance (OpenAI Codex, GPT-6).
-/
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.ExistsUnique

namespace BinaryUpcycle

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Pattern (n : ℕ) := Fin n → Option Bool

/-- A position in a partial word either is a wildcard or agrees with the bit. -/
def Covers {n : ℕ} (p : Pattern n) (w : Word n) : Prop :=
  ∀ i, p i = none ∨ p i = some (w i)

/-- The window starting at the given cyclic position. -/
def window {n L : ℕ} (u : Fin L → Option Bool) (s : Fin L) : Pattern n :=
  fun i => u ⟨(s.val + i.val) % L, Nat.mod_lt _ (Nat.zero_lt_of_lt s.isLt)⟩

/-- Fillmore et al., §2, for alphabet size two and diamondicity one. -/
def IsUpcycle {L : ℕ} (n : ℕ) (u : Fin L → Option Bool) : Prop :=
  (∀ s, ∃! i : Fin n, window u s i = none) ∧
  (∀ w : Word n, ∃! s : Fin L, Covers (window u s) w)

/-- The positive-length circular witness asserted at a given order. -/
def ExistsUpcycle (n : ℕ) : Prop :=
  ∃ (L : ℕ) (_ : 0 < L) (u : Fin L → Option Bool), IsUpcycle n u

section Register

variable {α : Type*} (flip : α → α) {m : ℕ} (hm : 0 < m)

/-- Extend a word to the right, applying the involution after every block. -/
def read (w : Fin m → α) (i : ℕ) : α :=
  let a := w ⟨i % m, Nat.mod_lt _ hm⟩
  if (i / m) % 2 = 0 then a else flip a

theorem read_small (w : Fin m → α) {i : ℕ} (hi : i < m) :
    read flip hm w i = w ⟨i, hi⟩ := by
  simp [read, Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]

theorem read_add_order (hf : Function.Involutive flip) (w : Fin m → α) (i : ℕ) :
    read flip hm w (i + m) = flip (read flip hm w i) := by
  simp only [read, Nat.add_mod_right, Nat.add_div_right _ hm]
  split <;> split <;> first | omega | rfl | rw [hf]

theorem read_add_period (hf : Function.Involutive flip) (w : Fin m → α) (i : ℕ) :
    read flip hm w (i + (m + m)) = read flip hm w i := by
  rw [← Nat.add_assoc, read_add_order flip hm hf, read_add_order flip hm hf, hf]

/-- A right-antiperiodic extension is determined by its first block. -/
theorem eq_read (f : ℕ → α) (w : Fin m → α)
    (hsmall : ∀ i : Fin m, f i = w i)
    (hanti : ∀ i, f (i + m) = flip (f i)) (hf : Function.Involutive flip) (i : ℕ) :
    f i = read flip hm w i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < m
    · rw [read_small flip hm w hi]
      exact hsmall ⟨i, hi⟩
    · have he : i - m + m = i := by omega
      calc
        f i = f (i - m + m) := congrArg f he.symm
        _ = flip (f (i - m)) := hanti _
        _ = flip (read flip hm w (i - m)) := congrArg flip (ih (i - m) (by omega))
        _ = read flip hm w i := by rw [← read_add_order flip hm hf, he]

/-- The r-step complemented cycling register. -/
def rotate (w : Fin m → α) (r : ℕ) : Fin m → α :=
  fun i => read flip hm w (i.val + r)

theorem read_rotate (hf : Function.Involutive flip) (w : Fin m → α) (r i : ℕ) :
    read flip hm (rotate flip hm w r) i = read flip hm w (i + r) := by
  symm
  refine eq_read flip hm (fun j => read flip hm w (j + r)) (rotate flip hm w r)
    (fun _ => rfl) ?_ hf i
  intro j
  rw [show j + m + r = j + r + m by omega, read_add_order flip hm hf]

theorem rotate_zero (w : Fin m → α) : rotate flip hm w 0 = w := by
  funext i
  exact read_small flip hm w i.isLt

theorem rotate_add (hf : Function.Involutive flip) (w : Fin m → α) (r s : ℕ) :
    rotate flip hm (rotate flip hm w r) s = rotate flip hm w (r + s) := by
  funext i
  simp only [rotate, read_rotate flip hm hf]
  rw [show i.val + s + r = i.val + (r + s) by omega]

theorem rotate_period (hf : Function.Involutive flip) (w : Fin m → α) :
    rotate flip hm w (m + m) = w := by
  funext i
  rw [rotate, read_add_period flip hm hf, read_small flip hm w i.isLt]

theorem rotate_add_period (hf : Function.Involutive flip) (w : Fin m → α) (r : ℕ) :
    rotate flip hm w (r + (m + m)) = rotate flip hm w r := by
  funext i
  rw [rotate, rotate, ← Nat.add_assoc, read_add_period flip hm hf]

end Register

def flipSymbol : Option Bool → Option Bool := Option.map (! ·)

theorem flipSymbol_involutive : Function.Involutive flipSymbol := by
  intro a
  cases a with
  | none => rfl
  | some a => cases a <;> rfl

theorem not_involutive : Function.Involutive (fun b : Bool => !b) := by
  intro b
  cases b <;> rfl

def complement {n : ℕ} (b : Word n) : Word n := fun i => !b i

@[simp] theorem complement_complement {n : ℕ} (b : Word n) :
    complement (complement b) = b := by
  funext i
  exact not_involutive (b i)

/-- The prefix before the final coordinate. -/
def initial {α : Type*} {n : ℕ} (w : Fin (n + 1) → α) : Fin n → α :=
  fun i => w i.castSucc

def xorWord {n : ℕ} (a b : Word n) : Word n := fun i => a i ^^ b i

/-- Coordinates paired by XOR in the doubling step. -/
def doubleIndex {m : ℕ} (i : Fin m) (second : Bool) : Fin (m + m) :=
  ⟨i.val + if second then m else 0, by
    have hi := i.isLt
    cases second with
    | false => simp; omega
    | true => exact Nat.add_lt_add_right hi m⟩

def fold {m : ℕ} (w : Word (m + m)) : Word m :=
  fun i => w (doubleIndex i false) ^^ w (doubleIndex i true)

theorem read_fold {m : ℕ} (hm : 0 < m) (w : Word (m + m)) (j : ℕ) :
    read (! ·) hm (fold w) j =
      (read (! ·) (show 0 < m + m by omega) w j ^^
        read (! ·) (show 0 < m + m by omega) w (j + m)) := by
  symm
  refine eq_read (! ·) hm (fun i => read (! ·) _ w i ^^ read (! ·) _ w (i + m))
    (fold w) ?_ ?_ not_involutive j
  · intro i
    rw [read_small _ _ _ (show i.val < m + m by omega),
      read_small _ _ _ (show i.val + m < m + m by omega)]
    rfl
  · intro i
    rw [Nat.add_assoc, read_add_order _ _ not_involutive]
    cases read (! ·) (show 0 < m + m by omega) w i <;>
      cases read (! ·) (show 0 < m + m by omega) w (i + m) <;> rfl

theorem fold_rotate {m : ℕ} (hm : 0 < m) (w : Word (m + m)) (r : ℕ) :
    fold (rotate (! ·) (show 0 < m + m by omega) w r) = rotate (! ·) hm (fold w) r := by
  funext i
  change (read (! ·) _ w (i.val + r) ^^ read (! ·) _ w (i.val + m + r)) =
    read (! ·) hm (fold w) (i.val + r)
  rw [read_fold hm w, show i.val + m + r = i.val + r + m by omega]

end BinaryUpcycle
