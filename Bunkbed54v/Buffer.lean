module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Bunkbed54v.Machine

@[expose] public section

/-! Continuation counts are stored in a natural number with 528 bits per
state. Each field contains two counts, with the upper one scaled by 2^264.
The bounds below rule out carries between fields. -/
namespace Bunkbed.Buffer
open Table Slot
set_option exponentiation.threshold 600
set_option Elab.async false

def pack (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => (pack f k <<< 528) + f (202-k)

def entry (w : ℕ) (i : State) := (w >>> (528*i.val)) % (2^528)
def mk (f : Values) := pack (fun i => f (Fin.ofNat 203 i)) 203

theorem pack_get (f : ℕ → ℕ) (hf : ∀ i, f i < 2^528)
    (k i : ℕ) (hk : k ≤ 203) (hi : i < k) :
    (pack f k >>> (528*i)) % (2^528) = f (203-k+i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pack,Nat.shiftLeft_eq,Nat.add_comm]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf _)]
      congr 1
      omega
    | succ i =>
      rw [show 528 * (i+1) = 528 + 528*i by omega, Nat.shiftRight_add,
          Nat.shiftRight_eq_div_pow _ 528, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2) : 0 < 2^528),
          Nat.div_eq_of_lt (hf _), Nat.zero_add, ih _ (by omega) (by omega)]
      congr 1
      omega

theorem read_mk (f : Values) (hf : ∀ i, f i < 2^528) : entry (mk f) = f := by
  funext i
  unfold mk entry
  rw [pack_get _ (fun j => hf (Fin.ofNat 203 j)) 203 i.val le_rfl i.isLt, Nat.sub_self, Nat.zero_add]
  exact congrArg f (Fin.ext (Nat.mod_eq_of_lt i.isLt))

def tick (b : Bool) (v : ℕ) (o : Op) := mk (step machine b o (entry v))
def scan (b : Bool) (t : Code) (v : ℕ) := t.foldl (tick b) v

theorem scan_append (b : Bool) (x y : Code) (v : ℕ) :
    scan b (x ++ y) v = scan b y (scan b x v) := List.foldl_append

theorem scan_sound (b : Bool) (t : Code) (v a : ℕ)
    (hv : ∀ i, entry v i < 2^a) (ht : a + t.length ≤ 528) :
    entry (scan b t v) = transfer machine b t (entry v) ∧
    ∀ i, entry (scan b t v) i < 2^(a+t.length) := by
  induction t generalizing v a with
  | nil => exact ⟨rfl,hv⟩
  | cons o t ih =>
    rw [List.length_cons] at ht
    have hh (i : State) : step machine b o (entry v) i < 2^(a+1) := by
      rw [pow_succ, Nat.mul_two]
      exact Nat.add_lt_add (hv _) (hv _)
    have h : entry (tick b v o) = step machine b o (entry v) :=
      read_mk _ (fun i => (hh i).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have h' := ih (tick b v o) (a+1) (by rw [h]; exact hh) (by omega)
    rw [h, show a+1+t.length = a+(t.length+1) by omega] at h'
    exact h'

def pair (x y : ℕ) := x + 2^264 * y

def startVec := mk fun i =>
  pair (if label i src = label i (tip true) then 1 else 0)
    (if label i src = label i (tip false) then 1 else 0)

theorem start_spec : entry startVec = (fun i =>
    pair (terminal machine true i) (terminal machine false i)) ∧
    ∀ i, entry startVec i < 2^265 := by
  have sm (i : State) : pair (if label i src = label i (tip true) then 1 else 0)
      (if label i src = label i (tip false) then 1 else 0) < 2^265 := by
    split <;> split <;> decide +kernel
  rw [startVec, read_mk _ (fun i => (sm i).trans (by decide +kernel : 2^265 < 2^528))]
  refine ⟨?_,sm⟩
  funext i
  by_cases e : label i src = label i (tip true) <;>
    by_cases h : label i src = label i (tip false) <;>
    simp [terminal,hit,machine,same,e,h]

theorem transfer_pair (b : Bool) (t : Code) (v w : Values) :
    transfer machine b t (fun i => pair (v i) (w i)) =
    fun i => pair (transfer machine b t v i) (transfer machine b t w i) := by
  induction t generalizing v w with
  | nil => rfl
  | cons o t ih =>
    have h : step machine b o (fun i => pair (v i) (w i)) =
        fun i => pair (step machine b o v i) (step machine b o w i) := by
      funext i
      have addPair (x y z u scale : ℕ) :
          (x + scale * y) + (z + scale * u) = (x + z) + scale * (y + u) := by
        rw [Nat.mul_add]
        exact Nat.add_add_add_comm _ _ _ _
      exact addPair (v i) (w i) (v (machine.next b o i)) (w (machine.next b o i)) (2^264)
    exact (congrArg (transfer machine b t) h).trans (ih (step machine b o v) (step machine b o w))

def solve (t : Code) := entry (scan true t (scan false t startVec)) seed

theorem solve_count {n : ℕ} (t : Code) (ht : height t = n)
    (hu : (wires n t).Nodup) (hl : t.length ≤ 131) :
    solve t = pair (countSame (boardOf t ht hu)) (countCross (boardOf t ht hu)) := by
  have lo := scan_sound false t startVec 265 start_spec.2 (by omega)
  have up := scan_sound true t _ _ lo.2 (by omega)
  rw [solve, up.1, lo.1, start_spec.1, transfer_pair, transfer_pair, countSame, countCross,
    transfer_sound machine, transfer_sound machine]
  rfl

theorem count_bound {n : ℕ} (G : Board n) (b : Bool) : count G b ≤ Fintype.card (Sample G) := by
  calc
    _ ≤ ∑ _ω : Sample G, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      unfold hit
      split <;> decide
    _ = _ := by simp

theorem unpack {x y : ℕ} (hx : x < 2^264) :
    (pair x y % 2^264, pair x y / 2^264) = (x,y) := by
  have aux (d : ℕ) (hd : x < d) :
      ((d*y + x) % d, (d*y + x) / d) = (x,y) := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd,
      Nat.mul_add_div (by omega : 0 < d), Nat.div_eq_of_lt hd,Nat.add_zero]
  rw [pair, Nat.add_comm]
  exact aux _ hx

end Bunkbed.Buffer
