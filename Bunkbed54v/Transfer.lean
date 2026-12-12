module

public import Bunkbed54v.Invariant

@[expose] public section

/-! The transfer is the backward recurrence on continuation counts. Each
independent edge gives two summands, including when both branches coincide. -/
namespace Bunkbed
open Slot

abbrev Values := State → ℕ

def step (M : Machine) (b : Bool) (o : Op) (v : Values) : Values :=
  fun i => v i + v (M.next b o i)

def transfer (M : Machine) (b : Bool) (t : Code) (v : Values) : Values :=
  t.foldl (fun w o => step M b o w) v

noncomputable def terminal (M : Machine) (b : Bool) : Values :=
  fun i => hit (M.rel i src (tip b))

theorem peel {α : Type} {a : α} {l : List α} (g : Bool → Coins l → ℕ) :
    (∑ f : Coins (a :: l), g (f 0) (rest f)) =
      ∑ f : Coins l, (g true f + g false f) := by
  let e : (Bool × Coins l) ≃ Coins (a :: l) := Fin.consEquiv (fun _ => Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
  have aux (b : Bool) (f : Coins l) : rest (e (b,f)) = f := by
    funext j
    exact Fin.cons_succ (α := fun _ => Bool) b f j
  have hd (b : Bool) (f : Coins l) : e (b,f) 0 = b := rfl
  simp only [aux, hd]

theorem transfer_sum (M : Machine) (b : Bool) (n : ℕ) (s : State)
    (t : Code) (v : Values) :
    (∑ f : Coins (wires n t), v (run M b n s t f)) = transfer M b t v s := by
  induction t generalizing v with
  | nil =>
    change (∑ _f : Fin 0 → Bool, v s) = v s
    simp
  | cons o t ih =>
    let g (c : Bool) (f : Coins (wires n t)) := v (branch M b o (run M b n s t f) c)
    let e := (pt n (height t), target n (height t) o)
    change (∑ f : Coins (e :: wires n t), g (f 0) (rest f)) = transfer M b t (step M b o v) s
    rw [peel, ← ih]
    apply Finset.sum_congr rfl
    intro f _
    cases o <;> simp [g,branch,step,add_comm]

def boardOf {n : ℕ} (t : Code) (ht : height t = n) (hu : (wires n t).Nodup) : Board n :=
  ⟨wires n t, ordered_wires t ht.le,hu⟩

/-- Exact count among all pairs of Boolean functions on the edge indices. -/
theorem transfer_sound {n : ℕ} (M : Machine) (t : Code) (ht : height t = n)
    (hu : (wires n t).Nodup) (b : Bool) :
    count (boardOf t ht hu) b =
      transfer M true t (transfer M false t (terminal M b)) M.start := by
  unfold count
  rw [Fintype.sum_prod_type, ← transfer_sum M true n]
  apply Finset.sum_congr rfl
  intro u _
  rw [← transfer_sum M false n]
  apply Finset.sum_congr rfl
  intro d _
  exact congrArg hit (propext (both_fits M t ht u d src (tip b)))

end Bunkbed
