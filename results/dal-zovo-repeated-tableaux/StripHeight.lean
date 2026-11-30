/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import StripYoung

namespace RepeatedTableaux.Strip
open Finset
variable {r N : ℕ}

/-- The first k boxes of the rectangle read row by row. -/
def cut (r N k : ℕ) (i : Fin r) : Fin (N+1) :=
  ⟨min N (k-i.val*N),by omega⟩

private theorem cut_antitone (k : ℕ) : Antitone (cut r N k) := by
  intro i j hij
  have hm := Nat.mul_le_mul_right N (show i.val ≤ j.val from hij)
  change min N _ ≤ min N _
  omega

private theorem cut_mono {a b : ℕ} (h : a ≤ b) : cut r N a ≤ cut r N b := by
  intro i
  change min N (a-i.val*N) ≤ min N (b-i.val*N)
  omega

private theorem cut_ne {a b : ℕ} (hab : a < b) (hb : b ≤ r*N) :
    cut r N a ≠ cut r N b := by
  intro h
  have hn : 0 < N := by by_contra! hz; simp_all
  let i : Fin r := ⟨a/N,(Nat.div_lt_iff_lt_mul hn).mpr (by omega)⟩
  have e := congrArg Fin.val (congrFun h i)
  change min N (a-a/N*N) = min N (b-a/N*N) at e
  have hd := Nat.mod_add_div a N
  rw [Nat.mul_comm N (a / N)] at hd
  have hm := Nat.mod_lt a hn
  omega

private def stages (r N : ℕ) : ℕ → List (Finset (Cell r N))
  | 0 => [rowIdeal (cut r N 0)]
  | k+1 => rowIdeal (cut r N (k+1)) :: stages r N k

private theorem stages_mem {k : ℕ} {u : Finset (Cell r N)} :
    u ∈ stages r N k ↔ ∃ j ≤ k, u = rowIdeal (cut r N j) := by
  induction k with
  | zero => simp [stages]
  | succ k ih =>
    rw [stages,List.mem_cons,ih]
    constructor
    · rintro (hh | ⟨j,hj,he⟩)
      · exact ⟨k+1,le_rfl,hh⟩
      · exact ⟨j,by omega,he⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.eq_or_lt_of_le hj with h | h
      · exact Or.inl (by rw [h])
      · exact Or.inr ⟨j,by omega,rfl⟩

private theorem stages_length (r N k : ℕ) : (stages r N k).length = k+1 := by
  induction k <;> simp_all [stages]

private theorem stages_nodup {k : ℕ} (hk : k ≤ r*N) : (stages r N k).Nodup := by
  induction k with
  | zero => simp [stages]
  | succ k ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih (by omega)⟩
    rintro hh
    obtain ⟨j,hj,he⟩ := stages_mem.mp hh
    apply cut_ne (a := j) (b := k+1) (by omega) hk
    exact le_antisymm (cut_mono (by omega)) ((rowIdeal_subset_iff _ _).mp he.le)

private theorem stages_flag (k : ℕ) (s : Finset (Cell r N))
    (hs : rowIdeal (cut r N k) ⊆ s) : IdealFlag s (stages r N k) := by
  have below (j : ℕ) {v : Finset (Cell r N)} (h : rowIdeal (cut r N j) ⊆ v) :
      IdealWithin v (rowIdeal (cut r N j)) :=
    ⟨h, fun x hx y _ hy => (rowIdeal_lower (cut_antitone j)).2 x hx y (mem_univ _) hy⟩
  induction k generalizing s with
  | zero => exact ⟨below _ hs,trivial⟩
  | succ k ih =>
    exact ⟨below _ hs,ih _ ((rowIdeal_subset_iff _ _).mpr (cut_mono (Nat.le_succ k)))⟩

private theorem count_rate_bound {α : Type*} [DecidableEq α] [PartialOrder α] [Fintype α]
    (l : List α) (w : ℕ) : (cornerRates l).count w ≤ l.length + 1 - w := by
  classical
  induction l with
  | nil => simp [cornerRates]
  | cons x l ih =>
    let a := (corners (x::l).toFinset).card
    have hc : a ≤ l.length+1 := (Finset.card_le_card (Finset.filter_subset _ _)).trans
      (List.toFinset_card_le (l := x::l))
    change List.count w (a :: cornerRates l) ≤ l.length+1+1-w
    by_cases h : a = w
    · simp [h]; omega
    · simp [h]; omega

private theorem cell_card (r N : ℕ) : Fintype.card (Cell r N) = r*(N+1) := by
  let e : Cell r N ≃ Fin r × Fin (N+1) :=
    ⟨fun p => (p.row,p.level),fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩
  simpa using Fintype.card_congr e

theorem strip_flag_height (hr : 0 < r) :
    flagHeight (univ : Finset (Cell r N)) r = r*N+1 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro l hl
    have hm := (mem_extensions _ _).mp hl
    have he := List.toFinset_card_of_nodup hm.1
    rw [hm.2.1,Finset.card_univ,cell_card,Nat.mul_add,Nat.mul_one] at he
    have hb := count_rate_bound l r
    omega
  · apply (flagHeight_characterization _ _ _).2
    refine ⟨stages r N (r*N),stages_flag _ _ (subset_univ _),stages_nodup le_rfl,?_,(stages_length _ _ _).ge⟩
    intro u hu
    obtain ⟨j,_,rfl⟩ := stages_mem.mp hu
    have hf := cut_antitone (r := r) (N := N) j
    refine ⟨⟨⟨⟨0,hr⟩,0⟩,(mem_rowIdeal _ _).mpr (Fin.zero_le _)⟩,?_⟩
    rw [corners_rowIdeal hf,card_frontier]

end RepeatedTableaux.Strip
#print axioms RepeatedTableaux.Strip.strip_flag_height
