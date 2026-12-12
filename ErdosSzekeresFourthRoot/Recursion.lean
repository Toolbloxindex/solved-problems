module

public import ErdosSzekeresFourthRoot.Average

/-! Initial word counts and the recursive upper bound for arbitrary constraints. -/

@[expose] public section
noncomputable section
namespace ES
open Finset
open scoped Classical

variable {α : Type} {I : Finset α} {fee : α → ℝ} {ok : α → Walk → Prop}
    {Q : Constraint} {m h l K d H B a χ : ℕ} {u : Node} {P : Points}
    {c : ℝ} {A U : ℕ} {x y : Rank} {p : Pt}

abbrev Words (m : ℕ) := (range m).powerset
def ones (s : Finset ℕ) (i : ℕ) := (s ∩ range i).card

theorem ones_succ (s : Finset ℕ) (i : ℕ) :
    ones s (i+1) = ones s i + if i ∈ s then 1 else 0 := by
  unfold ones
  rw [range_add_one,inter_comm s,inter_comm s]
  by_cases hi : i ∈ s
  · rw [insert_inter_of_mem hi,card_insert_of_notMem (by simp),ite_eq_left hi]
  rw [insert_inter_of_notMem hi,ite_eq_right hi,add_zero]

theorem ones_word (A U : ℕ) (x y : Rank) (p : Pt) {i : ℕ} (hi : i ≤ A+U) :
    ones (word A U x y p) i = path U x y p i := by
  induction i with
  | zero => simp [ones,path_zero]
  | succ i ih =>
    rw [ones_succ, ih (by omega)]
    have hs := path_steps U x y p (Nat.le_succ i)
    simp only [word,mem_filter,mem_range,show i < A + U from hi,true_and]
    change path U x y p i + (if path U x y p i < path U x y p i.succ then 1 else 0) =
      path U x y p i.succ
    split <;> omega

def bottom (m : ℕ) (s : Finset ℕ) (w : Walk) := ∀ t ≤ m, w t = ones s t

theorem base_counts (χ m : ℕ) (Q : Constraint) :
    Counts χ m Q (bill (Words m) (bottom m) (fun _ => 1) Q) := by
  intro c P A U x y ho _ _ hl he hq
  subst m
  have hc : P.card ≤ ((Words (A+U)).filter fun s => ∃ w, bottom (A+U) s w ∧ Q w).card := by
    apply card_le_card_of_injOn (word A U x y)
    · intro p hp
      exact mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),path U x y p,
        fun t ht => (ones_word A U x y p ht).symm,hq p hp⟩
    intro p hp q hq he
    rcases lt_trichotomy (X c p) (X c q) with h|h|h
    · exact (words_ne hl hp hq h he).elim
    · exact ho hp hq h
    · exact (words_ne hl hq hp h he.symm).elim
  unfold bill term
  rw [sum_boole]
  exact_mod_cast hc

def extendsMask (m H B a : ℕ) (ok : α → Walk → Prop) (i : Mask × α) (w : Walk) :=
  Stair w ∧ ∃ v, ok i.2 v ∧ Near m H B a i.1 w v

def penalty (m d H B a : ℕ) : ℝ := 3 * ((d:ℝ)+1) * rankCost m d H B a

theorem penalty_nn (m d H B a : ℕ) : 0 ≤ penalty m d H B a := by
  unfold penalty
  positivity

theorem bill_prod (F : Finset Mask) :
    bill (F ×ˢ I) (extendsMask m H B a ok) (fun i => penalty m d H B a * fee i.2) Q =
      penalty m d H B a * ∑ M ∈ F, bill I ok fee (previous Q m H B a M) := by
  unfold bill
  rw [sum_product,mul_sum]
  apply sum_congr rfl
  intro M _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  have he : (∃ w, extendsMask m H B a ok (M,i) w ∧ Q w) ↔
      ∃ v, ok i v ∧ previous Q m H B a M v := by
    constructor
    · rintro ⟨w,⟨hs,v,hv,hn⟩,hq⟩
      exact ⟨v,hv,w,hq,hs,hn⟩
    rintro ⟨v,hv,w,hq,hs,hn⟩
    exact ⟨w,⟨hs,v,hv,hn⟩,hq⟩
  simp only [term,he,mul_ite,mul_zero]

def layerCost (h l K : ℕ) (err : Node → ℕ) (ref : Signal) :=
  ∏ u ∈ nodes K, factor h l (err u) u ref

theorem next_counts
    (hh : 0 < h) (hk : 0 < K) (hm : m ≤ width h K)
    (hd : d ≤ m) (ht : χ + m + 2 * (3*h-1) ≤ 2*(m-d)+5)
    (ha : 0 < a) (ha' : a ≤ H) (hB : 0 < B)
    (hf : ∀ i ∈ I, 0 ≤ fee i)
    (hc : ∀ Q, Counts χ (m-d) Q (bill I ok fee Q))
    {err : Mask × α → Node → ℕ} {ref : Mask × α → Signal}
    (hu : Trust m h (nodes K) (Mask.family m d H B a ×ˢ I)
      (extendsMask m H B a ok) err ref l) (Q : Constraint) :
    Counts χ m Q (bill (Mask.family m d H B a ×ˢ I) (extendsMask m H B a ok)
      (fun i => penalty m d H B a * fee i.2 * layerCost h l K (err i) (ref i)) Q) := by
  intro c P A U x y ho hg hp hv he hq
  subst m
  apply average_nodes (nodes K) hh (fee := fun i => penalty (A+U) d H B a * fee i.2)
    (fun _ e => mul_nonneg (penalty_nn _ _ _ _ _) (hf _ (mem_product.mp e).2)) hu _ hq
  intro S hs Q hq' he
  rw [bill_prod]
  have hw := narrow_of_match (hv.sub hs) hh hk hm he
  exact class_count (ho.mono hs) (general_sub hg hs) (hp.sub hs) (hv.sub hs) hw hd
    (by omega) ha ha' hB hq' (fun _ _ => bill_nn hf) (fun _ _ => hc _)

end ES
