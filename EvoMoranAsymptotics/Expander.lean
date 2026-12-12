module

public import EvoMoranAsymptotics.PermCount

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Expander
open Equiv
variable {X : Type} [Fintype X]

abbrev Family (X : Type) := Fin 32 → Perm X

def blocked (s u : Finset X) : Finset (Family X) :=
  Fintype.piFinset (fun _ => sends s (s ∪ u))

def failures (X : Type) [Fintype X] (j : ℕ) :=
  (powersetCard j (univ : Finset X)).biUnion fun s =>
    (powersetCard (j/2) (univ : Finset X)).biUnion fun u => blocked s u

lemma half_choose {k j : ℕ} (hj : 2*j ≤ k) : k.choose (j/2) ≤ k.choose j := by
  have a : ∀ l, j/2 ≤ l → l ≤ j → k.choose (j/2) ≤ k.choose l := by
    intro l hl z
    induction l, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  exact a j (by omega) le_rfl

lemma size_bound (j : ℕ) (hj : 2*j ≤ Fintype.card X) :
    (failures X j).card * 4^j ≤ Fintype.card (Family X) := by
  let k := Fintype.card X
  let a := k.choose j
  let N := Fintype.card (Family X)
  let U := powersetCard j (univ : Finset X)
  let V := powersetCard (j/2) (univ : Finset X)
  have e : U.card = a := by simp [U,a,k]
  have z : V.card ≤ a := by simpa [V,a,k] using half_choose hj
  have B (s) (hs : s ∈ U) (t) (ht : t ∈ V) :
      (blocked s t).card * 4^j ≤ N / a^2 := by
    have d := (mem_powersetCard.mp hs).2
    have f := (mem_powersetCard.mp ht).2
    have v := count_bound (s := s) (t := s ∪ t) (by rwa [d])
      (by rw [d]; simpa [d,f] using card_union_le s t)
    rw [Nat.le_div_iff_mul_le (by have p : 0 < a := Nat.choose_pos (by unfold k; omega); positivity)]
    unfold blocked N Family
    rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Fintype.card_fun,
      Fintype.card_fin,mul_comm _ (a^2),← mul_assoc]
    simpa only [d,a,k] using v
  apply (Nat.mul_le_mul_right _ (card_biUnion_le)).trans
  rw [sum_mul]
  apply le_trans (b := ∑ _s ∈ U, ∑ _t ∈ V, N / a^2)
  · refine sum_le_sum fun s hs => ?_
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [sum_mul]
    exact sum_le_sum (B s hs)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,e,← mul_assoc]
  apply le_trans _ (Nat.mul_div_le N (a^2))
  rw [sq]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z)

lemma partial_bound (X : Type) [Fintype X] (h : ℕ) (hh : 2*h ≤ Fintype.card X) :
    (∑ i ∈ range h, ((failures X (i+1)).card : ℝ)) ≤
      Fintype.card (Family X) * (1-1/(4:ℝ)^h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ]
    have e : (failures X (h+1)).card * (4:ℝ)^(h+1) ≤ Fintype.card (Family X) := by
      exact_mod_cast size_bound (h+1) hh
    have b := (le_div_iff₀ (by positivity)).mpr e
    apply (add_le_add (ih (by omega)) b).trans
    rw [pow_succ]
    field_simp
    linarith

def leaves (f : Family X) (s : Finset X) : Finset (Fin 32 × X) :=
  (univ ×ˢ s).filter fun z => f z.1 z.2 ∉ s

def Expands (f : Family X) :=
  ∀ s : Finset X, 2*s.card ≤ Fintype.card X → s.card ≤ 2*(leaves f s).card

theorem existence (X : Type) [Fintype X] : ∃ f : Family X, Expands f := by
  let h := Fintype.card X / 2
  let B := (range h).biUnion fun i => failures X (i+1)
  have u : (B.card : ℝ) ≤ Fintype.card (Family X) * (1-1/(4:ℝ)^h) := by
    apply le_trans _ (partial_bound X h (by unfold h; omega))
    exact_mod_cast (show B.card ≤ ∑ i ∈ range h, (failures X (i+1)).card from card_biUnion_le)
  have p : (0:ℝ) < Fintype.card (Family X) := by exact_mod_cast Fintype.card_pos
  have lt : B.card < (univ : Finset (Family X)).card := by
    rw [card_univ]
    exact_mod_cast u.trans_lt (mul_lt_of_lt_one_right p (by
      exact sub_lt_self _ (by positivity)))
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨f,fun s hs => ?_⟩
  by_contra! e
  let T := (leaves f s).image (fun z => f z.1 z.2)
  have ct : T.card ≤ (leaves f s).card := card_image_le
  obtain ⟨v,hv,_,cv⟩ := exists_subsuperset_card_eq (subset_univ T)
    (show T.card ≤ s.card/2 by omega) (by rw [card_univ]; omega)
  apply hf
  apply mem_biUnion.mpr
  refine ⟨s.card-1,mem_range.mpr (by unfold h; omega),?_⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.card)]
  refine mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_biUnion.mpr ⟨v,mem_powersetCard.mpr ⟨subset_univ _,cv⟩,?_⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_filter.mpr
  refine ⟨mem_univ _,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  by_cases a : f i x ∈ s
  · exact mem_union_left _ a
  exact mem_union_right _ (hv (mem_image.mpr ⟨(i,x),mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_univ _,hx⟩,a⟩,rfl⟩))

end Expander

end EvoMoranAsymptotics
