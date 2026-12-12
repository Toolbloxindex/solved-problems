module

public import EvoMoranAsymptotics.Kernel
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Expander
open Equiv
variable {X : Type} [Fintype X]

def sends (s t : Finset X) : Finset (Perm X) := univ.filter (fun f => s.image f ⊆ t)

lemma same_size {s t : Finset X} (h : s.card = t.card) :
    ∃ f : Perm X, s.image f = t := by
  let e : (↥s) ≃ (↥t) := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact e.extendSubtype_mem x hx
  · rw [card_image_of_injective _ e.extendSubtype.injective,h]

lemma perm_count (s t : Finset X) :
    (sends s t).card * (Fintype.card X).choose s.card =
      t.card.choose s.card * Fintype.card (Perm X) := by
  let U := powersetCard s.card (univ : Finset X)
  let hit := fun (f : Perm X) (w : Finset X) => if w.image f ⊆ t then (1:ℕ) else 0
  have by_perm (f : Perm X) : ∑ w ∈ U, hit f w = t.card.choose s.card := by
    unfold hit
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,← card_powersetCard]
    apply card_bij (fun w _ => w.image f)
    · intro w hw
      obtain ⟨h,a⟩ := mem_filter.mp hw
      exact mem_powersetCard.mpr ⟨a,(card_image_of_injective w f.injective).trans
        (mem_powersetCard.mp h).2⟩
    · intro w _ u _ a
      simpa [image_image,Function.comp_def] using congrArg (fun z : Finset X => z.image f.symm) a
    · intro w hw
      obtain ⟨b,c⟩ := mem_powersetCard.mp hw
      have z : (w.image f.symm).image f = w := by simp [image_image,Function.comp_def]
      refine ⟨w.image f.symm,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,?_⟩,z⟩
      · rw [card_image_of_injective _ f.symm.injective,c]
      · rwa [z]
  have by_set (w : Finset X) (hw : w ∈ U) : ∑ f, hit f w = (sends s t).card := by
    obtain ⟨g,hg⟩ := same_size (mem_powersetCard.mp hw).2.symm
    subst w
    unfold hit sends
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    apply card_bij (fun (f : Perm X) _ => g.trans f)
    · intro f hf
      rw [mem_filter] at hf ⊢
      simpa [image_image,Function.comp_def] using hf
    · intro f _ k _ e
      ext x
      simpa using DFunLike.congr_fun e (g.symm x)
    · intro f hf
      refine ⟨g.symm.trans f,?_,by ext; simp⟩
      rw [mem_filter] at hf ⊢
      simp only [mem_univ,true_and] at hf ⊢
      rw [image_image]
      simpa [Function.comp_def] using hf
  have a := sum_congr (s₁ := U) rfl by_set
  rw [sum_comm] at a
  simp_rw [by_perm] at a
  simp only [sum_const,nsmul_eq_mul,U,card_powersetCard,card_univ] at a
  rw [mul_comm,mul_comm (t.card.choose s.card)]
  exact a.symm

lemma ratio_choose {k t : ℕ} (ht : 4*t ≤ 3*k) (s : ℕ) :
    4^s * t.choose s ≤ 3^s * k.choose s := by
  induction s generalizing k t with
  | zero => simp
  | succ s ih =>
    cases t with
    | zero => simp
    | succ t =>
      cases k with
      | zero => omega
      | succ k =>
        have a := Nat.mul_le_mul ht (ih (k := k) (t := t) (by omega))
        apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos s)
        rw [mul_assoc,mul_assoc (3^_),← Nat.add_one_mul_choose_eq,← Nat.add_one_mul_choose_eq,
          pow_succ,pow_succ]
        convert! a using 1 <;> ring

lemma count_bound {s t : Finset X} (hs : 2*s.card ≤ Fintype.card X)
    (ht : t.card ≤ s.card + s.card/2) :
    let a := (Fintype.card X).choose s.card
    a^2 * (sends s t).card^32 * 4^s.card ≤ Fintype.card (Perm X)^32 := by
  let k := Fintype.card X
  let a := k.choose s.card
  let p := Fintype.card (Perm X)
  let z := (sends s t).card
  have ap : 0 < a := Nat.choose_pos (by unfold k; omega)
  have e : z*a = t.card.choose s.card*p := perm_count s t
  have u : a*z ≤ 4^s.card*p := by
    rw [mul_comm a,e]
    refine Nat.mul_le_mul_right p ((Nat.choose_le_two_pow _ _).trans ?_)
    rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have v : 4^s.card*z ≤ 3^s.card*p := by
    apply Nat.le_of_mul_le_mul_right _ ap
    rw [mul_assoc,e]
    have w := Nat.mul_le_mul_right p (ratio_choose (k := k) (t := t.card) (by unfold k; omega) s.card)
    unfold a
    convert! w using 1 <;> ring
  change a^2 * z^32 * _ ≤ p^32
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (4^s.card)^30 by positivity)
  have d : (4^s.card)^2 * 4^s.card * (3^s.card)^30 ≤ (4^s.card)^30 := by
    have swap (a b : ℕ) : (a^s.card)^b = (a^b)^s.card := by rw [← pow_mul,mul_comm, pow_mul]
    rw [swap,swap 3,swap 4 30,← mul_pow,← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  have g := Nat.mul_le_mul (Nat.pow_le_pow_left u 2) (Nat.pow_le_pow_left v 30)
  have l := Nat.mul_le_mul_right (4^s.card) g
  apply le_trans _ (l.trans (le_trans _ (Nat.mul_le_mul_left (p^32) d)))
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

end Expander

end EvoMoranAsymptotics
