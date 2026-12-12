module

public import EvoMoranAsymptotics.Kernel

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
namespace Spectrum
variable {l k : ℕ}

def cut (t : Fin (l+1)) := t.val - 1
def width (l : ℕ) := 2^(3*l)
def ratio (t : Fin (l+1)) := 2^(l - cut t)

abbrev Stripe (l : ℕ) := Fin (2^(2*l))
abbrev Shade (l : ℕ) := (t : Fin (l+1)) × Fin (2^(3*l + cut t))
abbrev Site (k l : ℕ) := Fin k × Stripe l × Shade l

lemma shade_count (l : ℕ) : Fintype.card (Shade l) = 2^(4*l) := by
  have a (k : ℕ) : 1 + ∑ j : Fin k, 2^j.val = 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last]
      rw [← add_assoc,ih,pow_succ,mul_two]
  rw [show 4*l = 3*l+l by omega,pow_add,Fintype.card_sigma]
  simp only [Fintype.card_fin,pow_add,← mul_sum]
  congr 1
  rw [Fin.sum_univ_succ]
  simpa [cut] using a l

lemma site_count (k l : ℕ) : Fintype.card (Site k l) = k*(width l)^2 := by
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    shade_count,← pow_add,width,← pow_mul,show 2*l+4*l = 3*l*2 by omega]

lemma cut_le (t : Fin (l+1)) : cut t ≤ l := by unfold cut; omega

def pack (t : Fin (l+1)) :
    Stripe l ≃ Fin (2^(2*(l-cut t))) × Fin (2^(2*cut t)) :=
  Fintype.equivOfCardEq (by
    simp only [Stripe,Fintype.card_prod,Fintype.card_fin,← pow_add]
    rw [show 2*(l-cut t)+2*cut t = 2*l by have := cut_le t; omega])

def block (t : Fin (l+1)) (v : Stripe l) : Finset (Stripe l) :=
  univ.image fun i => (pack t).symm (((pack t) v).1,i)

lemma block_count (t : Fin (l+1)) (v : Stripe l) :
    (block t v).card = 2^(2*cut t) := by
  rw [block,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj
    ((pack t).symm.injective h)).2),card_univ,Fintype.card_fin]

@[simp] lemma mem_block (t : Fin (l+1)) (v w : Stripe l) :
    w ∈ block t v ↔ (pack t w).1 = (pack t v).1 := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    simp
  intro h
  exact mem_image.mpr ⟨(pack t w).2,mem_univ _,by rw [← h]; simp⟩

def paint (t : Fin (l+1)) : Finset (Shade l) := univ.image (Sigma.mk t)

@[simp] lemma mem_paint (t : Fin (l+1)) (z : Shade l) : z ∈ paint t ↔ z.1 = t := by
  constructor
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rfl
  rintro rfl
  exact mem_image.mpr ⟨z.2,mem_univ _,rfl⟩

lemma paint_count (t : Fin (l+1)) : (paint t).card = 2^(3*l+cut t) := by
  rw [paint,card_image_of_injective _ (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2),
    card_univ,Fintype.card_fin]

end Spectrum
end Amplifier

end EvoMoranAsymptotics
