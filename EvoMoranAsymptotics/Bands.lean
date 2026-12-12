module

public import EvoMoranAsymptotics.Shades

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

def band (x : Site k l) : Finset (Site k l) :=
  {x.1} ×ˢ univ ×ˢ univ

def neighborhood (t : Fin (l+1)) (x : Site k l) : Finset (Site k l) :=
  {x.1} ×ˢ block t x.2.1 ×ˢ univ

def pool (t : Fin (l+1)) (x : Site k l) : Finset (Site k l) :=
  {x.1} ×ˢ block t x.2.1 ×ˢ paint t

def tag (x : Site k l) := x.2.2.1
def link (x : Site k l) := neighborhood (tag x) x
def clique (x : Site k l) := pool (tag x) x
def reach (x : Site k l) := univ.filter (fun y => x ∈ link y)

lemma band_count (x : Site k l) : (band x).card = (width l)^2 := by
  simp only [band,card_product,card_singleton,card_univ,one_mul,Stripe,Fintype.card_fin,
    shade_count,← pow_add,width,← pow_mul]
  rw [show 2*l+4*l = 3*l*2 by omega]

lemma link_count (t : Fin (l+1)) (x : Site k l) :
    (neighborhood t x).card = 2^(2*cut t+4*l) := by
  simp only [neighborhood,card_product,card_singleton,one_mul,block_count,
    card_univ,shade_count,pow_add]

lemma link_min (x : Site k l) : width l ≤ (link x).card := by
  rw [link,link_count,width]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma link_size (t : Fin (l+1)) (x : Site k l) :
    (ratio t)^2 * (neighborhood t x).card = (width l)^2 := by
  rw [link_count,ratio,width,← pow_mul,← pow_mul,← pow_add,
    show (l-cut t)*2+(2*cut t+4*l) = 3*l*2 by have := cut_le t; omega]

lemma pool_size (t : Fin (l+1)) (x : Site k l) :
    (ratio t)^3 * (pool t x).card = (width l)^2 := by
  simp only [pool,card_product,card_singleton,one_mul,block_count,paint_count,ratio,
    width,← pow_mul,← pow_add]
  rw [show (l-cut t)*3+(2*cut t+(3*l+cut t)) = 3*l*2 by have := cut_le t; omega]

@[simp] lemma mem_band (x y : Site k l) : y ∈ band x ↔ y.1 = x.1 := by
  simp only [band,mem_product,mem_singleton,mem_univ,and_true]

@[simp] lemma mem_neighborhood (t : Fin (l+1)) (x y : Site k l) :
    y ∈ neighborhood t x ↔ y.1 = x.1 ∧ y.2.1 ∈ block t x.2.1 := by
  simp only [neighborhood,mem_product,mem_singleton,mem_univ,and_true]

lemma member (t : Fin (l+1)) (x y : Site k l) :
    y ∈ pool t x ↔ y ∈ neighborhood t x ∧ tag y = t := by
  simp only [pool,mem_product,mem_singleton,mem_paint,mem_neighborhood,tag,and_assoc]

lemma reaches (x y : Site k l) : y ∈ reach x ↔ x ∈ link y := by simp [reach]

lemma pool_subset (t : Fin (l+1)) (x : Site k l) : pool t x ⊆ reach x := by
  intro y h
  obtain ⟨e,z⟩ := (member t x y).mp h
  rw [reaches,link,z]
  simpa [eq_comm] using e

lemma clique_symm (x y : Site k l) : y ∈ clique x ↔ x ∈ clique y := by
  rw [clique,clique,member,member]
  by_cases a : tag y = tag x
  · rw [a]
    simp [eq_comm]
  exact iff_of_false (fun h => a h.2) (fun h => a h.2.symm)

lemma in_band (x : Site k l) : link x ⊆ band x := by
  intro z hz
  simp [link] at hz
  exact (mem_band x z).mpr hz.1

lemma reach_band (x : Site k l) : reach x ⊆ band x := by
  intro z hz
  have a := in_band z ((reaches _ _).mp hz)
  simpa [eq_comm] using a

end Spectrum
end Amplifier

end EvoMoranAsymptotics
