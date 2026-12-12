module

public import EvoMoranAsymptotics.Ancestry

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Set (forall_mem_image)

/-- Coordinatewise least upper bounds give a fixed point in any box. -/
lemma box_fixed {ι : Type} (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (F : (ι → ℝ) → ι → ℝ) (hm : Monotone F) (hp : 0 ≤ F 0) (hu : F b ≤ b) :
    ∃ x, 0 ≤ x ∧ x ≤ b ∧ F x = x := by
  let S : Set (ι → ℝ) := {x | x ≤ b ∧ x ≤ F x}
  have nz : 0 ∈ S := ⟨hb,hp⟩
  let x := fun i => sSup ((fun y => y i) '' S)
  have bd (i) : BddAbove ((fun y => y i) '' S) :=
    ⟨b i,forall_mem_image.mpr (fun _ hy => hy.1 i)⟩
  have xs {y} (hy : y ∈ S) : y ≤ x :=
    fun i => le_csSup (bd i) (Set.mem_image_of_mem _ hy)
  have sx : x ≤ b := fun i => csSup_le ⟨_,Set.mem_image_of_mem _ nz⟩
    (forall_mem_image.mpr (fun _ hy => hy.1 i))
  have fx : x ≤ F x := fun i => csSup_le ⟨_,Set.mem_image_of_mem _ nz⟩
    (forall_mem_image.mpr (fun _ hy => (hy.2.trans (hm (xs hy))) i))
  exact ⟨x,xs nz,sx,le_antisymm (xs ⟨(hm sx).trans hu,hm fx⟩) fx⟩

def incoming (G : Graph n) (x : Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ u, arrow G u v * x u

lemma incoming_mono (G : Graph n) : Monotone (incoming G) :=
  fun _ _ h _ => sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (arrow_nonneg _ _ _)

lemma incoming_nonneg (G : Graph n) {x : Fin n → ℝ} (hx : 0 ≤ x) (v : Fin n) :
    0 ≤ incoming G x v := sum_nonneg fun u _ => mul_nonneg (arrow_nonneg _ _ _) (hx u)

lemma incoming_scale (G : Graph n) (a : ℝ) (x : Fin n → ℝ) (v : Fin n) :
    incoming G (fun u => a * x u) v = a * incoming G x v := by
  rw [incoming,incoming,mul_sum]
  exact sum_congr rfl fun u _ => mul_left_comm _ _ _

lemma reversible (G : Graph n) (x y : Fin n → ℝ) :
    ∑ v, incoming G x v * y v / deg G v = ∑ v, incoming G y v * x v / deg G v := by
  have eq (a b : Fin n → ℝ) : ∑ v, incoming G a v * b v / deg G v =
      ∑ v, ∑ u, conduct G u v * a u * b v := by
    refine sum_congr rfl fun v _ => ?_
    simp only [incoming,div_eq_mul_inv,sum_mul]
    exact sum_congr rfl fun u _ => by unfold conduct; ring
  rw [eq,eq,sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [conduct_symm]; ring

end EvoMoranAsymptotics
