module

public import EvoMoranAsymptotics.Wire
public import EvoMoranAsymptotics.Frame
public import EvoMoranAsymptotics.Bands

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
open Spectrum

def bundle (b : ℕ) := (32*b+2)*b^2

/-- Every level appears in the adjacency relation. The parameter t selects
the part of the graph where the fixation estimate will be tested. -/
def blueprint {l : ℕ} (t : Fin (l+1)) (hb : 2 ≤ width l) (hn : bundle (width l) ≤ n) :
    let b := width l
    let k := n / bundle b
    Frame (Site k l) (Wire (Site k l) b (n % bundle b)) n (ratio t) b := by
  let b := width l
  let B := bundle b
  have bp' : 2 ≤ b := hb
  let k := n/B
  let w := n%B
  let Z := Site k l
  let W := Wire Z b w
  have bp : 0 < B := by unfold B bundle; positivity
  have kp : 0 < k := Nat.div_pos hn bp
  have a : Fintype.card Z = k*b^2 := site_count k l
  have z : Fintype.card W = 32 * Fintype.card Z * b + w := by simp [W,Wire]
  have h : Fintype.card (Z ⊕ Z ⊕ W) = Fintype.card (Fin n) := by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,z,a]
    apply Eq.trans _ (Nat.mod_add_div n B)
    change _ = w + B*k
    unfold B bundle
    ring
  have u : Fintype.card (Fin w) ≤ Fintype.card (Z × Fin (34*b)) := by
    rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,a]
    apply (Nat.mod_lt n bp).le.trans
    unfold B bundle
    rw [mul_comm (32*b+2)]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ kp) (by omega)
  let e := Classical.choice (Function.Embedding.nonempty_of_card_le u)
  let f := (Expander.existence Z).choose
  have hf : Expander.Expands f := (Expander.existence Z).choose_spec
  have many : Fintype.card Z * b ≤ Fintype.card W := by
    rw [z,mul_assoc]
    omega
  have mp : 1 ≤ ratio t := by unfold ratio; exact Nat.one_le_pow _ _ (by decide)
  refine ⟨mp,hb,many,Fintype.equivOfCardEq h,Wire.source e,Wire.target f e,
    Wire.count f e,Wire.expands f e hf,band,reach,link,clique,?_,?_,?_,?_,reaches,
    clique_symm,band_count,reach_band,in_band,link_min,?_,fun x => tag x = t,
    pool t,pool_subset t,?_,?_,pool_size t,?_⟩
  · intro x
    simp
  · intro x
    simp [link]
  · intro x
    simp [clique,member]
  · intro x y
    simp [eq_comm]
  · intro x y hy
    exact ((member (tag x) x y).mp hy).1
  · intro x y hy
    exact ((member t x y).mp hy).2
  · intro x hx
    rw [clique,hx]
  · intro x hx
    rw [link,hx]
    exact link_size _ _

theorem same_graph {l : ℕ} (t u : Fin (l+1)) (hb : 2 ≤ width l) (hn : bundle (width l) ≤ n) :
    (blueprint t hb hn).graph = (blueprint u hb hn).graph := by
  ext i j
  rfl

end Amplifier

end EvoMoranAsymptotics
