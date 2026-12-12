module

public import EvoMoranAsymptotics.Layers

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Layers
variable (L : Layers n)

lemma partition (v : Fin n) : L.graph.neighborFinset v = L.up v ∪ L.down v := by
  ext w
  rw [SimpleGraph.mem_neighborFinset,mem_union,L.mem_up,L.mem_down]
  rfl

lemma separate (v : Fin n) : Disjoint (L.up v) (L.down v) := by
  rw [disjoint_left]
  intro w hu hd
  have a := (L.mem_up.mp hu).1
  have b := (L.mem_down.mp hd).1
  omega

lemma degree (v : Fin n) : L.graph.degree v = (L.up v).card + (L.down v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, L.partition,card_union_of_disjoint (L.separate v)]

lemma hub_degree {v : Fin n} (hv : L.level v = L.h+1) : L.graph.degree v = L.size L.h := by
  rw [L.degree,(L.ends v).2 hv,L.down_hub hv,L.row_card (by omega),card_empty,zero_add]

lemma bulk_degree {v : Fin n} (hv : L.level v = L.h) :
    (L.up v).card = L.size (L.h+1) := by rw [L.up_hub hv,L.row_card le_rfl]

lemma has_parent {v : Fin n} (hv : L.level v ≤ L.h) : (L.up v).Nonempty := by
  apply card_pos.mp
  rcases hv.eq_or_lt with e|e
  · rw [L.bulk_degree e]
    exact L.pos _ le_rfl
  · rw [L.up_card rfl e]
    obtain ⟨k,_,b⟩ := L.blocks _ e
    have := L.pos (L.level v+1) (by omega)
    rw [b] at this
    exact Nat.pos_of_ne_zero fun eq => by simp [eq] at this

theorem connected : L.graph.Connected := by
  obtain ⟨v,hv,_⟩ := L.coord_surj (show L.h ≤ L.h+1 by omega) (L.pos _ (by omega))
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨v,fun w => ?_⟩
  suffices ∀ k u, L.h+1 - L.level u ≤ k → L.graph.Reachable v u from this _ w le_rfl
  intro k
  induction k with
  | zero =>
    intro u hu
    have := L.level_le u
    exact SimpleGraph.Adj.reachable (G := L.graph) (Or.inl ⟨by omega,Or.inl hv⟩)
  | succ k ih =>
    intro u hu
    by_cases h : L.level u ≤ L.h
    · obtain ⟨a,ha⟩ := L.has_parent h
      have e := L.mem_up.mp ha
      have b := e.1
      exact (ih a (by omega)).trans (SimpleGraph.Adj.reachable (G := L.graph) (Or.inr e))
    · have := L.level_le u
      exact ih u (by omega)

lemma sum_rows (f : Fin n → ℝ) :
    ∑ v, f v = ∑ i ∈ range (L.h+2), ∑ v ∈ L.row i, f v := by
  symm
  exact sum_fiberwise_of_maps_to (g := L.level)
    (fun v _ => mem_range.mpr (Nat.lt_succ_of_le (L.level_le v))) f

def pressure (S : State n) : ℝ := ∑ w ∈ S, 1 / deg L.graph w

lemma pressure_bounds (h : Valid L.graph) (S : State n) {a b : ℝ}
    (ha : 0 < a) (hd : ∀ w ∈ S, a ≤ deg L.graph w ∧ deg L.graph w ≤ b) :
    S.card / b ≤ L.pressure S ∧ L.pressure S ≤ S.card / a := by
  have c (z : ℝ) : ∑ _w ∈ S, 1 / z = (S.card : ℝ) / z := by
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  rw [← c b,← c a]
  exact ⟨sum_le_sum fun w hw => one_div_le_one_div_of_le (h.deg_pos _) (hd w hw).2,
    sum_le_sum fun w hw => one_div_le_one_div_of_le ha (hd w hw).1⟩

def labels (B a : ℝ) (v : Fin n) := B * a ^ L.level v

lemma layer_balance (v : Fin n) (B a r : ℝ) (ha : 0 < a) :
    balance L.graph r (L.labels B a) v =
    (1 / deg L.graph v) * L.labels B a v *
      ((1 - r * a) * L.pressure (L.up v) + (1 - r / a) * L.pressure (L.down v)) := by
  let t := L.labels B a
  let F := fun w => 1 / deg L.graph v * (1 / deg L.graph w) * (t v - r * t w)
  have e : balance L.graph r t v = ∑ w ∈ L.graph.neighborFinset v, F w := by
    have eq : L.graph.neighborFinset v = univ.filter (L.graph.Adj v) := by ext; simp
    rw [eq,sum_filter]
    unfold balance conduct arrow F
    exact sum_congr rfl fun w _ => by split <;> simp
  change balance L.graph r t v = _
  rw [e,L.partition,sum_union (L.separate v),mul_add]
  unfold pressure
  simp only [mul_sum]
  congr 1
  · refine sum_congr rfl fun w hw => ?_
    have e' : t w = t v * a := by
      unfold t labels
      rw [(L.mem_up.mp hw).1,pow_succ,mul_assoc]
    unfold F
    rw [e']
    unfold t
    ring
  · refine sum_congr rfl fun w hw => ?_
    have e' : t v = t w * a := by
      unfold t labels
      rw [(L.mem_down.mp hw).1,pow_succ,mul_assoc]
    change F w = 1 / deg L.graph v * t v * ((1 - r / a) * (1 / deg L.graph w))
    unfold F
    rw [e']
    field_simp

end Layers

end EvoMoranAsymptotics
