module

public import EvoMoranAsymptotics.Drift

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

/-- Consecutive rows are tiled by complete bipartite blocks. The last link
is complete, allowing a variable number of hubs. -/
structure Tiles (n : ℕ) where
  h : ℕ
  size : ℕ → ℕ
  pos : ∀ i, i ≤ h + 1 → 0 < size i
  parts : ℕ → ℕ
  parts_pos : ∀ i, i < h → 0 < parts i
  covered : ∀ i, i < h → parts i ≤ size (i+1)
  coord : Fin n ≃ (Σ i : Fin (h+2), Fin (size i.val))

namespace Tiles
variable (L : Tiles n)

def level (v : Fin n) : ℕ := (L.coord v).1.val
def idx (v : Fin n) : ℕ := (L.coord v).2.val
def row (i : ℕ) : State n := univ.filter (fun v => L.level v = i)
def block (i m j : ℕ) : State n := (L.row i).filter (fun v => L.idx v % m = j)

lemma level_le (v : Fin n) : L.level v ≤ L.h+1 := Nat.le_of_lt_succ (L.coord v).1.isLt
lemma idx_lt (v : Fin n) : L.idx v < L.size (L.level v) := (L.coord v).2.isLt

@[simp] lemma mem_row {v : Fin n} {i : ℕ} : v ∈ L.row i ↔ L.level v = i := by simp [row]

lemma coord_surj {i k : ℕ} (hi : i ≤ L.h+1) (hk : k < L.size i) :
    ∃ v, L.level v = i ∧ L.idx v = k := by
  obtain ⟨v,hv⟩ := L.coord.surjective ⟨⟨i,Nat.lt_succ_of_le hi⟩,⟨k,hk⟩⟩
  exact ⟨v,by simp [level,hv],congrArg (fun p : Σ i : Fin (L.h+2), Fin (L.size i.val) => p.2.val) hv⟩

lemma coord_inj {v w : Fin n} (e : L.level v = L.level w) (a : L.idx v = L.idx w) :
    v = w := by
  apply L.coord.injective
  unfold level at e
  unfold idx at a
  generalize L.coord v = p, L.coord w = q at *
  obtain ⟨i,x⟩ := p
  obtain ⟨j,y⟩ := q
  have b : i = j := Fin.ext e
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext a)

lemma row_card {i : ℕ} (hi : i ≤ L.h+1) : (L.row i).card = L.size i := by
  rw [← card_range (L.size i)]
  apply card_bij (fun v _ => L.idx v)
  · intro v hv
    rw [mem_range, ← L.mem_row.mp hv]
    exact L.idx_lt v
  · intro v hv w hw e
    exact L.coord_inj ((L.mem_row.mp hv).trans (L.mem_row.mp hw).symm) e
  · intro k hk
    obtain ⟨v,hv,e⟩ := L.coord_surj hi (mem_range.mp hk)
    exact ⟨v,L.mem_row.mpr hv,e⟩


lemma block_bounds {i k j : ℕ} (hi : i ≤ L.h+1) (hk : 0 < k) (hj : j < k) :
    L.size i / k ≤ (L.block i k j).card ∧ (L.block i k j).card ≤ L.size i / k + 1 := by
  let f := fun v : Fin n => L.idx v / k
  have inj : Set.InjOn f (L.block i k j) := by
    intro v hv w hw e
    obtain ⟨av,bv⟩ := mem_filter.mp hv
    obtain ⟨aw,bw⟩ := mem_filter.mp hw
    apply L.coord_inj ((L.mem_row.mp av).trans (L.mem_row.mp aw).symm)
    change L.idx v / k = L.idx w / k at e
    have a := Nat.mod_add_div (L.idx v) k
    rw [bv,← bw,e,Nat.mod_add_div] at a
    exact a.symm
  rw [← card_image_of_injOn inj]
  constructor
  · rw [← card_range (L.size i / k)]
    apply card_le_card
    intro x hx
    have a := Nat.mul_le_mul_left k (show x+1 ≤ L.size i / k from mem_range.mp hx)
    rw [Nat.mul_succ] at a
    have b := Nat.mul_div_le (L.size i) k
    obtain ⟨v,hv,e⟩ := L.coord_surj hi (show j+k*x < L.size i by omega)
    refine mem_image.mpr ⟨v, mem_filter.mpr ⟨L.mem_row.mpr hv,?_⟩, ?_⟩
    · rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    · unfold f
      rw [e,Nat.add_mul_div_left _ _ hk,Nat.div_eq_of_lt hj,zero_add]
  · conv_rhs => rw [← card_range (L.size i / k + 1)]
    apply card_le_card
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    have b := L.idx_lt v
    rw [L.mem_row.mp (mem_filter.mp hv).1] at b
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right b.le))

def link (v w : Fin n) : Prop := L.level w = L.level v + 1 ∧
  (L.level v = L.h ∨ L.idx v % L.parts (L.level v) = L.idx w % L.parts (L.level v))

def graph : Graph n where
  Adj v w := L.link v w ∨ L.link w v
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v e => by simp [link] at e⟩

def up (v : Fin n) : State n := univ.filter (L.link v)
def down (v : Fin n) : State n := univ.filter (fun w => L.link w v)

@[simp] lemma mem_up {v w : Fin n} : w ∈ L.up v ↔ L.link v w := by simp [up]
@[simp] lemma mem_down {v w : Fin n} : w ∈ L.down v ↔ L.link w v := by simp [down]


lemma up_card {v : Fin n} {i : ℕ} (hv : L.level v = i) (hi : i < L.h) :
    L.size (i+1) / L.parts i ≤ (L.up v).card ∧
      (L.up v).card ≤ L.size (i+1) / L.parts i + 1 := by
  have hp := L.parts_pos i hi
  have ex : L.up v = L.block (i+1) (L.parts i) (L.idx v % L.parts i) := by
    ext w
    simp [link,hv,hi.ne,block,eq_comm]
  rw [ex]
  exact L.block_bounds (by omega) hp (Nat.mod_lt _ hp)

lemma down_card {v : Fin n} {i : ℕ} (hv : L.level v = i+1) (hi : i < L.h) :
    L.size i / L.parts i ≤ (L.down v).card ∧
      (L.down v).card ≤ L.size i / L.parts i + 1 := by
  have hp := L.parts_pos i hi
  have ex : L.down v = L.block i (L.parts i) (L.idx v % L.parts i) := by
    ext w
    by_cases hw : L.level w = i
    · simp [link,hv,block,hw,hi.ne]
    · simp [link,hv,block,hw,Ne.symm hw]
  rw [ex]
  exact L.block_bounds (by omega) hp (Nat.mod_lt _ hp)

lemma up_hub {v : Fin n} (hv : L.level v = L.h) : L.up v = L.row (L.h+1) := by
  ext w
  simp [link,hv]

lemma down_hub {v : Fin n} (hv : L.level v = L.h+1) : L.down v = L.row L.h := by
  ext w
  simp [link,hv]
  grind

lemma ends (v : Fin n) : (L.level v = 0 → L.down v = ∅) ∧
    (L.level v = L.h+1 → L.up v = ∅) := by
  constructor <;> intro hv <;> ext w <;> have := L.level_le w <;> simp [link,hv]
  omega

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
  · exact lt_of_lt_of_le (Nat.div_pos (L.covered _ e) (L.parts_pos _ e)) (L.up_card (v := v) rfl e).1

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

end Tiles

end EvoMoranAsymptotics
