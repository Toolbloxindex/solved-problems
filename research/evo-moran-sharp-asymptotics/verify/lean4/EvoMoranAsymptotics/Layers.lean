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
structure Layers (n : ℕ) where
  h : ℕ
  size : ℕ → ℕ
  pos : ∀ i, i ≤ h + 1 → 0 < size i
  width : ℕ → ℕ
  back : ℕ → ℕ
  blocks : ∀ i, i < h → ∃ k, size i = k * width i ∧ size (i+1) = k * back i
  coord : Fin n ≃ (Σ i : Fin (h+2), Fin (size i.val))

namespace Layers
variable (L : Layers n)

def level (v : Fin n) : ℕ := (L.coord v).1.val
def idx (v : Fin n) : ℕ := (L.coord v).2.val
def row (i : ℕ) : State n := univ.filter (fun v => L.level v = i)
def block (i m j : ℕ) : State n := (L.row i).filter (fun v => L.idx v / m = j)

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

lemma block_card {i m k j : ℕ} (hi : i ≤ L.h+1) (he : L.size i = k * m)
    (hj : j < k) : (L.block i m j).card = m := by
  by_cases hm : m = 0
  · have := L.pos i hi
    simp [hm] at he
    omega
  have hp := Nat.pos_of_ne_zero hm
  conv_rhs => rw [← card_range m]
  apply card_bij (fun v _ => L.idx v % m)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  · intro v hv w hw e
    obtain ⟨hv,ev⟩ := mem_filter.mp hv
    obtain ⟨hw,ew⟩ := mem_filter.mp hw
    apply L.coord_inj ((L.mem_row.mp hv).trans (L.mem_row.mp hw).symm)
    have a := Nat.mod_add_div (L.idx v) m
    rw [ev,e,← ew,Nat.mod_add_div] at a
    exact a.symm
  · intro x hx
    have ax := mem_range.mp hx
    have b : x + m * j < L.size i := by
      rw [he,mul_comm k]
      exact lt_of_lt_of_le (by rw [Nat.mul_succ]; omega : x + m*j < m*(j+1))
        (Nat.mul_le_mul_left m hj)
    obtain ⟨v,hv,e⟩ := L.coord_surj hi b
    refine ⟨v, mem_filter.mpr ⟨L.mem_row.mpr hv,?_⟩, ?_⟩
    · rw [e,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt ax,zero_add]
    · rw [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ax]

def link (v w : Fin n) : Prop := L.level w = L.level v + 1 ∧
  (L.level v = L.h ∨ L.idx v / L.width (L.level v) = L.idx w / L.back (L.level v))

def graph : Graph n where
  Adj v w := L.link v w ∨ L.link w v
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v e => by simp [link] at e⟩

def up (v : Fin n) : State n := univ.filter (L.link v)
def down (v : Fin n) : State n := univ.filter (fun w => L.link w v)

@[simp] lemma mem_up {v w : Fin n} : w ∈ L.up v ↔ L.link v w := by simp [up]
@[simp] lemma mem_down {v w : Fin n} : w ∈ L.down v ↔ L.link w v := by simp [down]

lemma up_card {v : Fin n} {i : ℕ} (hv : L.level v = i) (hi : i < L.h) :
    (L.up v).card = L.back i := by
  obtain ⟨k,a,b⟩ := L.blocks i hi
  have z := L.idx_lt v
  rw [hv,a] at z
  have hp : 0 < L.width i := Nat.pos_of_ne_zero (fun e => by simp [e] at z)
  have lt := (Nat.div_lt_iff_lt_mul hp).mpr z
  have ex : L.up v = L.block (i+1) (L.back i) (L.idx v / L.width i) := by
    ext w
    simp [link,hv,hi.ne,block,eq_comm]
  rw [ex,L.block_card (by omega) b lt]

lemma down_card {v : Fin n} {i : ℕ} (hv : L.level v = i+1) (hi : i < L.h) :
    (L.down v).card = L.width i := by
  obtain ⟨k,a,b⟩ := L.blocks i hi
  have z := L.idx_lt v
  rw [hv,b] at z
  have hp : 0 < L.back i := Nat.pos_of_ne_zero (fun e => by simp [e] at z)
  have lt := (Nat.div_lt_iff_lt_mul hp).mpr z
  have ex : L.down v = L.block i (L.width i) (L.idx v / L.back i) := by
    ext w
    by_cases hw : L.level w = i
    · simp [link,hv,block,hw,hi.ne]
    · simp [link,hv,block,hw,Ne.symm hw]
  rw [ex,L.block_card (by omega) a lt]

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

end Layers

end EvoMoranAsymptotics
