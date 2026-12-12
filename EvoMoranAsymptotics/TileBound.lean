module

public import EvoMoranAsymptotics.TileDegrees

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Optimal.Design
variable {B : ℝ} {p : Design n r B} {L : Tiles n}

lemma tile_balance {v : Fin n} {i : ℕ} (hv : L.level v = i+1) (t : ℕ → ℝ) :
    balance L.graph r (t ∘ L.level) v =
    1 / deg L.graph v * ((t (i+1) - r * t (i+2)) * L.pressure (L.up v) +
      (t (i+1) - r * t i) * L.pressure (L.down v)) := by
  let F := fun w => 1 / deg L.graph v * (1 / deg L.graph w) *
    (t (L.level v) - r * t (L.level w))
  have e : balance L.graph r (t ∘ L.level) v = ∑ w ∈ L.graph.neighborFinset v, F w := by
    have eq : L.graph.neighborFinset v = univ.filter (L.graph.Adj v) := by ext; simp
    rw [eq,sum_filter]
    unfold balance conduct arrow F
    exact sum_congr rfl fun w _ => by split <;> simp
  rw [e,L.partition,sum_union (L.separate v),mul_add]
  unfold Tiles.pressure
  simp only [mul_sum]
  congr 1
  · refine sum_congr rfl fun w hw => ?_
    have a := (L.mem_up.mp hw).1
    unfold F
    rw [a,hv]
    ring
  · refine sum_congr rfl fun w hw => ?_
    have a := (L.mem_down.mp hw).1
    unfold F
    rw [hv,show L.level w = i by omega]
    ring

namespace Realizes
variable (q : p.Realizes L)
include q

lemma balance_ok (h : Valid L.graph) (hr : 1 < r) (v) (hv : v ∉ L.row 0) :
    0 ≤ balance L.graph r (p.t ∘ L.level) v := by
  have hh := q.height
  have le := L.level_le v
  rw [Tiles.mem_row] at hv
  obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero hv
  rw [tile_balance e]
  apply mul_nonneg (one_div_pos.mpr (h.deg_pos v)).le
  have c := (sub_pos.mpr (p.grow i (by omega))).le
  by_cases z : i = p.h
  · rw [(L.ends v).2 (by omega),show L.pressure ∅ = 0 from sum_empty,mul_zero,zero_add]
    exact mul_nonneg c (sum_nonneg fun w _ => (one_div_pos.mpr (h.deg_pos w)).le)
  have hi : i < p.h := by omega
  have a := (q.pressure_near h (show i+2 ≤ p.h+1 by omega)
    (fun w hw => by have := (L.mem_up.mp hw).1; omega) (q.up_near e hi)).hi
  have b := (q.pressure_near h (show i ≤ p.h+1 by omega)
    (fun w hw => by have := (L.mem_down.mp hw).1; omega) (q.down_near e hi)).lo
  have d : 0 ≤ r*p.t (i+2) - p.t (i+1) := by
    have u := p.pos (i+1) (by omega)
    have w := p.grow (i+1) hi
    have f : p.t (i+1) < p.t (i+2) := (lt_mul_of_one_lt_left u hr).trans w
    exact sub_nonneg.mpr (f.le.trans (le_mul_of_one_le_left (u.trans f).le hr.le))
  have ep := p.epos
  apply nonneg_of_mul_nonneg_left _ (pow_pos ep 7)
  linarith only [mul_le_mul_of_nonneg_left a (mul_nonneg (pow_nonneg ep.le 7) d),
    mul_le_mul_of_nonneg_left b c,p.drift i hi]

lemma row_bound (h : Valid L.graph) {i : ℕ} (hi : i ≤ p.h+1) :
    ∑ v ∈ L.row i, p.t (L.level v) / deg L.graph v ≤ 32 * B := by
  let e := margin p.h
  have ep : 0 < e := p.epos
  have dp := p.degree i hi
  have tp := p.pos i hi
  apply le_trans (b := ∑ _v ∈ L.row i, e^4 * p.t i / p.D i)
  · refine sum_le_sum fun v hv => ?_
    have a := L.mem_row.mp hv
    rw [a,div_le_div_iff₀ (h.deg_pos v) dp]
    linarith only [mul_le_mul_of_nonneg_left (q.deg_near a hi).lo tp.le]
  rw [sum_const,nsmul_eq_mul,L.row_card (by rw [q.height]; exact hi)]
  apply (mul_le_mul_of_nonneg_right (q.sizes i hi).hi
    (by positivity : 0 ≤ e^4 * p.t i / p.D i)).trans
  rw [← mul_div_assoc,div_le_iff₀ dp]
  have z : e^5 ≤ 32 := (pow_le_pow_left₀ ep.le p.eu 5).trans (by norm_num)
  change e * p.s i * (e^4 * p.t i) ≤ _
  linarith only [mul_le_mul z (p.score i hi) (mul_pos (p.sp i hi) tp).le (by norm_num)]

end Realizes

theorem realize (p : Design n r B) (hn : 2 ≤ n) (hr : 1 < r) :
    ∃ G : Graph n, G.Connected ∧ n * rho G r ≤ ((p.h:ℝ)+2) * (32*B) := by
  obtain ⟨L,q⟩ := p.allocate
  have h : Valid L.graph := ⟨hn,L.connected⟩
  have hz : (L.row 0).Nonempty := card_pos.mp (by rw [L.row_card (by omega)]; exact L.pos _ (by omega))
  have hw (v) (hv : v ∈ L.row 0) : 1 ≤ (p.t ∘ L.level) v / deg L.graph v := by
    have e := L.mem_row.mp hv
    rw [Function.comp_apply,e,p.leaves.2.2,deg,L.degree,q.units.1 e,(L.ends v).1 e]
    norm_num
  have ht (v) : 0 ≤ (p.t ∘ L.level) v :=
    (p.pos _ (by rw [← q.height]; exact L.level_le v)).le
  refine ⟨L.graph,h.conn,(upper_drift_test h hr.le hz ht hw (q.balance_ok h hr)).2.2.trans ?_⟩
  rw [L.sum_rows,q.height]
  apply (sum_le_sum (s := range (p.h+2)) (fun i hi =>
    q.row_bound h (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
  simp

end Optimal.Design

end EvoMoranAsymptotics
