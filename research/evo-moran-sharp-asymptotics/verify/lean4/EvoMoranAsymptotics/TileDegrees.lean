module

public import EvoMoranAsymptotics.Design

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Optimal.Design
variable {B : ℝ} {p : Design n r B} {L : Tiles n} (q : p.Realizes L)
namespace Realizes
include q

lemma units {v : Fin n} :
    (L.level v = 0 → (L.up v).card = 1) ∧ (L.level v = 1 → (L.down v).card = 1) := by
  obtain ⟨a,b⟩ := q.base
  have hh : 0 < L.h := by rw [q.height]; have := p.height; omega
  have hp := L.parts_pos _ hh
  have d {w : Fin n} (hw : L.level w = 0 ∨ L.level w = 1) :
      L.idx w % L.parts 0 = L.idx w := by
    have := L.idx_lt w
    apply Nat.mod_eq_of_lt
    rcases hw with e|e <;> simpa [e,a,b] using this
  constructor
  · intro hv
    have j := (L.up_card hv hh).1
    rw [b,Nat.div_self hp] at j
    apply le_antisymm _ j
    apply card_le_one.mpr
    intro x hx y hy
    have u := L.mem_up.mp hx
    have w := L.mem_up.mp hy
    simp only [Tiles.link,hv,hh.ne,zero_add,false_or] at u w
    apply L.coord_inj (u.1.trans w.1.symm)
    rw [← d (Or.inr u.1),← d (Or.inr w.1),← u.2,← w.2]
  · intro hv
    have j := (L.down_card hv hh).1
    rw [a,Nat.div_self hp] at j
    apply le_antisymm _ j
    apply card_le_one.mpr
    intro x hx y hy
    have u := L.mem_down.mp hx
    have w := L.mem_down.mp hy
    have ex : L.level x = 0 := by have := u.1; omega
    have ey : L.level y = 0 := by have := w.1; omega
    simp only [Tiles.link,ex,ey,hh.ne,false_or] at u w
    apply L.coord_inj (ex.trans ey.symm)
    rw [← d (Or.inl ex),← d (Or.inl ey),u.2,w.2]

lemma up_near {v : Fin n} {i : ℕ} (hv : L.level v = i) (hi : i ≤ p.h) :
    Near (margin p.h ^ 3) (L.up v).card (p.D i) := by
  have e := q.height
  rcases hi.eq_or_lt with g|g
  · subst g
    rw [L.bulk_degree (hv.trans e.symm),e,p.hub.1]
    exact (q.sizes _ le_rfl).widen p.epos (le_self_pow₀ p.ep (by decide))
  rw [← p.up i g]
  by_cases z : i = 0
  · subst z
    rw [(q.units.1 hv),p.leaves.2.1,div_self (p.kp 0 g).ne',Nat.cast_one]
    exact Near.refl (one_le_pow₀ p.ep) zero_lt_one
  obtain ⟨a,b⟩ := L.up_card hv (by omega)
  exact Near.counts p.h1 (L.parts_pos i (by omega)) a b (q.sizes _ (by omega)) (q.parts i g)
    ((p.scale i (by omega) g).trans (div_le_div_of_nonneg_right (p.step i g) (p.kp i g).le))

lemma down_near {v : Fin n} {i : ℕ} (hv : L.level v = i+1) (hi : i < p.h) :
    Near (margin p.h ^ 3) (L.down v).card (p.s i / p.k i) := by
  have e := q.height
  by_cases z : i = 0
  · subst i
    rw [(q.units.2 hv),p.leaves.1,div_self (p.kp 0 hi).ne',Nat.cast_one]
    exact Near.refl (one_le_pow₀ p.ep) zero_lt_one
  obtain ⟨a,b⟩ := L.down_card hv (by omega)
  exact Near.counts p.h1 (L.parts_pos i (by omega)) a b (q.sizes _ (by omega)) (q.parts i hi)
    (p.scale i (by omega) hi)

lemma deg_near {v : Fin n} {i : ℕ} (hv : L.level v = i) (hi : i ≤ p.h+1) :
    Near (margin p.h ^ 4) (deg L.graph v) (p.D i) := by
  have e := q.height
  rcases hi.eq_or_lt with g|g
  · subst g
    rw [deg,L.hub_degree (by omega),e,p.hub.2,← p.bulk]
    exact (q.sizes _ (by omega)).widen p.epos (le_self_pow₀ p.ep (by decide))
  have a := q.up_near hv (Nat.le_of_lt_succ g)
  rw [deg,L.degree,Nat.cast_add]
  have z := p.epos
  have b := a.widen (by positivity) (pow_le_pow_right₀ p.ep (by decide : 3 ≤ 4))
  refine ⟨a.pos,?_,b.lo.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity))⟩
  cases i with
  | zero => simpa [(L.ends v).1 hv] using b.hi
  | succ i =>
    have u : i < p.h := by omega
    have d := (q.down_near hv u).hi
    have c := mul_le_mul_of_nonneg_left (p.thin i u) (pow_nonneg z.le 3)
    have hp := p.hp
    rw [pow_succ, mul_assoc]
    have w : margin p.h * p.D (i+1) = p.D (i+1) + p.D (i+1) / p.h := by
      unfold margin
      ring
    rw [w,mul_add,← mul_div_assoc]
    apply add_le_add a.hi
    rw [le_div_iff₀ hp]
    linarith only [c,mul_le_mul_of_nonneg_right d hp.le]

lemma pressure_near (h : Valid L.graph) {S : State n} {x : ℝ} {i : ℕ}
    (hi : i ≤ p.h+1) (hs : ∀ w ∈ S, L.level w = i)
    (hc : Near (margin p.h ^ 3) S.card x) :
    Near (margin p.h ^ 7) (L.pressure S) (x / p.D i) := by
  let e := margin p.h
  have ep : 0 < e := p.epos
  have dp := p.degree i hi
  have a (w) (hw : w ∈ S) : p.D i / e^4 ≤ deg L.graph w ∧ deg L.graph w ≤ e^4 * p.D i := by
    have b := q.deg_near (hs w hw) hi
    exact ⟨(div_le_iff₀' (by positivity)).mpr b.lo,b.hi⟩
  obtain ⟨d,u⟩ := L.pressure_bounds h S (by positivity) a
  change Near (e^7) _ _
  refine ⟨div_pos hc.pos dp,u.trans ?_, le_trans ?_ (mul_le_mul_of_nonneg_left d
    (pow_nonneg ep.le 7))⟩
  · apply (div_le_div_of_nonneg_right hc.hi (by positivity : 0 ≤ p.D i / e^4)).trans
    change e^3*x / _ ≤ _
    exact le_of_eq (by field_simp)
  · apply (div_le_div_of_nonneg_right hc.lo dp.le).trans
    change e^3*(S.card:ℝ) / _ ≤ _
    exact le_of_eq (by field_simp)

end Realizes
end Optimal.Design

end EvoMoranAsymptotics
