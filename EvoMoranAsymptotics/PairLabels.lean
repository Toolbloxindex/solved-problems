module

public import EvoMoranAsymptotics.WalkBudget

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Rigidity
variable {q H U : ℝ}

def factorCost (r : ℝ) := (1+48*r)/((1-1/r)/2)
def goal (r q : ℝ) := 1 + 7*r/(r-q)

structure Label (G : Graph n) (q H U : ℝ) (t : Fin n → ℝ) : Prop where
  size : ∀ i, t i = 0 ∨ 1 ≤ t i
  cost : (∑ i, t i / deg G i) ≤ U
  drift : ∀ v, 0 < t v → q * incoming G t v ≤ theta G v * t v
  exc : error G t (H^32) ≤ 1 / H^3

lemma Label.nn {t : Fin n → ℝ} (l : Label G q H U t) : 0 ≤ t :=
  fun i => show 0 ≤ t i from by rcases l.size i with e|e <;> linarith

lemma label (h : Valid G) (hr : 1 < r) (hq : 1 < q) (hqr : q < r)
    (hh : 16 ≤ H) (rh : r ≤ H) (gh : goal r q ≤ log H)
    (hu : U ≤ H) (hz : factorCost r * (n * rho G r) ≤ U) :
    phi G univ ≤ U ∧ ∃ t, Label G q H U t := by
  let b := (1-1/r)/2
  have hp : 0 < H := by linarith
  have rp := zero_lt_one.trans hr
  have bp : 0 < b := half_pos (sub_pos.mpr ((div_lt_one rp).mpr hr))
  have a : 0 < 7*r/(r-q) := by have := sub_pos.mpr hqr; positivity
  unfold goal at gh
  let δ := 1 / log H
  let p := r - 7*r*δ
  obtain ⟨pq,pr,dp,du,hm,hs⟩ := Suppression.tuning hr hq hqr hp (by linarith) (by linarith)
  have pp : 1 < p := hq.trans_le pq
  have z := (mul_pos h.npos (rho_pos h rp)).le
  have low : (1-1/r) * phi G univ ≤ n*rho G r := (lower_drift_test h hr).2
  change (1+48*r)/b * _ ≤ _ at hz
  rw [div_mul_eq_mul_div,div_le_iff₀ bp] at hz
  have hc : labelCost G r p (b/2) ≤ U := by
    unfold labelCost
    rw [← le_sub_iff_add_le',div_le_iff₀ (half_pos bp)]
    unfold b at *
    linarith only [low,hz,mul_le_mul_of_nonneg_right pr z,z]
  have hw : phi G univ ≤ U :=
    (le_add_of_nonneg_right (show 0 ≤ 24*p*(n*rho G r)/(b/2) by
      have := zero_lt_one.trans pp; positivity)).trans hc
  have hmass : n * rho G r ≤ b * H := by
    linarith only [hz,mul_le_mul_of_nonneg_right hu bp.le,mul_nonneg rp.le z]
  obtain ⟨a₁,a₂,a₃,_,_⟩ := Suppression.powers hh
  obtain ⟨d,e⟩ := Suppression.cap_bounds hh (pr.trans rh) hm
  obtain ⟨f,g⟩ := Suppression.errors hh bp (phi_nonneg h univ) (hw.trans hu) (hc.trans hu) hmass
  obtain ⟨t,t₁,t₂,t₃,t₄⟩ := ancestral_labels h hr pp dp du hs a₁ a₂ a₃ a₂ d e f
  refine ⟨hw,t,t₁,t₂.trans hc,fun v hv => ?_,t₄.trans g⟩
  have tn : 0 ≤ t := fun i => show 0 ≤ t i from by rcases t₁ i with e|e <;> linarith
  exact (mul_le_mul_of_nonneg_right pq (show 0 ≤ incoming G t v from
    sum_nonneg fun i _ => mul_nonneg (arrow_nonneg _ _ _) (tn _))).trans (t₃ v hv)

def restrict (t u : Fin n → ℝ) (i : Fin n) := if 0 < u i then t i else 0

lemma restrict_le {t : Fin n → ℝ} (ht : 0 ≤ t) (u : Fin n → ℝ) : restrict t u ≤ t :=
  fun i => by unfold restrict; split; exact le_rfl; exact ht _

lemma reduced {t u : Fin n → ℝ} (l : Label G q H U t) (hq : 1 < q) :
    (∀ i, restrict t u i = 0 ∨ 1 ≤ restrict t u i) ∧
    ∀ v, 0 < restrict t u v → q * incoming G (restrict t u) v ≤ theta G v * restrict t u v := by
  constructor
  · intro i
    unfold restrict
    split
    · exact l.size i
    · exact Or.inl rfl
  · intro v hv
    have a := (restrict_le l.nn u) v
    have z := l.drift v (hv.trans_le a)
    have e : restrict t u v = t v := by
      unfold restrict at hv ⊢
      split at hv
      next a => rw [ite_eq_left a]
      next => exact (lt_irrefl _ hv).elim
    rw [e]
    exact (mul_le_mul_of_nonneg_left (incoming_mono G (restrict_le l.nn u) v)
      (zero_lt_one.trans hq).le).trans z

lemma union_error (h : Valid G) {t u : Fin n → ℝ} {Q V : ℝ}
    (l : Label G q H U t) (k : Label G Q H V u) :
    error G (restrict t u) (H^32) ≤ 2 / H^3 := by
  have sub : Path.exceptional G (restrict t u) (H^32) ⊆
      Path.exceptional G t (H^32) ∪ Path.exceptional G u (H^32) := by
    intro v hv
    obtain ⟨e,z⟩ := (mem_filter.mp hv).2
    by_cases w : 0 < u v
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,by simpa [restrict,w] using e,z⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,le_antisymm (not_lt.mp w) (k.nn v),z⟩)
  have nn (v : Fin n) : 0 ≤ theta G v / deg G v :=
    div_nonneg (theta_nonneg G _) (h.deg_pos _).le
  unfold error
  apply (sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => nn v)).trans
  have b := add_le_add l.exc k.exc
  unfold error at b
  rw [← sum_union_inter] at b
  exact (le_add_of_nonneg_right (sum_nonneg fun v _ => nn v)).trans
    (b.trans_eq (by ring))

end Rigidity

end EvoMoranAsymptotics
