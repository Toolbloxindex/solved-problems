module

public import EvoMoranAsymptotics.Order

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real
namespace Rigidity

/-- Each positive part is flow out. Reversing an edge incurs the indicated
factor. A strictly positive reserve in the drift pays for the starting point. -/
structure Flow (G : Graph n) (t : Fin n → ℝ) (ε : ℝ) where
  b : Fin n → Fin n → ℝ
  g : Fin n → Fin n → ℝ
  bounds : ∀ v w, 0 ≤ b v w ∧ b v w ≤ conduct G v w
  gain : ∀ v w, 1 ≤ g v w
  drops : ∀ v w, 0 < b v w → t w < t v
  ends : ∀ v w, t w = 0 → g v w = 1
  reserve : ∀ v, 0 < t v →
    ε * (theta G v / deg G v) + ∑ w, b w v * g w v ≤ ∑ w, b v w

variable {t : Fin n → ℝ} {ε : ℝ}
def dir (G : Graph n) (s : Fin n → Fin n → ℝ) (v w : Fin n) :=
  conduct G v w * max 0 (1 - s v w)

def factor (t : Fin n → ℝ) (s : Fin n → Fin n → ℝ) (v w : Fin n) :=
  if s v w < 1 ∧ 0 < t w then (s w v - 1) / (1 - s v w) else 1

structure Rule (G : Graph n) (t : Fin n → ℝ) (ε : ℝ) where
  s : Fin n → Fin n → ℝ
  nn : ∀ v w, 0 ≤ s v w
  dec : ∀ v w, s v w < 1 → t w < t v
  sym : ∀ v w, s v w < 1 → 0 < t w → 2 ≤ s v w + s w v
  budget : ∀ v, 0 < t v → ε * (theta G v / deg G v) ≤
    ∑ w, conduct G v w * (1-s v w)

namespace Rule
variable (p : Rule G t ε)

lemma bd (v w) : 0 ≤ dir G p.s v w ∧ dir G p.s v w ≤ conduct G v w := by
  have a := conduct_nonneg G v w
  exact ⟨mul_nonneg a (le_max_left _ _),
    mul_le_of_le_one_right a (max_le zero_le_one (sub_le_self _ (p.nn _ _)))⟩

lemma forward (v w) (h : 0 < dir G p.s v w) : p.s v w < 1 := by
  by_contra! e
  rw [dir,max_eq_left (sub_nonpos.mpr e),mul_zero] at h
  exact (lt_irrefl _) h

lemma edge (v w) (hv : 0 < t v) :
    conduct G v w * (1 - p.s v w) + dir G p.s w v * factor t p.s w v ≤ dir G p.s v w := by
  by_cases e : p.s w v < 1
  · have a := p.bd v w
    have d := sub_pos.mpr e
    apply le_trans _ a.1
    rw [dir,max_eq_right d.le, factor,ite_eq_left ⟨e,hv⟩,conduct_symm G w v,
      mul_assoc,mul_div_cancel₀ _ d.ne']
    linarith
  rw [dir,max_eq_left (sub_nonpos.mpr (not_lt.mp e)),mul_zero,zero_mul,add_zero]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (conduct_nonneg _ _ _)

def flow : Flow G t ε where
  b := dir G p.s
  g := factor t p.s
  bounds := p.bd
  drops := fun v w h => p.dec v w (p.forward v w h)
  ends := fun _ _ e => by simp [factor,e]
  gain := fun v w => by
    unfold factor
    split
    next e =>
      rw [one_le_div (sub_pos.mpr e.1)]
      linarith [p.sym v w e.1 e.2]
    · exact le_rfl
  reserve := fun v hv => by
    have z := sum_le_sum (s := univ) (fun w _ => p.edge v w hv)
    rw [sum_add_distrib] at z
    exact (add_le_add (p.budget v hv) le_rfl).trans z

end Rule

lemma gamma_log {s z y : ℝ} (hs : 1 < s) (hz : 0 < z) (hu : z < 1)
    (hy : s^2 ≤ y*z) : profile s 0 ≤ log ((y-1)/(1-z)) := by
  have sp := zero_lt_one.trans hs
  have ha : s < s/z := (lt_div_iff₀ hz).mpr (mul_lt_of_lt_one_right sp hu)
  have f := profile_min hs (Set.left_mem_Ico.mpr zero_lt_one) ha
  rw [fee_gamma hs ha,zero_mul,sub_zero,one_mul,zero_add] at f
  apply f.trans
  apply log_le_log (sp.trans_le (gamma_lower hs ha))
  rw [Gamma,div_div_cancel₀ sp.ne']
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hu.le)
  rw [sub_le_sub_iff_right,← mul_div_assoc,div_le_iff₀ hz,← sq]
  exact hy

end Rigidity

end EvoMoranAsymptotics
