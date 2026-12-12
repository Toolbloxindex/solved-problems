module

public import EvoMoranAsymptotics.TimeBound

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Amplifier
variable {X Y : Type} [Fintype X] [Fintype Y] {m b : ℕ}
open Real
variable {a K : ℝ}

lemma choose_speed (hr : 1 < r) : ∃ a : ℝ, 1 ≤ a ∧ 0 < speed r a := by
  let a := 1+4/(r-1)
  have p := sub_pos.mpr hr
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ap := zero_lt_one.trans_le ha
  have e : (r-1)*a ≥ 4 := by
    unfold a
    rw [mul_add,mul_one,mul_div_cancel₀ _ p.ne']
    linarith
  refine ⟨a,ha,?_⟩
  rw [speed,sub_pos,← mul_div_assoc,div_lt_div_iff₀ ap (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right e ap.le,ha]

lemma log_mass (h : Valid G) (ha : 1 ≤ a) : log (1 + phi G univ / a) ≤ 2 * log n := by
  have e : phi G univ ≤ n := by
    apply le_trans (b := ∑ _v : Fin n, (1:ℝ))
    · unfold phi score weight
      exact sum_le_sum fun v _ => recip_unit h v
    simp
  have w := phi_nonneg h univ
  have np : (2:ℝ) ≤ n := by exact_mod_cast h.size
  have z := div_le_self w ha
  have ap := zero_lt_one.trans_le ha
  have u := log_le_log (by positivity : 0 < 1 + phi G univ/a)
    (show 1 + phi G univ / a ≤ (n:ℝ)^2 by nlinarith)
  rw [log_pow] at u
  norm_num at u
  exact u

lemma mean_bound (h : Valid G) (hr : 1 < r) (ha : 1 ≤ a) (hz : 0 < speed r a)
    (hk : 0 < K) (hc : GoodCuts G K) :
    absTime G r ≤ (4*a*r/speed r a)*K*n*log n := by
  have ap := zero_lt_one.trans_le ha
  have rp := zero_lt_one.trans hr
  have np := h.npos
  let C := (4*a*r/speed r a)*K*n*log n
  have u (v : Fin n) : absorption G r {v} ≤ C := by
    apply (absorption_cut_bound h hr ha hz hk hc _).trans
    apply (mul_le_mul_of_nonneg_left (log_mass h ha)
      (by positivity : 0 ≤ 2*a*K*r*n/speed r a)).trans
    unfold C
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ np
  rw [absTime,scale_mean h]
  apply (sum_le_sum (s := univ) (fun v _ => u v)).trans
  simp [C]

/-- Joint bounds for graphs with low extinction and the required capacity. -/
theorem time_pair (hr : 1 < r) {E K : ℝ} (he : 0 < E) (hk : 0 < K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {n b : ℕ} {G : Graph n},
      Valid G → 16 ≤ n → 0 < b → 2*E ≤ b →
      extinction G r ≤ E/b → GoodCuts G (K*b^2) →
      let L := (n:ℝ)*b^2*log n
      (c/b ≤ extinction G r ∧ extinction G r ≤ C/b) ∧
        (c*L ≤ absTime G r ∧ absTime G r ≤ C*L) ∧
        (c*L ≤ fixTime G r ∧ fixTime G r ≤ C*L) := by
  obtain ⟨a,ha,hz⟩ := choose_speed hr
  have rp := zero_lt_one.trans hr
  have ap := zero_lt_one.trans_le ha
  have sp : 0 < slowConstant r := by unfold slowConstant; positivity
  let A := (1/2)/(2*r*slowConstant r)
  let U := (4*a*r/speed r a)*K
  have p : 0 < A := by unfold A; positivity
  have q : 0 < U := by unfold U; positivity
  refine ⟨min (A/E^2) √(A/U), max E (2*U),lt_min (by positivity) (by positivity),
    he.trans_le (le_max_left _ _),?_⟩
  intro n b G h hn hb hb' hε hcut L
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have np := h.npos
  have nn : (16:ℝ) ≤ n := by exact_mod_cast hn
  have ln := log_pos (show (1:ℝ) < n by linarith)
  have ep := extinction_pos h rp
  have lp : 0 < L := by unfold L; positivity
  have half : (1:ℝ)/2 ≤ rho G r := by
    have := hε.trans (show E/b ≤ 1/2 from (div_le_iff₀ bp).mpr (by linarith))
    unfold extinction at this
    linarith
  obtain ⟨fl,al⟩ := amplifier_lower h hr (by norm_num : (0:ℝ) < 1/2) half (by linarith)
  have au : absTime G r ≤ U*L := by
    apply (mean_bound h hr ha hz (by positivity) hcut).trans
    unfold U L
    exact le_of_eq (by ring)
  have ext : √(A/U) ≤ extinction G r * b := by
    apply (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [div_le_iff₀ q]
    apply le_of_mul_le_mul_right _ (mul_pos np ln)
    change A * _ ≤ _ at al
    have z := al.trans au
    unfold L at z
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at z
    linarith only [z]
  have low : A/E^2 * L ≤ A * (n * log n / extinction G r ^ 2) := by
    have z := pow_le_pow_left₀ (mul_pos ep bp).le ((le_div_iff₀ bp).mp hε) 2
    unfold L
    field_simp
    linarith only [z]
  have lower := (mul_le_mul_of_nonneg_right (min_le_left (A/E^2) √(A/U)) lp.le).trans low
  have lowerF : A * (n * log n / extinction G r ^ 2) ≤ fixTime G r := by
    apply le_trans _ fl
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by norm_num : (1:ℝ)/2 ≤ 1) (by positivity)) (by positivity)
  have fp := (show 0 ≤ A * (n * log n / extinction G r ^ 2) by positivity).trans lowerF
  have z := ((mul_le_mul_of_nonneg_right half fp).trans (time_comparison h rp)).trans au
  have u := mul_le_mul_of_nonneg_right (le_max_right E (2*U)) lp.le
  exact ⟨⟨(div_le_iff₀ bp).mpr ((min_le_right _ _).trans ext),
    hε.trans (div_le_div_of_nonneg_right (le_max_left _ _) bp.le)⟩,
    ⟨lower.trans al,by linarith only [au,u,mul_pos q lp]⟩,
    ⟨lower.trans lowerF,by linarith only [z,u]⟩⟩
end Amplifier

end EvoMoranAsymptotics
