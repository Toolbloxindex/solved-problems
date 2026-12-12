module

public import EvoMoranAsymptotics.Schedule

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

open Real Filter
open Construction

lemma neutral_score (h : Valid G) :
    fixationProb G 1 = score G (fun _ => 1 / phi G univ) := by
  let W := phi G univ
  have := h.conn.nonempty
  have wp : 0 < W := sum_pos (fun i _ => one_div_pos.mpr (h.deg_pos i)) univ_nonempty
  symm
  apply value_unique h zero_lt_one
  refine ⟨by simp [score],?_,fun T _ => ?_⟩
  · have eq : score G (fun _ => 1 / W) univ = (1 / W) * W := by
      change ∑ v, (1 / W) / deg G v = (1 / W) * ∑ v, 1 / deg G v
      simp [mul_sum, div_eq_mul_inv]
    exact eq.trans (one_div_mul_cancel wp.ne')
  · rw [h.step_eq zero_lt_one, score_gen]
    simp [drift]

theorem neutral_rho (h : Valid G) : n * rho G 1 = 1 := by
  rw [scale_rho h, neutral_score h]
  have z := (fixation_spec h zero_lt_one).2.1
  rw [neutral_score h] at z
  simpa [score] using z

lemma mass_ge_one (h : Valid G) (hr : 1 < r) : 1 ≤ n * rho G r :=
  (neutral_rho h).ge.trans (mul_le_mul_of_nonneg_left (rho_mono h zero_lt_one hr.le) h.npos.le)

def available (n : ℕ) := (range (n+1)).filter fun i => 1 ≤ i ∧ start i ≤ n

/-- Use the deepest available block construction. The choice of coordinates
only fixes the names of vertices of the prescribed rows. -/
def universalGraph (n : ℕ) : Graph n :=
  if h : (available n).Nonempty then
    (fits_exists (h := (available n).max' h)
      (mem_filter.mp ((available n).max'_mem h)).2.2).choose
  else ⊤

lemma universal_fits (h : (available n).Nonempty) :
    Fits ((available n).max' h) n (universalGraph n) := by
  rw [universalGraph,dite_eq_left h]
  exact Exists.choose_spec _

theorem universal_connected (hn : 2 ≤ n) : (universalGraph n).Connected := by
  by_cases e : (available n).Nonempty
  · exact (fits_bound (universal_fits e) (mem_filter.mp ((available n).max'_mem e)).2.1 hn).1
  rw [universalGraph,dite_eq_right e]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  exact SimpleGraph.connected_top

lemma universal_estimate (hn : 2 ≤ n) (hr : 1 < r) {i : ℕ} (hi : i ∈ available n)
    (hri : r ≤ (i:ℝ)) :
    0 ≤ log (n * rho (universalGraph n) r) ∧
    (i:ℝ) * log (n * rho (universalGraph n) r) ≤ 4 * log n := by
  have e : (available n).Nonempty := ⟨_,hi⟩
  let k := (available n).max' e
  have a : 1 ≤ k := (mem_filter.mp ((available n).max'_mem e)).2.1
  have b : (i:ℝ) ≤ k := by exact_mod_cast le_max' _ _ hi
  obtain ⟨hg,B,hB,hpow,hcost⟩ := fits_bound (universal_fits e) a hn
  have h : Valid (universalGraph n) := ⟨hn,hg⟩
  have mp := mass_ge_one h hr
  have ne := log_nonneg mp
  have d : r ≤ (k:ℝ)+1 := by linarith
  have up := log_le_log (zero_lt_one.trans_le mp)
    ((mul_le_mul_of_nonneg_left (rho_mono h (zero_lt_one.trans hr) d) h.npos.le).trans hcost)
  have bp : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have dn := log_le_log (by positivity : 0 < (B:ℝ)^(k+2))
    (show (B:ℝ)^(k+2) ≤ n by exact_mod_cast hpow)
  rw [log_pow] at up dn
  push_cast at up dn
  have x := mul_le_mul_of_nonneg_left up (by positivity : (0:ℝ) ≤ k+2)
  refine ⟨ne,?_⟩
  linarith only [x,dn,ne,mul_le_mul_of_nonneg_right b ne]

theorem universal_suppression (hr : 1 < r) :
    Tendsto (fun n : ℕ => log (n * rho (universalGraph n) r) / log n) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨i,hi⟩ := exists_nat_gt (max r (4 / ε))
  have ir := (le_max_left r (4 / ε)).trans_lt hi
  have il := (le_max_right r (4 / ε)).trans_lt hi
  have ip := (zero_lt_one.trans hr).trans ir
  have iz : 0 < i := by exact_mod_cast ip
  filter_upwards [eventually_ge_atTop (2:ℕ), eventually_ge_atTop i, eventually_ge_atTop (start i)]
    with n hn hni hns
  have mem : i ∈ available n := mem_filter.mpr ⟨mem_range.mpr (by omega),iz,hns⟩
  obtain ⟨pos,bd⟩ := universal_estimate hn hr mem ir.le
  have ln := log_pos (by exact_mod_cast (show 1 < n from hn) : (1:ℝ) < n)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg pos ln.le),div_lt_iff₀ ln]
  apply lt_of_mul_lt_mul_left _ ip.le
  have z := mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp il) ln
  linarith

end EvoMoranAsymptotics
