module

public import EvoMoranAsymptotics.PathBudget

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

namespace Path

lemma deg_le_n (G : Graph n) (v : Fin n) : deg G v ≤ n := by
  unfold deg
  exact_mod_cast (show G.degree v ≤ n by simpa using (G.degree_lt_card_verts v).le)

lemma conduct_bound (h : Valid G) (v u : Fin n) : arrow G v u ≤ n * conduct G v u := by
  have p := mul_le_mul_of_nonneg_left (one_le_div (h.deg_pos u) |>.mpr
    (deg_le_n G u)) (arrow_nonneg G v u)
  rw [conduct,mul_left_comm,mul_one_div]
  simpa using p

lemma density (h : Valid G) (hs : (1 + phi G univ) * Sᶜ.card ≤ n / 2) :
    1/2 ≤ ∑ v ∈ S, ∑ u ∈ S, conduct G v u := by
  have a : ∑ v ∈ S, ∑ u, arrow G v u = (S.card : ℝ) := by simp [h.arrow_sum]
  have b : ∑ v ∈ S, ∑ u ∈ Sᶜ, arrow G v u ≤ (Sᶜ.card : ℝ) * phi G univ := by
    rw [sum_comm]
    apply le_trans (b := ∑ _u ∈ Sᶜ, phi G univ)
    · exact sum_le_sum fun u _ => le_trans (sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => arrow_nonneg _ _ _)) (theta_le_phi G u)
    · rw [sum_const,nsmul_eq_mul]
  have c := sum_le_sum (s := S) fun v _ => sum_le_sum (s := S) fun u _ => conduct_bound h v u
  simp only [← mul_sum] at c
  have z : (S.card : ℝ) + Sᶜ.card = n := by
    exact_mod_cast (show S.card + Sᶜ.card = n by simp [card_compl, Nat.add_sub_of_le
      (show S.card ≤ n by simpa using card_le_univ S)])
  have d : ∑ v ∈ S, ((∑ u ∈ S, arrow G v u) + ∑ u ∈ Sᶜ, arrow G v u) = S.card := by
    simp_rw [sum_add_sum_compl]
    exact a
  rw [sum_add_distrib] at d
  apply le_of_mul_le_mul_left _ h.npos
  linarith only [c,d,z,b,hs]

def bulk (G : Graph n) (t : Fin n → ℝ) (P : ℝ) :=
  univ.filter (fun v => (n:ℝ) / P ≤ deg G v ∧ 0 < t v)

lemma lost_bulk (h : Valid G) {t : Fin n → ℝ} (ht : 0 ≤ t) {L P : ℝ}
    (hp : 0 < P) (hl : L ≤ (n:ℝ)/P) :
    ((bulk G t P)ᶜ.card : ℝ) ≤
      n * (phi G univ / P + ∑ u ∈ exceptional G t L, theta G u / deg G u) := by
  let f v := if v ∈ exceptional G t L then theta G v / deg G v else 0
  have nn (v) : 0 ≤ f v := by
    unfold f
    split
    · exact div_nonneg (theta_nonneg _ _) (h.deg_pos _).le
    · exact le_rfl
  have bound (v) (hv : v ∈ (bulk G t P)ᶜ) :
      1 ≤ (n:ℝ) * (1 / deg G v / P + f v) := by
    rw [mul_add]
    by_cases hd : (n:ℝ) / P ≤ deg G v
    · have he : t v = 0 := le_antisymm (le_of_not_gt fun e =>
        (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,hd,e⟩)) (ht _)
      have a : v ∈ exceptional G t L :=
        mem_filter.mpr ⟨mem_univ _,he,hl.trans hd⟩
      rw [show f v = theta G v / deg G v by simp [f,a]]
      apply le_add_of_nonneg_of_le (by have := h.deg_pos v; positivity)
      have z := sum_le_sum (s := univ) (fun u _ => conduct_bound h v u)
      rw [h.arrow_sum,← mul_sum] at z
      simp_rw [conduct_symm G v] at z
      rwa [sum_conduct] at z
    · apply le_add_of_le_of_nonneg _ (mul_nonneg h.npos.le (nn _))
      have z := not_le.mp hd
      field_simp [h.deg_pos v] at z ⊢
      linarith
  have sum := sum_le_sum (s := (bulk G t P)ᶜ) bound
  rw [sum_const,nsmul_eq_mul,mul_one] at sum
  apply sum.trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ =>
    mul_nonneg h.npos.le (add_nonneg (div_nonneg (one_div_pos.mpr (h.deg_pos v)).le hp.le)
      (nn v)))).trans
  rw [← mul_sum,sum_add_distrib]
  unfold f phi score weight
  rw [← sum_filter,show univ.filter (fun v => v ∈ exceptional G t L) = exceptional G t L by
    ext; simp]
  simp only [div_eq_mul_inv,← sum_mul]
  exact le_rfl

end Path

end EvoMoranAsymptotics
