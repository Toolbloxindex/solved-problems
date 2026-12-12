module

public import EvoMoranAsymptotics.Labels

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

variable {H : State n} {q δ K D : ℝ}

lemma dual_solution (hq : 1 < q) (hd : 0 < δ) (dp : 0 < D)
    (ht : ∀ v ∈ H, 1 ≤ D * theta G v) {t b w : Fin n → ℝ} (tp : 0 ≤ t)
    (bp : 0 ≤ b) (bc : ∀ v, b v ≤ q) (wh : ∀ v ∈ H, δ ≤ w v)
    (bo : ∀ v ∉ H, b v = 0)
    (eq : ∀ v, theta G v * (t v - w v) = b v * incoming G t v) :
    ∃ y : Fin n → ℝ, 0 ≤ y ∧ (∀ v, y v ≤ q * D / δ * t v) ∧ (∀ v ∉ H, y v = 0) ∧
      ∀ v, theta G v * y v = b v * (1 + incoming G y v) := by
  let c := q * D / δ
  have qp := zero_lt_one.trans hq
  have cp : 0 < c := by unfold c; positivity
  have θ (v) (hv : v ∈ H) : 0 < theta G v :=
    pos_of_mul_pos_right (zero_lt_one.trans_le (ht v hv)) dp.le
  let F := fun (x : Fin n → ℝ) v =>
    if v ∈ H then b v * (1 + incoming G x v) / theta G v else 0
  have mono : Monotone F := by
    intro x y he v
    unfold F
    split
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (incoming_mono G he v)) (bp v)) (theta_nonneg G _)
    · exact le_rfl
  have pos : 0 ≤ F 0 := by
    intro v
    unfold F
    split
    · exact div_nonneg (mul_nonneg (bp _) (add_nonneg zero_le_one
        (incoming_nonneg _ le_rfl _))) (theta_nonneg _ _)
    · exact le_rfl
  let z := fun v => c * t v
  have zp (v) : 0 ≤ z v := mul_nonneg cp.le (tp _)
  have bound : F z ≤ z := by
    intro v
    unfold F z
    split
    next hv =>
      rw [incoming_scale,div_le_iff₀ (θ v hv)]
      have a := mul_le_mul_of_nonneg_left (ht v hv) qp.le
      have u := mul_le_mul_of_nonneg_left (wh v hv) (mul_nonneg cp.le (θ v hv).le)
      have key : c * δ = q * D := div_mul_cancel₀ _ hd.ne'
      linarith only [a,u,bc v,congrArg (fun x => c * x) (eq v),
        congrArg (fun x => x * theta G v) key]
    · exact zp v
  obtain ⟨y,yp,yc,ye⟩ := box_fixed z zp F mono pos bound
  have off (v) (hv : v ∉ H) : y v = 0 := by simpa [F,hv] using congrFun ye.symm v
  refine ⟨y,yp,yc,off,fun v => ?_⟩
  by_cases hv : v ∈ H
  · have a := congrFun ye v
    simp only [F,ite_eq_left hv] at a
    rw [mul_comm,← (div_eq_iff (θ v hv).ne').mp a]
  · simp [bo v hv,off v hv]

theorem labels_exist (hq : 1 < q) (hd : 0 < δ) (hd' : δ ≤ 1) (hk : 1 ≤ K) (dp : 0 < D)
    (ht : ∀ v ∈ H, 1 ≤ D * theta G v) : Nonempty (LabelSystem G H q δ K D) := by
  obtain ⟨t,tp,tc,te⟩ := capped_solution G H hq (δ := δ) hk
  have off (v) (hv : v ∉ H) : t v = 0 := by rw [te,ite_eq_right hv]
  have on (v) (hv : v ∈ H) : 1 ≤ t v := by
    rw [te,ite_eq_left hv]
    exact le_min hk (le_max_left _ _)
  have pair (v) : ∃ b w : ℝ, 0 ≤ b ∧ b ≤ q ∧ 0 ≤ w ∧ w ≤ 1 ∧ b+w ≤ q+δ ∧
      theta G v * (t v-w) = b * incoming G t v ∧ (v ∈ H → δ ≤ w) ∧
      (v ∉ H → b = 0 ∧ w = 0) ∧ (v ∈ H → t v < K → q * incoming G t v ≤ theta G v * t v) := by
    by_cases hv : v ∈ H
    · have hp := pos_of_mul_pos_right (zero_lt_one.trans_le (ht v hv)) dp.le
      have e := te v
      rw [ite_eq_left hv] at e
      obtain ⟨b,w,bp,bc,wp,wc,g,r,d⟩ := split_capped hq hd hd' hp e hk
      exact ⟨b,w,bp,bc,hd.le.trans wp,wc,g,r,fun _ => wp,fun h => (h hv).elim,fun _ => d⟩
    · refine ⟨0,0,le_rfl,by linarith,le_rfl,zero_le_one,by linarith,by simp [off v hv],
        fun h => (hv h).elim,fun _ => ⟨rfl,rfl⟩,fun h => (hv h).elim⟩
  choose b w bp bc wp wc g eq wh bo drift using pair
  obtain ⟨y,yp,yc,yo,ye⟩ := dual_solution hq hd dp ht tp bp bc wh
    (fun v hv => (bo v hv).1) eq
  have qp := zero_lt_one.trans hq
  exact ⟨⟨t,b,w,y,tp,tc,on,off,bp,bc,wp,wc,g,yp,fun v =>
    (yc v).trans (mul_le_mul_of_nonneg_left (tc v) (by positivity)),yo,eq,ye,drift⟩⟩

lemma LabelSystem.mass (h : Valid G) (l : LabelSystem G H q δ K D) :
    ∑ v, l.t v / deg G v = ∑ v, l.w v * (1 + incoming G l.y v) / deg G v := by
  have theta_pos (v : Fin n) : 0 < theta G v := by
    have hz : (0:ℝ) < deg G v := h.deg_pos v
    unfold deg at hz
    obtain ⟨u,hu⟩ := (G.degree_pos_iff_exists_adj v).mp (by exact_mod_cast hz)
    exact sum_pos' (fun _ _ => arrow_nonneg _ _ _) ⟨u,mem_univ _,h.arrow_pos hu.symm⟩
  have id (v) : l.t v / deg G v = l.w v * (1 + incoming G l.y v) / deg G v +
      (incoming G l.t v * l.y v / deg G v - incoming G l.y v * l.t v / deg G v) := by
    have d := l.dual v
    have a := l.recurrence v
    have z := mul_left_cancel₀ (theta_pos v).ne'
      (show theta G v * ((l.t v - l.w v) * (1 + incoming G l.y v)) =
         theta G v * (incoming G l.t v * l.y v) by
           linarith only [congrArg (fun x => x * (1 + incoming G l.y v)) a,
             congrArg (fun x => x * incoming G l.t v) d])
    rw [← sub_div,← add_div]
    congr 1
    linarith
  simp_rw [id,sum_add_distrib,sum_sub_distrib,reversible G l.t l.y,sub_self,add_zero]

end EvoMoranAsymptotics
