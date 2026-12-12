module

public import EvoMoranAsymptotics.Auxiliary
public import EvoMoranAsymptotics.Replacement

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

variable {H : State n} {q δ K D : ℝ}

/-- The two recurrences needed for the label bound. t is a capped score, w
is its source term, and y is used to test the ancestral process. -/
structure LabelSystem (G : Graph n) (H : State n) (q δ K D : ℝ) where
  t : Fin n → ℝ
  b : Fin n → ℝ
  w : Fin n → ℝ
  y : Fin n → ℝ
  tpos : 0 ≤ t
  tcap : ∀ v, t v ≤ K
  ton : ∀ v ∈ H, 1 ≤ t v
  toff : ∀ v ∉ H, t v = 0
  bpos : 0 ≤ b
  bcap : ∀ v, b v ≤ q
  wpos : 0 ≤ w
  wcap : ∀ v, w v ≤ 1
  gap : ∀ v, b v + w v ≤ q + δ
  yPos : 0 ≤ y
  yMax : ∀ v, y v ≤ q * D / δ * K
  yOff : ∀ v ∉ H, y v = 0
  recurrence : ∀ v, theta G v * (t v - w v) = b v * incoming G t v
  dual : ∀ v, theta G v * y v = b v * (1 + incoming G y v)
  drift : ∀ v ∈ H, t v < K → q * incoming G t v ≤ theta G v * t v

lemma capped_solution (G : Graph n) (H : State n) (hq : 1 < q) (hk : 1 ≤ K) :
    ∃ t : Fin n → ℝ, 0 ≤ t ∧ (∀ v, t v ≤ K) ∧ ∀ v,
      t v = if v ∈ H then min K (max 1 (δ + q * incoming G t v / theta G v)) else 0 := by
  let F := fun (x : Fin n → ℝ) v =>
    if v ∈ H then min K (max 1 (δ + q * incoming G x v / theta G v)) else 0
  have kp := zero_le_one.trans hk
  have hm : Monotone F := by
    intro x y he v
    unfold F
    split
    · exact min_le_min le_rfl (max_le_max le_rfl (add_le_add le_rfl
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (incoming_mono G he v)
          (zero_lt_one.trans hq).le) (theta_nonneg G v))))
    · exact le_rfl
  have p : 0 ≤ F 0 := by
    intro v
    unfold F
    split
    · exact le_min kp (zero_le_one.trans (le_max_left _ _))
    · exact le_rfl
  have z : F (fun _ => K) ≤ (fun _ => K) := by
    intro v
    unfold F
    split
    · exact min_le_left _ _
    · exact kp
  obtain ⟨t,a,b,c⟩ := box_fixed _ (fun _ => kp) F hm p z
  exact ⟨t,a,b,fun v => congrFun c.symm v⟩

lemma split_capped (hq : 1 < q) (hd : 0 < δ) (hd' : δ ≤ 1)
    {x t θ : ℝ} (hp : 0 < θ) (ht : t = min K (max 1 (δ + q*x/θ))) (hk : 1 ≤ K) :
    ∃ b w : ℝ, 0 ≤ b ∧ b ≤ q ∧ δ ≤ w ∧ w ≤ 1 ∧ b + w ≤ q + δ ∧
      θ * (t-w) = b*x ∧ (t < K → q*x ≤ θ*t) := by
  have a : 1 ≤ t := (le_min hk (le_max_left _ _)).trans ht.ge
  have b : t < K → q*x ≤ θ*t := by
    intro e
    have d : δ + q*x/θ ≤ t := by
      rw [ht] at e ⊢
      exact le_min (lt_of_le_of_lt (le_max_right _ _)
        ((min_lt_iff.mp e).resolve_left (lt_irrefl _))).le (le_max_right _ _)
    linarith [(div_le_iff₀ hp).mp (show q*x/θ ≤ t by linarith)]
  rcases a.eq_or_lt with e|e
  · exact ⟨0,1,le_rfl,(zero_lt_one.trans hq).le,hd',le_rfl,by linarith,by rw [← e]; ring,b⟩
  have c : t ≤ δ + q*x/θ := by
    have u := ht.le.trans (min_le_right _ _)
    exact (le_max_iff.mp u).resolve_left e.not_ge
  have l := (le_div_iff₀ hp).mp (show t - δ ≤ q*x/θ by linarith)
  have xp : 0 < x := pos_of_mul_pos_right
    (lt_of_lt_of_le (mul_pos (by linarith) hp) l) (by linarith)
  refine ⟨θ * (t-δ) / x,δ,div_nonneg (mul_nonneg hp.le (by linarith)) xp.le,
    (div_le_iff₀ xp).mpr (by linarith),le_rfl,hd',?_,(div_mul_cancel₀ _ xp.ne').symm,b⟩
  exact add_le_add ((div_le_iff₀ xp).mpr (by linarith)) le_rfl

end EvoMoranAsymptotics
