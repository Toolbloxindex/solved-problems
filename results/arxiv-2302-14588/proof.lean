import OMAStatements.S_arxiv_2302_14588

open OMA.S_arxiv_2302_14588

private theorem korn_reflection_gap {n : ℕ} {M : NNReal} {f : Horizontal n → ℝ}
    (hf : LipschitzWith M f) (x y : Horizontal n) (a b lam : ℝ) (hb : f y < b) :
    (a - f x) / lam ≤ (M : ℝ) * dist x y + |(f x + (f x - a) / lam) - b| := by
  have hd : f x - f y ≤ (M : ℝ) * dist x y := by
    have h := hf.dist_le_mul x y
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans h
  have hv := neg_le_abs ((f x + (f x - a) / lam) - b)
  have hdiv : (f x - a) / lam = -((a - f x) / lam) := by
    rw [← neg_div, neg_sub]
  rw [hdiv] at hv ⊢
  linarith

private theorem korn_separation_bounds {n : ℕ} (x y : Horizontal n) (a b : ℝ) :
    dist x y ≤ separation x y a b ∧
      |a - b| ≤ separation x y a b ∧ separation x y a b ≤ dist x y + |a - b| := by
  unfold separation
  have hd : 0 ≤ dist x y := dist_nonneg
  have hv : 0 ≤ |a - b| := abs_nonneg _
  have hs : 0 ≤ dist x y ^ 2 + (a - b) ^ 2 := by positivity
  refine ⟨(Real.le_sqrt hd hs).2 ?_, (Real.le_sqrt hv hs).2 ?_,
    (Real.sqrt_le_left (add_nonneg hd hv)).2 ?_⟩
  · linarith only [sq_nonneg (a - b)]
  · rw [sq_abs]
    linarith only [sq_nonneg (dist x y)]
  · nlinarith only [sq_abs (a - b), mul_nonneg hd hv]

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro lam hlam M
  refine ⟨2 + (lam + 1) * ((M : ℝ) + 1), by positivity, ?_⟩
  intro n f hf x y a b ha hb
  let u := (a - f x) / lam
  let r := f x + (f x - a) / lam
  let D := separation x y r b
  change separation x y a b ≤ (2 + (lam + 1) * ((M : ℝ) + 1)) * D
  obtain ⟨hd, hv, _⟩ := korn_separation_bounds x y r b
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr ha.le) hlam.le
  have hfactor : 0 ≤ lam + 1 := by positivity
  have huD : u ≤ ((M : ℝ) + 1) * D := calc
    u ≤ (M : ℝ) * dist x y + |r - b| := korn_reflection_gap hf x y a b lam hb
    _ ≤ (M : ℝ) * D + D :=
      add_le_add (mul_le_mul_of_nonneg_left hd M.coe_nonneg) hv
    _ = _ := by ring
  have hr : a - r = (lam + 1) * u := by
    dsimp [r, u]
    field_simp [hlam.ne'] <;> ring
  have hab := abs_sub_le a r b
  rw [hr, abs_of_nonneg (mul_nonneg hfactor hu)] at hab
  calc
    separation x y a b ≤ dist x y + |a - b| := (korn_separation_bounds x y a b).2.2
    _ ≤ D + ((lam + 1) * (((M : ℝ) + 1) * D) + D) :=
      add_le_add hd (hab.trans (add_le_add (mul_le_mul_of_nonneg_left huD hfactor) hv))
    _ = _ := by ring
