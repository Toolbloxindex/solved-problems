import OMAStatements.S_mo_126796

namespace OMA.Mo126796
open OMA.S_mo_126796 GridWalk Finset
open scoped Matrix

lemma retreat_le (s : Point) (m : Move) : retreat s m ≤ s :=
  ⟨Nat.sub_le .., Nat.sub_le .., Nat.sub_le ..⟩

lemma height_le_of_le {t s : Point} (h : t ≤ s) : height t ≤ height s := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  unfold height
  omega

lemma height_retreat_lt {s : Point} (hs : interior s) (m : Move) :
    height (retreat s m) < height s := by
  rcases hs with ⟨h₁,h₂,h₃⟩
  cases m <;> simp only [retreat, step, height] <;> omega

lemma height_pos {s : Point} (hs : interior s) : 0 < height s := by
  have := hs.1
  unfold height
  omega

lemma value_boundary (p : Point → Move → ℝ) (b : Point → ℝ) (n : ℕ)
    (s : Point) (hs : ¬interior s) : value p b n s = b s := by
  cases n <;> simp [value, hs]

-- Once the recursion budget reaches the height, every further layer has the same value.
lemma value_stable (p : Point → Move → ℝ) (b : Point → ℝ) (n k : ℕ)
    (s : Point) (hn : height s ≤ n) (hk : height s ≤ k) :
    value p b n s = value p b k s := by
  induction n generalizing k s with
  | zero =>
    have hs : ¬interior s := fun hs => by have := height_pos hs; omega
    rw [value_boundary p b _ _ hs, value_boundary p b _ _ hs]
  | succ n ih =>
    by_cases hs : interior s
    · cases k with
      | zero => have := height_pos hs; omega
      | succ k =>
        simp only [value, if_pos hs]
        apply sum_congr rfl
        intro m _
        have hm := height_retreat_lt hs m
        rw [ih k _ (by omega) (by omega)]
    · rw [value_boundary p b _ _ hs, value_boundary p b _ _ hs]

lemma solution_spec (p : Point → Move → ℝ) (b : Point → ℝ) :
    IsSolution p b (solution p b) := by
  constructor
  · intro s hs
    exact value_boundary p b _ _ hs
  · intro s hs
    unfold solution
    have hh := height_pos hs
    cases he : height s with
    | zero => omega
    | succ n =>
      simp only [value, if_pos hs]
      apply sum_congr rfl
      intro m _
      have hm := height_retreat_lt hs m
      rw [value_stable p b n (height (retreat s m)) _ (by omega) le_rfl]

lemma value_eq_of_solution {p : Point → Move → ℝ} {b f : Point → ℝ}
    (hf : IsSolution p b f) (n : ℕ) (s : Point) (hn : height s ≤ n) :
    value p b n s = f s := by
  induction n generalizing s with
  | zero =>
    have hs : ¬interior s := fun hs => by have := height_pos hs; omega
    rw [value_boundary p b _ _ hs, hf.1 s hs]
  | succ n ih =>
    by_cases hs : interior s
    · rw [value, if_pos hs, hf.2 s hs]
      apply sum_congr rfl
      intro m _
      have hm := height_retreat_lt hs m
      rw [ih _ (by omega)]
    · rw [value_boundary p b _ _ hs, hf.1 s hs]

lemma solution_existsUnique (p : Point → Move → ℝ) (b : Point → ℝ) :
    ∃! f, IsSolution p b f := by
  refine ⟨solution p b, solution_spec p b, ?_⟩
  intro f hf
  funext s
  exact (value_eq_of_solution hf (height s) s le_rfl).symm

lemma sum_words_succ {n : ℕ} (g : (Fin (n+1) → Move) → ℝ) :
    ∑ w, g w = ∑ m : Move, ∑ v : Fin n → Move, g (Fin.cons m v) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Move))
      (fun mv => g (Fin.cons mv.1 mv.2)) g (fun _ => rfl), Fintype.sum_prod_type]

lemma value_words (p : Point → Move → ℝ) (b : Point → ℝ) (n : ℕ) (s : Point) :
    value p b n s = ∑ w : Fin n → Move, weight p n s w * b (endpoint n s w) := by
  classical
  induction n generalizing s with
  | zero => simp [value, weight, endpoint]
  | succ n ih =>
    rw [sum_words_succ]
    simp only [weight, endpoint, Fin.cons_zero, Fin.tail_cons, mul_assoc, ← mul_sum, ← ih]
    by_cases hs : interior s
    · simp [value, coefficient, next, hs]
    · simp [value, coefficient, next, hs, ite_mul, value_boundary p b n s hs]

-- Group the words by their absorbing endpoint.
lemma words_grouped (p : Point → Move → ℝ) (b : Point → ℝ) (s : Point) :
    (∑ z ∈ exits s, hit p s z * b z) =
      ∑ w : Fin (height s) → Move, weight p (height s) s w * b (endpoint (height s) s w) := by
  classical
  rw [exits]
  rw [← sum_fiberwise_of_maps_to (g := endpoint (height s) s)
      (fun w hw => mem_image_of_mem _ hw)]
  apply sum_congr rfl
  intro z hz
  simp only [hit, sum_mul, ite_mul, zero_mul, sum_filter]
  apply sum_congr rfl
  intro w _
  split_ifs with h
  · rw [h]
  · rfl

lemma endpoint_boundary (n : ℕ) (s : Point) (w : Fin n → Move)
    (hn : height s ≤ n) : ¬interior (endpoint n s w) := by
  induction n generalizing s with
  | zero =>
    intro hs
    have := height_pos hs
    change 0 < height s at this
    omega
  | succ n ih =>
    by_cases hs : interior s
    · have hlt := height_retreat_lt hs (w 0)
      simpa only [endpoint, next, if_pos hs] using ih (retreat s (w 0)) (Fin.tail w) (by omega)
    · have fixed : ∀ (k : ℕ) (v : Fin k → Move), endpoint k s v = s := by
        intro k
        induction k with
        | zero => intro v; rfl
        | succ k ih => intro v; simpa only [endpoint, next, if_neg hs] using ih (Fin.tail v)
      simpa only [fixed] using hs

lemma word_weight_nonneg (p : Point → Move → ℝ)
    (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m)
    (n : ℕ) (s : Point) (w : Fin n → Move) : 0 ≤ weight p n s w := by
  induction n generalizing s with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight]
    apply mul_nonneg _ (ih _ _)
    unfold coefficient
    split_ifs with hs hm
    · exact hp s hs _
    · norm_num
    · norm_num

lemma walk_probability (p : Point → Move → ℝ)
    (hp : ∀ s, interior s → ∀ m, 0 ≤ p s m)
    (hp₁ : ∀ s, interior s → ∑ m, p s m = 1) (s : Point) :
    (∀ z, 0 ≤ hit p s z) ∧ (∑ z ∈ exits s, hit p s z) = 1 ∧
    (∀ z ∈ exits s, ¬interior z) ∧
    ∀ b : Point → ℝ, (∀ z, ¬interior z → 0 ≤ b z ∧ b z ≤ 1) →
      0 ≤ solution p b s ∧ solution p b s ≤ 1 := by
  classical
  have hnonneg (z : Point) : 0 ≤ hit p s z := by
    apply sum_nonneg
    intro w _
    split_ifs
    · exact word_weight_nonneg p hp _ _ _
    · rfl
  have hmass : (∑ z ∈ exits s, hit p s z) = 1 := by
    have hconst : IsSolution p (fun _ => 1) (fun _ => 1) := by
      exact ⟨fun _ _ => rfl, fun t ht => by simpa using (hp₁ t ht).symm⟩
    have he := value_eq_of_solution hconst (height s) s le_rfl
    rw [value_words] at he
    have hg := words_grouped p (fun _ => 1) s
    rw [← hg] at he
    simpa only [mul_one] using he
  have hbd : ∀ z ∈ exits s, ¬interior z := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := mem_image.mp hz
    exact endpoint_boundary _ _ w le_rfl
  refine ⟨hnonneg, hmass, hbd, ?_⟩
  intro b hb
  rw [solution, value_words, ← words_grouped]
  constructor
  · exact sum_nonneg fun z hz => mul_nonneg (hnonneg z) (hb z (hbd z hz)).1
  · rw [← hmass]
    exact sum_le_sum fun z hz => mul_le_of_le_one_right (hnonneg z) (hb z (hbd z hz)).2


lemma cell_interior {top : Point} (u : GridMatrix.Cell top) : interior u.val := by
  obtain ⟨hl, _⟩ := mem_Icc.mp u.property
  obtain ⟨h₁,h₂,h₃⟩ := hl
  exact ⟨h₁,h₂,h₃⟩

lemma retreat_cell {top : Point} (u : GridMatrix.Cell top) (m : Move)
    (hi : interior (retreat u.val m)) : retreat u.val m ∈ Icc (1,1,1) top := by
  exact mem_Icc.mpr ⟨hi, le_trans (retreat_le _ _) (mem_Icc.mp u.property).2⟩

lemma transition_zero {top : Point} (p : Point → Move → ℝ)
    (u v : GridMatrix.Cell top) (h : ¬height v.val < height u.val) :
    GridMatrix.transition top p u v = 0 := by
  simp only [GridMatrix.transition, Matrix.of_apply]
  apply sum_eq_zero
  intro m _
  have hn : retreat u.val m ≠ v.val := by
    intro he
    have hh := height_retreat_lt (cell_interior u) m
    rw [he] at hh
    exact h hh
  simp [hn]

-- A nonzero matrix entry for an n-step transition requires a height drop of at least n.
lemma transition_pow_zero {top : Point} (p : Point → Move → ℝ) (n : ℕ)
    (u v : GridMatrix.Cell top) (h : height u.val < height v.val + n) :
    (GridMatrix.transition top p ^ n) u v = 0 := by
  induction n generalizing u with
  | zero =>
    have hne : u ≠ v := by
      intro he
      subst u
      omega
    simp [hne]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply sum_eq_zero
    intro t _
    by_cases ht : height t.val < height u.val
    · rw [ih t (by omega), mul_zero]
    · rw [transition_zero p u t ht, zero_mul]

lemma transition_nilpotent (top : Point) (p : Point → Move → ℝ) :
    IsNilpotent (GridMatrix.transition top p) := by
  refine ⟨height top + 1, ?_⟩
  ext u v
  rw [Matrix.zero_apply]
  apply transition_pow_zero p
  have hh := height_le_of_le (mem_Icc.mp u.property).2
  omega

lemma matrix_recurrence {p : Point → Move → ℝ} {b f : Point → ℝ}
    (hf : IsSolution p b f) (top : Point) :
    (fun u : GridMatrix.Cell top => f u.val) =
      (1 - GridMatrix.transition top p)⁻¹ *ᵥ GridMatrix.boundaryTerm top p b := by
  classical
  let A := GridMatrix.transition top p
  let x : GridMatrix.Cell top → ℝ := fun u => f u.val
  let B := GridMatrix.boundaryTerm top p b
  have hrec : x = A *ᵥ x + B := by
    funext u
    change f u.val = (A *ᵥ x) u + B u
    rw [hf.2 _ (cell_interior u)]
    simp only [A, x, B, Matrix.mulVec, dotProduct, GridMatrix.transition, Matrix.of_apply,
      sum_mul, ite_mul, zero_mul, GridMatrix.boundaryTerm]
    rw [sum_comm, ← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    by_cases hi : interior (retreat u.val m)
    · let v : GridMatrix.Cell top := ⟨retreat u.val m, retreat_cell u m hi⟩
      rw [if_pos hi, add_zero, sum_eq_single v]
      · simp [v]
      · intro t _ hne
        have hn : retreat u.val m ≠ t.val := fun he => hne (Subtype.ext he.symm)
        simp [hn]
      · simp
    · rw [if_neg hi, hf.1 _ hi]
      have hzero : (∑ t : GridMatrix.Cell top,
          if retreat u.val m = t.val then p u.val m * f t.val else 0) = 0 := by
        apply sum_eq_zero
        intro t _
        have hn : retreat u.val m ≠ t.val := fun he => hi (he.symm ▸ cell_interior t)
        simp [hn]
      rw [hzero, zero_add]
  have hAx : (1 - A) *ᵥ x = B := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm]
    exact hrec
  have hunit := (Matrix.isUnit_iff_isUnit_det (1-A)).mp
    (transition_nilpotent top p).isUnit_one_sub
  change x = (1 - A)⁻¹ *ᵥ B
  rw [← hAx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

lemma slope_zero (c a : ℝ) (h : ∀ n : ℕ, 0 ≤ c + a * n ∧ c + a * n ≤ 1) :
    a = 0 := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · obtain ⟨n, hn⟩ := exists_nat_gt (c / (-a))
    have hprod := (div_lt_iff₀ (neg_pos.mpr ha)).mp hn
    have := (h n).1
    nlinarith
  · exact ha
  · obtain ⟨n, hn⟩ := exists_nat_gt ((1-c) / a)
    have hprod := (div_lt_iff₀ ha).mp hn
    have := (h n).2
    nlinarith

lemma affine_constant (c : ℝ) (a : ℝ × ℝ × ℝ)
    (h : ∀ s, interior s → 0 ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ 1) :
    a = (0,0,0) := by
  rcases a with ⟨x,y,z⟩
  have hx : x = 0 := by
    apply slope_zero (c+x+y+z)
    intro n
    have hn := h (n+1,1,1) (by simp [GridWalk.interior])
    simp [GridAffine.affine, Nat.cast_add] at hn
    constructor <;> nlinarith [hn.1, hn.2]
  have hy : y = 0 := by
    apply slope_zero (c+x+y+z)
    intro n
    have hn := h (1,n+1,1) (by simp [GridWalk.interior])
    simp [GridAffine.affine, Nat.cast_add] at hn
    constructor <;> nlinarith [hn.1, hn.2]
  have hz : z = 0 := by
    apply slope_zero (c+x+y+z)
    intro n
    have hn := h (1,1,n+1) (by simp [GridWalk.interior])
    simp [GridAffine.affine, Nat.cast_add] at hn
    constructor <;> nlinarith [hn.1, hn.2]
  rw [hx,hy,hz]

lemma affine_axis (t n : ℕ) (hn : 0 < n) (hnt : n ≤ t) (a : ℝ) :
    ∃ lo hi : ℕ, (lo = 1 ∨ lo = t) ∧ (hi = 1 ∨ hi = t) ∧
      a * lo ≤ a * n ∧ a * n ≤ a * hi := by
  have h₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h₂ : (n : ℝ) ≤ (t : ℝ) := by exact_mod_cast hnt
  by_cases ha : 0 ≤ a
  · exact ⟨1,t,Or.inl rfl,Or.inr rfl,
      mul_le_mul_of_nonneg_left (by simpa using h₁) ha, mul_le_mul_of_nonneg_left h₂ ha⟩
  · exact ⟨t,1,Or.inr rfl,Or.inl rfl, mul_le_mul_of_nonpos_left h₂ (le_of_not_ge ha),
      mul_le_mul_of_nonpos_left (by simpa using h₁) (le_of_not_ge ha)⟩

lemma affine_corners (top : Point) (ht : interior top) (c : ℝ) (a : ℝ × ℝ × ℝ)
    (l h : ℝ) :
    (∀ s, GridAffine.inBox top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) ↔
    (∀ s, GridAffine.corner top s → l ≤ GridAffine.affine c a s ∧ GridAffine.affine c a s ≤ h) := by
  constructor
  · intro hb s hs
    apply hb
    rcases ht with ⟨htx,hty,htz⟩
    rcases hs with ⟨hx,hy,hz⟩
    exact ⟨⟨by rcases hx with hx|hx <;> omega, by rcases hy with hy|hy <;> omega,
        by rcases hz with hz|hz <;> omega⟩,
      by rcases hx with hx|hx <;> omega, by rcases hy with hy|hy <;> omega,
      by rcases hz with hz|hz <;> omega⟩
  · intro hc s hs
    rcases hs with ⟨⟨sx,sy,sz⟩,tx,ty,tz⟩
    obtain ⟨lx,hx,hlx,hhx,hax,hbx⟩ := affine_axis _ _ sx tx a.1
    obtain ⟨ly,hy,hly,hhy,hay,hby⟩ := affine_axis _ _ sy ty a.2.1
    obtain ⟨lz,hz,hlz,hhz,haz,hbz⟩ := affine_axis _ _ sz tz a.2.2
    have hlo := (hc (lx,ly,lz) ⟨hlx,hly,hlz⟩).1
    have hhi := (hc (hx,hy,hz) ⟨hhx,hhy,hhz⟩).2
    simp only [GridAffine.affine] at hlo hhi ⊢
    constructor <;> linarith

lemma polynomial_multinomial (p : Move → ℝ) (j : ℕ) (d : Point) :
    (GridGreen.stepPolynomial p ^ j).coeff d = ∑ k ∈ piAntidiag univ j,
      if GridGreen.displacement k = d then GridGreen.weight p k else 0 := by
  classical
  rw [GridGreen.stepPolynomial, sum_pow_eq_sum_piAntidiag, AddMonoidAlgebra.coeff_sum]
  simp only [Finsupp.finsetSum_apply]
  apply sum_congr rfl
  intro k _
  simp only [AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single,
    AddMonoidAlgebra.natCast_def, AddMonoidAlgebra.single_mul_single, zero_add,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, GridGreen.displacement, GridGreen.weight]
  exact if_congr Iff.rfl rfl rfl

-- A polynomial acts by shifting the input function by each displacement within the box.
noncomputable def greenAction (q : GridGreen.Polynomial) (g : Point → ℝ) (s : Point) : ℝ :=
  ∑ d ∈ Iic s, q.coeff d * g (s-d)

lemma greenAction_single (d : Point) (r : ℝ) (g : Point → ℝ) (s : Point) :
    greenAction (AddMonoidAlgebra.single d r) g s = if d ≤ s then r * g (s-d) else 0 := by
  classical
  simp only [greenAction, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    ite_mul, zero_mul, sum_ite_eq, mem_Iic]

lemma greenAction_add (q t : GridGreen.Polynomial) (g : Point → ℝ) (s : Point) :
    greenAction (q+t) g s = greenAction q g s + greenAction t g s := by
  simp only [greenAction, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, sum_add_distrib]

lemma greenAction_sum {ι : Type*} (S : Finset ι) (q : ι → GridGreen.Polynomial)
    (g : Point → ℝ) (s : Point) :
    greenAction (∑ i ∈ S, q i) g s = ∑ i ∈ S, greenAction (q i) g s := by
  simp only [greenAction, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, sum_mul]
  exact sum_comm

lemma polynomial_induction {P : GridGreen.Polynomial → Prop} (q : GridGreen.Polynomial)
    (h₀ : P 0) (hadd : ∀ q t, P q → P t → P (q+t))
    (hs : ∀ (d : Point) (r : ℝ), P (AddMonoidAlgebra.single d r)) : P q := by
  change P (AddMonoidAlgebra.ofCoeff q.coeff)
  refine Finsupp.induction_linear (motive := fun v => P (AddMonoidAlgebra.ofCoeff v))
    q.coeff ?_ ?_ ?_
  · simpa only [AddMonoidAlgebra.ofCoeff_zero] using h₀
  · intro f g hf hg
    rw [AddMonoidAlgebra.ofCoeff_add]
    exact hadd _ _ hf hg
  · intro d r
    simpa only [AddMonoidAlgebra.ofCoeff_single] using hs d r

lemma add_le_point {a d s : Point} : a + d ≤ s ↔ a ≤ s ∧ d ≤ s-a := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases d with ⟨d₁,d₂,d₃⟩
  rcases s with ⟨s₁,s₂,s₃⟩
  change (a₁+d₁ ≤ s₁ ∧ a₂+d₂ ≤ s₂ ∧ a₃+d₃ ≤ s₃) ↔
    (a₁ ≤ s₁ ∧ a₂ ≤ s₂ ∧ a₃ ≤ s₃) ∧ (d₁ ≤ s₁-a₁ ∧ d₂ ≤ s₂-a₂ ∧ d₃ ≤ s₃-a₃)
  omega

lemma sub_add_point (s a d : Point) : s - (a+d) = s-a-d := by
  rcases a with ⟨a₁,a₂,a₃⟩
  rcases d with ⟨d₁,d₂,d₃⟩
  rcases s with ⟨s₁,s₂,s₃⟩
  change (s₁-(a₁+d₁),s₂-(a₂+d₂),s₃-(a₃+d₃)) =
    (s₁-a₁-d₁,s₂-a₂-d₂,s₃-a₃-d₃)
  simp only [Nat.sub_sub]

lemma greenAction_shift (a : Point) (r : ℝ) (q : GridGreen.Polynomial)
    (g : Point → ℝ) (s : Point) :
    greenAction (AddMonoidAlgebra.single a r * q) g s =
      if a ≤ s then r * greenAction q g (s-a) else 0 := by
  classical
  refine polynomial_induction (P := fun q =>
    greenAction (AddMonoidAlgebra.single a r * q) g s =
      if a ≤ s then r * greenAction q g (s-a) else 0) q ?_ ?_ ?_
  · simp [greenAction, AddMonoidAlgebra.coeff_zero]
  · intro q t hq ht
    rw [mul_add, greenAction_add, hq, ht, greenAction_add]
    split_ifs <;> ring
  · intro d u
    rw [AddMonoidAlgebra.single_mul_single, greenAction_single, greenAction_single]
    by_cases ha : a ≤ s <;> by_cases hd : d ≤ s-a <;>
      simp [add_le_point, sub_add_point, ha, hd, mul_assoc]

lemma greenAction_one (g : Point → ℝ) (s : Point) :
    greenAction 1 g s = g s := by
  change greenAction (AddMonoidAlgebra.single 0 1) g s = g s
  rw [greenAction_single]
  simp

lemma greenAction_pow_succ (p : Move → ℝ) (j : ℕ) (g : Point → ℝ) (s : Point) :
    greenAction (GridGreen.stepPolynomial p ^ (j+1)) g s =
      ∑ m, if step m ≤ s then
        p m * greenAction (GridGreen.stepPolynomial p ^ j) g (s-step m) else 0 := by
  rw [pow_succ', GridGreen.stepPolynomial]
  simp only [sum_mul, greenAction_sum, greenAction_shift]

lemma step_le_interior {s : Point} (hs : interior s) (m : Move) : step m ≤ s := by
  rcases hs with ⟨h₁,h₂,h₃⟩
  cases m <;> exact ⟨by first | exact h₁ | exact Nat.zero_le _,
    by first | exact h₂ | exact Nat.zero_le _, by first | exact h₃ | exact Nat.zero_le _⟩

lemma height_step_sub_lt {s : Point} {m : Move} (hm : step m ≤ s) :
    height (s-step m) < height s := by
  obtain ⟨h₁,h₂,h₃⟩ := hm
  rcases s with ⟨x,y,z⟩
  cases m <;>
    simp only [step, height, Prod.fst_sub, Prod.snd_sub] at h₁ h₂ h₃ ⊢ <;> omega

-- Each shift lowers the height, so a budget greater than the height suffices.
lemma greenAction_iterate (p : Move → ℝ) (F g : Point → ℝ)
    (hF : ∀ s, F s = g s + ∑ m, if step m ≤ s then p m * F (s-step m) else 0)
    (n : ℕ) (s : Point) (hn : height s < n) :
    F s = ∑ j ∈ range n, greenAction (GridGreen.stepPolynomial p ^ j) g s := by
  classical
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [hF s, sum_range_succ', pow_zero, greenAction_one, add_comm _ (g s)]
    congr 1
    simp_rw [greenAction_pow_succ]
    rw [sum_comm]
    apply sum_congr rfl
    intro m _
    by_cases hm : step m ≤ s
    · simp only [if_pos hm, ← mul_sum]
      have hlt := height_step_sub_lt hm
      rw [← ih _ (by omega)]
    · simp [hm]

-- Extend the interior values by zero and collect every boundary contribution in lastStep.
lemma green_formula (p : Move → ℝ) (b f : Point → ℝ) (hf : IsSolution (fun _ => p) b f)
    (s : Point) (hs : interior s) :
    f s = ∑ d ∈ Iic s, GridGreen.green p d * GridGreen.lastStep p b (s-d) := by
  classical
  let F : Point → ℝ := fun t => if interior t then f t else 0
  let g := GridGreen.lastStep p b
  have hF (t : Point) : F t = g t +
      ∑ m, if step m ≤ t then p m * F (t-step m) else 0 := by
    by_cases ht : interior t
    · have hstep (m : Move) := step_le_interior ht m
      have he (m : Move) : t - step m = retreat t m := rfl
      simp only [F, g, GridGreen.lastStep, if_pos ht, if_pos (hstep _), he,
        ← sum_add_distrib]
      rw [hf.2 t ht]
      apply sum_congr rfl
      intro m _
      by_cases hr : interior (retreat t m)
      · simp [hr]
      · simp [hr, hf.1 _ hr]
    · simp only [F, g, GridGreen.lastStep, if_neg ht, zero_add]
      symm
      apply sum_eq_zero
      intro m _
      have hn : ¬interior (t-step m) := by
        intro hi
        apply ht
        have hle : t-step m ≤ t := retreat_le t m
        obtain ⟨h₁,h₂,h₃⟩ := hle
        obtain ⟨i₁,i₂,i₃⟩ := hi
        exact ⟨lt_of_lt_of_le i₁ h₁, lt_of_lt_of_le i₂ h₂, lt_of_lt_of_le i₃ h₃⟩
      simp [hn]
  have h := greenAction_iterate p F g hF (height s+1) s (by omega)
  simp only [F, if_pos hs, greenAction] at h
  rw [sum_comm] at h
  rw [h]
  apply sum_congr rfl
  intro d hd
  rw [GridGreen.green, sum_mul]
  symm
  apply sum_subset (range_mono (by have := height_le_of_le (mem_Iic.mp hd); omega))
  intro j hj hjd
  have hn : height d < j := by simp only [mem_range] at hjd; omega
  have hcoeff : (GridGreen.stepPolynomial p ^ j).coeff d = 0 := by
    rw [polynomial_multinomial]
    apply sum_eq_zero
    intro k hk
    have hne : GridGreen.displacement k ≠ d := by
      intro he
      have hsum : ∑ m, k m = j := by
        have hm := mem_piAntidiag.mp hk
        exact hm.1
      have hdisp : j ≤ height (GridGreen.displacement k) := by
        rw [← hsum]
        simp only [GridGreen.displacement, height, Prod.fst_sum, Prod.snd_sum,
          ← sum_add_distrib]
        apply sum_le_sum
        intro m _
        cases m <;> simp [step]
      rw [he] at hdisp
      omega
    simp [hne]
  simp [hcoeff]

end OMA.Mo126796

open OMA.S_mo_126796 GridWalk OMA.Mo126796

theorem OMA.solution : type_of% @OMA.S_mo_126796.main := by
  refine ⟨solution_existsUnique, ?_, walk_probability, green_formula, polynomial_multinomial,
    affine_constant, affine_corners⟩
  intro p b f hf s
  have he := value_eq_of_solution hf (height s) s le_rfl
  rw [value_words] at he
  exact ⟨he.symm, he.symm.trans (words_grouped p b s).symm, matrix_recurrence hf s⟩

