module

public import ChromaticZeros.LargeField

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

open Finset BigOperators
open scoped Classical

lemma projDir_ofReal_mul (φ : ℝ) (c : ℝ) (w : ℂ) :
    projDir φ ((c : ℂ) * w) = c * projDir φ w := by
  simp only [projDir_eq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  ring

lemma projDir_sum {ι : Type*} (φ : ℝ) (s : Finset ι) (f : ι → ℂ) :
    projDir φ (∑ i ∈ s, f i) = ∑ i ∈ s, projDir φ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [projDir_zero]
  | insert i s' hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, projDir_add, ih]

/-! ## Normalized pair curvature `W_{ij}(A)` (Section 4, eq:Wij) -/

section PairCurvature

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Normalized pair curvature `W_{ij}(A) = (scale / q)^2 * Q_{S - i - j}(A ∨ N_i ∨ N_j) / (R(S, i) * R(S - i, j))`. -/
noncomputable def pairCurv (G : SimpleGraph V) (p : V → V → ℝ) (q : ℂ) (scale : ℝ)
    (S : Finset V) (i j : V) (A : V → ℝ) : ℂ :=
  ((scale : ℂ) ^ 2 / q ^ 2) *
    fieldQ G p q ((S.erase i).erase j) (fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j)) /
    (delRatio G p q S i * delRatio G p q (S.erase i) j)

lemma pairCurv_eq_div_Z {G : SimpleGraph V} {p : V → V → ℝ}
    {q : ℂ} (hq : q ≠ 0) (scale : ℝ) {S : Finset V} {i j : V}
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZi : fieldZ G p q (S.erase i) 0 ≠ 0)
    (hZij : fieldZ G p q ((S.erase i).erase j) 0 ≠ 0)
    (A : V → ℝ) :
    ((scale : ℂ) ^ 2) *
      fieldZ G p q ((S.erase i).erase j) (fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j)) /
      fieldZ G p q S 0 =
    pairCurv G p q scale S i j A := by
  unfold pairCurv fieldQ delRatio
  have h1 : q * fieldZ G p q (S.erase i) 0 ≠ 0 := mul_ne_zero hq hZi
  have h2 : q * fieldZ G p q ((S.erase i).erase j) 0 ≠ 0 := mul_ne_zero hq hZij
  field_simp [hq, hZ, hZi, hZij, h1, h2]

end PairCurvature

/-! ## Elementary 1D piecewise-linear second-derivative integration (no Bochner integrals) -/

section PiecewiseSecondOrder

/-- Exact first antiderivative knots `D_knot` of the piecewise-linear function with
    endpoint values `L j, R j` on `[j / n, (j + 1) / n]`. -/
noncomputable def pwlD (n : ℕ) (L R : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => pwlD n L R j + (L j + R j) / (2 * (n : ℝ))

/-- Exact second antiderivative knots `J_knot` of the piecewise-linear function with
    endpoint values `L j, R j` on `[j / n, (j + 1) / n]`. -/
noncomputable def pwlJ (n : ℕ) (L R : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => pwlJ n L R j + pwlD n L R j / (n : ℝ) + (2 * L j + R j) / (6 * (n : ℝ) ^ 2)

/-- First antiderivative on cell `j`: `s ∈ [j / n, (j + 1) / n]`. -/
noncomputable def pwlDCell (n : ℕ) (L R : ℕ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  let u := s - (j : ℝ) / (n : ℝ)
  pwlD n L R j + L j * u + ((n : ℝ) / 2) * (R j - L j) * u ^ 2

/-- Second antiderivative on cell `j`: `s ∈ [j / n, (j + 1) / n]`. -/
noncomputable def pwlJCell (n : ℕ) (L R : ℕ → ℝ) (j : ℕ) (s : ℝ) : ℝ :=
  let u := s - (j : ℝ) / (n : ℝ)
  pwlJ n L R j + pwlD n L R j * u + (L j / 2) * u ^ 2 + ((n : ℝ) / 6) * (R j - L j) * u ^ 3

lemma pwlDCell_left (n : ℕ) (L R : ℕ → ℝ) (j : ℕ) :
    pwlDCell n L R j ((j : ℝ) / (n : ℝ)) = pwlD n L R j := by
  simp [pwlDCell]

lemma pwlDCell_right {n : ℕ} (hn : (n : ℝ) ≠ 0) (L R : ℕ → ℝ) (j : ℕ) :
    pwlDCell n L R j (((j + 1 : ℕ) : ℝ) / (n : ℝ)) = pwlD n L R (j + 1) := by
  simp only [pwlDCell, pwlD]
  have hu : ((j + 1 : ℕ) : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
    push_cast; field_simp [hn]; ring
  rw [hu]
  field_simp [hn]
  ring

lemma pwlJCell_left (n : ℕ) (L R : ℕ → ℝ) (j : ℕ) :
    pwlJCell n L R j ((j : ℝ) / (n : ℝ)) = pwlJ n L R j := by
  simp [pwlJCell]

lemma pwlJCell_right {n : ℕ} (hn : (n : ℝ) ≠ 0) (L R : ℕ → ℝ) (j : ℕ) :
    pwlJCell n L R j (((j + 1 : ℕ) : ℝ) / (n : ℝ)) = pwlJ n L R (j + 1) := by
  simp only [pwlJCell, pwlJ]
  have hu : ((j + 1 : ℕ) : ℝ) / (n : ℝ) - (j : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
    push_cast; field_simp [hn]; ring
  rw [hu]
  field_simp [hn]
  ring

lemma hasDerivAt_pwlDCell {n : ℕ} (hn : (n : ℝ) ≠ 0) (L R : ℕ → ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (pwlDCell n L R j) (L j + (R j - L j) * ((n : ℝ) * s - (j : ℝ))) s := by
  unfold pwlDCell
  have h1 : HasDerivAt (fun t : ℝ => t - (j : ℝ) / (n : ℝ)) 1 s := by
    simpa using (hasDerivAt_id s).sub_const ((j : ℝ) / (n : ℝ))
  have h2 : HasDerivAt (fun t : ℝ => L j * (t - (j : ℝ) / (n : ℝ))) (L j) s := by
    simpa using h1.const_mul (L j)
  have h3 : HasDerivAt (fun t : ℝ => ((n : ℝ) / 2) * (R j - L j) * (t - (j : ℝ) / (n : ℝ)) ^ 2)
      (((n : ℝ) / 2) * (R j - L j) * (2 * (s - (j : ℝ) / (n : ℝ)))) s := by
    have hsq : HasDerivAt (fun t : ℝ => (t - (j : ℝ) / (n : ℝ)) ^ 2)
        (2 * (s - (j : ℝ) / (n : ℝ))) s := by
      have hm := h1.fun_mul h1
      have hfn : (fun t : ℝ => (t - (j : ℝ) / (n : ℝ)) * (t - (j : ℝ) / (n : ℝ))) =
          (fun t : ℝ => (t - (j : ℝ) / (n : ℝ)) ^ 2) := by funext t; ring
      rw [hfn] at hm
      convert hm using 1; ring
    exact hsq.const_mul (((n : ℝ) / 2) * (R j - L j))
  have htot := ((hasDerivAt_const s (pwlD n L R j)).fun_add h2).fun_add h3
  convert htot using 1
  field_simp [hn]; ring

lemma hasDerivAt_pwlJCell (n : ℕ) (L R : ℕ → ℝ) (j : ℕ) (s : ℝ) :
    HasDerivAt (pwlJCell n L R j) (pwlDCell n L R j s) s := by
  unfold pwlJCell pwlDCell
  have h1 : HasDerivAt (fun t : ℝ => t - (j : ℝ) / (n : ℝ)) 1 s := by
    simpa using (hasDerivAt_id s).sub_const ((j : ℝ) / (n : ℝ))
  have h2 : HasDerivAt (fun t : ℝ => pwlD n L R j * (t - (j : ℝ) / (n : ℝ))) (pwlD n L R j) s := by
    simpa using h1.const_mul (pwlD n L R j)
  have hsq : HasDerivAt (fun t : ℝ => (t - (j : ℝ) / (n : ℝ)) ^ 2)
      (2 * (s - (j : ℝ) / (n : ℝ))) s := by
    have hm := h1.fun_mul h1
    have hfn : (fun t : ℝ => (t - (j : ℝ) / (n : ℝ)) * (t - (j : ℝ) / (n : ℝ))) =
        (fun t : ℝ => (t - (j : ℝ) / (n : ℝ)) ^ 2) := by funext t; ring
    rw [hfn] at hm
    convert hm using 1; ring
  have h3 : HasDerivAt (fun t : ℝ => (L j / 2) * (t - (j : ℝ) / (n : ℝ)) ^ 2)
      ((L j / 2) * (2 * (s - (j : ℝ) / (n : ℝ)))) s :=
    hsq.const_mul (L j / 2)
  have h4 : HasDerivAt (fun t : ℝ => ((n : ℝ) / 6) * (R j - L j) * (t - (j : ℝ) / (n : ℝ)) ^ 3)
      (((n : ℝ) / 6) * (R j - L j) * (3 * (s - (j : ℝ) / (n : ℝ)) ^ 2)) s := by
    have hcb : HasDerivAt (fun t : ℝ => (t - (j : ℝ) / (n : ℝ)) ^ 3)
        (3 * (s - (j : ℝ) / (n : ℝ)) ^ 2) s := by
      have hm := hsq.fun_mul h1
      have hfn : (fun t : ℝ => (t - (j : ℝ) / (n : ℝ)) ^ 2 * (t - (j : ℝ) / (n : ℝ))) =
          (fun t : ℝ => (t - (j : ℝ) / (n : ℝ)) ^ 3) := by funext t; ring
      rw [hfn] at hm
      convert hm using 1; ring
    exact hcb.const_mul (((n : ℝ) / 6) * (R j - L j))
  have htot := (((hasDerivAt_const s (pwlJ n L R j)).fun_add h2).fun_add h3).fun_add h4
  convert htot using 1
  ring

/-- 1D real comparison: if `f(a) ≤ g(a)` and `f'(s) ≤ g'(s)` on `[a, b]`, then `f(s) ≤ g(s)` on `[a, b]`. -/
lemma le_of_hasDerivAt_le_Icc {f f' g g' : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ s ∈ Set.Icc a b, HasDerivAt f (f' s) s)
    (hg : ∀ s ∈ Set.Icc a b, HasDerivAt g (g' s) s)
    (h0 : f a ≤ g a)
    (hle : ∀ s ∈ Set.Icc a b, f' s ≤ g' s) :
    ∀ s ∈ Set.Icc a b, f s ≤ g s := by
  intro s hs
  let h : ℝ → ℝ := fun t => g t - f t
  have hcont : ContinuousOn h (Set.Icc a b) := fun t ht =>
    ((hg t ht).continuousAt.sub (hf t ht).continuousAt).continuousWithinAt
  have hdiff : DifferentiableOn ℝ h (interior (Set.Icc a b)) := fun t ht =>
    ((hg t (interior_subset ht)).sub (hf t (interior_subset ht))).differentiableAt.differentiableWithinAt
  have hnn : ∀ t ∈ interior (Set.Icc a b), 0 ≤ deriv h t := by
    intro t ht
    have hd : HasDerivAt h (g' t - f' t) t :=
      (hg t (interior_subset ht)).sub (hf t (interior_subset ht))
    rw [hd.deriv]
    linarith [hle t (interior_subset ht)]
  have hmono : MonotoneOn h (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff hnn
  have hle_as : h a ≤ h s := hmono ⟨le_refl a, hs.1.trans hs.2⟩ hs hs.1
  dsimp [h] at hle_as
  linarith

/-- Twice-integrated upper bound along cells `[j/n, (j+1)/n]` (`0 ≤ j < E`). -/
lemma second_order_pwl_upper {n E : ℕ} (hn : 0 < n) {L R : ℕ → ℝ}
    {φ φ' φ'' : ℝ → ℝ} {c0 f0 μ : ℝ} (_hμ : 0 ≤ μ)
    (h0 : φ 0 ≤ c0) (hd0 : φ' 0 ≤ f0)
    (hφ : ∀ s ∈ Set.Icc (0 : ℝ) ((E : ℝ) / (n : ℝ)), HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ Set.Icc (0 : ℝ) ((E : ℝ) / (n : ℝ)), HasDerivAt φ' (φ'' s) s)
    (hcurv : ∀ j < E, ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)),
      φ'' s ≤ μ * (L j + (R j - L j) * ((n : ℝ) * s - (j : ℝ)))) :
    ∀ j ≤ E,
      φ' ((j : ℝ) / (n : ℝ)) ≤ f0 + μ * pwlD n L R j ∧
      φ ((j : ℝ) / (n : ℝ)) ≤ c0 + ((j : ℝ) / (n : ℝ)) * f0 + μ * pwlJ n L R j ∧
      (j < E → ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)),
        φ s ≤ c0 + s * f0 + μ * pwlJCell n L R j s) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- First prove the knot bounds by induction on `j ≤ E`, then deduce cell bounds.
  have hknots : ∀ j ≤ E,
      φ' ((j : ℝ) / (n : ℝ)) ≤ f0 + μ * pwlD n L R j ∧
      φ ((j : ℝ) / (n : ℝ)) ≤ c0 + ((j : ℝ) / (n : ℝ)) * f0 + μ * pwlJ n L R j := by
    intro j hj
    induction j with
    | zero =>
      simp [pwlD, pwlJ, h0, hd0]
    | succ k ih =>
      have hk : k < E := Nat.lt_of_succ_le hj
      obtain ⟨ihD, ihJ⟩ := ih hk.le
      have hsub : Set.Icc ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ⊆
          Set.Icc (0 : ℝ) ((E : ℝ) / (n : ℝ)) := by
        intro s hs
        refine ⟨le_trans (div_nonneg (Nat.cast_nonneg k) hnR.le) hs.1,
                hs.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hj) hnR.le)⟩
      have hcellD : ∀ s ∈ Set.Icc ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ)),
          φ' s ≤ f0 + μ * pwlDCell n L R k s := by
        refine le_of_hasDerivAt_le_Icc
          (fun s hs => hφ' s (hsub hs))
          (fun s _ => by simpa using (hasDerivAt_const s f0).fun_add ((hasDerivAt_pwlDCell hnR.ne' L R k s).const_mul μ))
          ?_ (fun s hs => by simpa using hcurv k hk s hs)
        rw [pwlDCell_left]; exact ihD
      have hcellJ : ∀ s ∈ Set.Icc ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ)),
          φ s ≤ c0 + s * f0 + μ * pwlJCell n L R k s := by
        refine le_of_hasDerivAt_le_Icc
          (fun s hs => hφ s (hsub hs))
          (fun s _ => ?_)
          ?_ (fun s hs => hcellD s hs)
        · have hl : HasDerivAt (fun t : ℝ => c0 + t * f0) f0 s := by
            simpa using (hasDerivAt_const s c0).fun_add ((hasDerivAt_id s).mul_const f0)
          exact hl.fun_add ((hasDerivAt_pwlJCell n L R k s).const_mul μ)
        · rw [pwlJCell_left]; exact ihJ
      have hmemR : (((k + 1 : ℕ) : ℝ) / (n : ℝ)) ∈
          Set.Icc ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hnR.le, le_refl _⟩
      have hDR := hcellD _ hmemR
      have hJR := hcellJ _ hmemR
      rw [pwlDCell_right hnR.ne'] at hDR
      rw [pwlJCell_right hnR.ne'] at hJR
      exact ⟨hDR, hJR⟩
  intro j hj
  obtain ⟨hDj, hJj⟩ := hknots j hj
  refine ⟨hDj, hJj, fun hjE s hs => ?_⟩
  have hsub : Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)) ⊆
      Set.Icc (0 : ℝ) ((E : ℝ) / (n : ℝ)) := by
    intro t ht
    refine ⟨le_trans (div_nonneg (Nat.cast_nonneg j) hnR.le) ht.1,
            ht.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hjE) hnR.le)⟩
  have hcellD : ∀ t ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)),
      φ' t ≤ f0 + μ * pwlDCell n L R j t := by
    refine le_of_hasDerivAt_le_Icc
      (fun t ht => hφ' t (hsub ht))
      (fun t _ => by simpa using (hasDerivAt_const t f0).fun_add ((hasDerivAt_pwlDCell hnR.ne' L R j t).const_mul μ))
      ?_ (fun t ht => by simpa using hcurv j hjE t ht)
    rw [pwlDCell_left]; exact hDj
  refine le_of_hasDerivAt_le_Icc
    (g := fun x => c0 + x * f0 + μ * pwlJCell n L R j x)
    (fun t ht => hφ t (hsub ht))
    (fun t _ => ?_)
    ?_ (fun t ht => hcellD t ht) s hs
  · have hl : HasDerivAt (fun x : ℝ => c0 + x * f0) f0 t := by
      simpa using (hasDerivAt_const t c0).fun_add ((hasDerivAt_id t).mul_const f0)
    exact hl.fun_add ((hasDerivAt_pwlJCell n L R j t).const_mul μ)
  · rw [pwlJCell_left]; exact hJj

/-- Twice-integrated lower bound (reverse sign, for `R(S, v)` on `[0, 1]`). -/
lemma second_order_pwl_lower {n E : ℕ} (hn : 0 < n) {L R : ℕ → ℝ}
    {φ φ' φ'' : ℝ → ℝ} {c0 f0 μ : ℝ} (hμ : 0 ≤ μ)
    (h0 : c0 ≤ φ 0) (hd0 : f0 ≤ φ' 0)
    (hφ : ∀ s ∈ Set.Icc (0 : ℝ) ((E : ℝ) / (n : ℝ)), HasDerivAt φ (φ' s) s)
    (hφ' : ∀ s ∈ Set.Icc (0 : ℝ) ((E : ℝ) / (n : ℝ)), HasDerivAt φ' (φ'' s) s)
    (hcurv : ∀ j < E, ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)),
      μ * (L j + (R j - L j) * ((n : ℝ) * s - (j : ℝ))) ≤ φ'' s) :
    c0 + ((E : ℝ) / (n : ℝ)) * f0 + μ * pwlJ n L R E ≤ φ ((E : ℝ) / (n : ℝ)) := by
  have hneg := second_order_pwl_upper (n := n) (E := E) hn
    (L := fun j => -L j) (R := fun j => -R j)
    (φ := fun s => -φ s) (φ' := fun s => -φ' s) (φ'' := fun s => -φ'' s)
    (c0 := -c0) (f0 := -f0) (μ := μ) hμ
    (by linarith) (by linarith)
    (fun s hs => (hφ s hs).neg) (fun s hs => (hφ' s hs).neg)
    (fun j hj s hs => by
      have h := hcurv j hj s hs
      have heq : μ * (-L j + (-R j - -L j) * ((n : ℝ) * s - (j : ℝ))) =
          -(μ * (L j + (R j - L j) * ((n : ℝ) * s - (j : ℝ)))) := by ring
      rw [heq]; linarith)
    E (le_refl E)
  have hJneg : ∀ k : ℕ, pwlD n (fun j => -L j) (fun j => -R j) k = -pwlD n L R k ∧
      pwlJ n (fun j => -L j) (fun j => -R j) k = -pwlJ n L R k := by
    intro k
    induction k with
    | zero => simp [pwlD, pwlJ]
    | succ m ih =>
      obtain ⟨ihD, ihJ⟩ := ih
      constructor
      · simp only [pwlD, ihD]; ring
      · simp only [pwlJ, ihD, ihJ]; ring
  have hE := hneg.2.1
  rw [(hJneg E).2] at hE
  linarith

/-- Exact closed-form evaluation of `pwlJ n g (fun j => g (j + 1)) n` matching `paper.tex` eq. (333). -/
lemma pwlJ_exact_formula {n : ℕ} (hn : 0 < n) (g : ℕ → ℝ) :
    pwlJ n g (fun j => g (j + 1)) n =
      (6 * (n : ℝ) ^ 2)⁻¹ *
        ∑ j ∈ Finset.range n,
          ((3 * ((n : ℝ) - (j : ℝ)) - 1) * g j + (3 * ((n : ℝ) - (j : ℝ)) - 2) * g (j + 1)) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- Prove by induction on `k ≤ n` that
  -- `pwlJ n g g' k + ((n - k) / n) * pwlD n g g' k = (6 n^2)⁻¹ ∑_{j < k} ((3(n-j)-1) g_j + (3(n-j)-2) g_{j+1})`.
  have hgen : ∀ k : ℕ,
      pwlJ n g (fun j => g (j + 1)) k + (((n : ℝ) - (k : ℝ)) / (n : ℝ)) * pwlD n g (fun j => g (j + 1)) k =
      (6 * (n : ℝ) ^ 2)⁻¹ *
        ∑ j ∈ Finset.range k,
          ((3 * ((n : ℝ) - (j : ℝ)) - 1) * g j + (3 * ((n : ℝ) - (j : ℝ)) - 2) * g (j + 1)) := by
    intro k
    induction k with
    | zero => simp [pwlJ, pwlD]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih]
      simp only [pwlJ, pwlD, Nat.cast_add, Nat.cast_one]
      field_simp [hnR]
      ring
  have hfin := hgen n
  simp only [sub_self, zero_div, zero_mul, add_zero] at hfin
  exact hfin

/-- Key cell-chord bound for `max(0, pwlJCell)`: when `L 0 ≤ R 0 ≤ L 1 ≤ R 1 ≤ ...` is nondecreasing,
    `max(0, pwlJCell n L R j s)` is bounded on `[j/n, (j+1)/n]` by the linear chord between
    `max(0, pwlJ n L R j)` and `max(0, pwlJ n L R (j + 1))`. -/
lemma max_zero_pwlJCell_le_chord {n : ℕ} (hn : 0 < n) {L R : ℕ → ℝ}
    (hstep : ∀ i, L i ≤ R i)
    (hjump : ∀ i, R i ≤ L (i + 1))
    (j : ℕ) {s : ℝ} (hs : s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ))) :
    let θ := (n : ℝ) * s - (j : ℝ)
    max 0 (pwlJCell n L R j s) ≤
      (1 - θ) * max 0 (pwlJ n L R j) + θ * max 0 (pwlJ n L R (j + 1)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set θ := (n : ℝ) * s - (j : ℝ)
  have hθ0 : 0 ≤ θ := by
    have h1 := hs.1
    rw [div_le_iff₀ hnR] at h1
    dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by
    have h2 := hs.2
    rw [le_div_iff₀ hnR] at h2
    push_cast at h2
    dsimp [θ]; linarith
  have hu_eq : s - (j : ℝ) / (n : ℝ) = θ / (n : ℝ) := by
    dsimp [θ]; field_simp [hnR.ne']
  -- Exact cubic chord identity:
  have hchord_id :
      (1 - θ) * pwlJ n L R j + θ * pwlJ n L R (j + 1) - pwlJCell n L R j s =
      θ * (1 - θ) / (6 * (n : ℝ) ^ 2) * ((2 - θ) * L j + (1 + θ) * R j) := by
    simp only [pwlJCell, pwlJ]
    rw [hu_eq]
    field_simp [hnR.ne']
    ring
  -- Case split on sign of `pwlJCell n L R j s`
  by_cases hpos : pwlJCell n L R j s ≤ 0
  · rw [max_eq_left hpos]
    have h1 : 0 ≤ (1 - θ) * max 0 (pwlJ n L R j) := mul_nonneg (by linarith) (le_max_left _ _)
    have h2 : 0 ≤ θ * max 0 (pwlJ n L R (j + 1)) := mul_nonneg hθ0 (le_max_left _ _)
    linarith
  · push Not at hpos
    rw [max_eq_right hpos.le]
    -- Case 1: `0 ≤ L j` (cubic is convex on the whole cell!)
    by_cases hL : 0 ≤ L j
    · have hR : 0 ≤ R j := hL.trans (hstep j)
      have hdiff_nn : 0 ≤ (1 - θ) * pwlJ n L R j + θ * pwlJ n L R (j + 1) - pwlJCell n L R j s := by
        rw [hchord_id]
        apply mul_nonneg
        · exact div_nonneg (mul_nonneg hθ0 (by linarith)) (by positivity)
        · nlinarith
      have h1 : (1 - θ) * pwlJ n L R j ≤ (1 - θ) * max 0 (pwlJ n L R j) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
      have h2 : θ * pwlJ n L R (j + 1) ≤ θ * max 0 (pwlJ n L R (j + 1)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0
      linarith
    · -- Case 2: `L j < 0`. Then all earlier knots have `L i ≤ R i ≤ L j < 0`, so `pwlD j ≤ 0` and `pwlJ j ≤ 0`!
      push Not at hL
      have hmonoL : ∀ a b, a ≤ b → L a ≤ L b := by
        intro a b hab
        induction hab with
        | refl => exact le_refl _
        | @step m _ ih => exact ih.trans ((hstep m).trans (hjump m))
      have hmonoR : ∀ i < j, R i ≤ L j := fun i hij =>
        (hjump i).trans (hmonoL (i + 1) j hij)
      have hDJ_nonpos : ∀ k ≤ j, pwlD n L R k ≤ 0 ∧ pwlJ n L R k ≤ 0 := by
        intro k hk
        induction k with
        | zero => simp [pwlD, pwlJ]
        | succ m ih =>
          have hm : m < j := Nat.lt_of_succ_le hk
          obtain ⟨ihD, ihJ⟩ := ih hm.le
          have hLm : L m ≤ 0 := (hmonoL m j hm.le).trans hL.le
          have hRm : R m ≤ 0 := (hmonoR m hm).trans hL.le
          constructor
          · unfold pwlD
            have : (L m + R m) / (2 * (n : ℝ)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
            linarith
          · unfold pwlJ
            have h1 : pwlD n L R m / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ihD hnR.le
            have h2 : (2 * L m + R m) / (6 * (n : ℝ) ^ 2) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
            linarith
      obtain ⟨hDj_np, hJj_np⟩ := hDJ_nonpos j (le_refl j)
      -- Also `0 < R j`, otherwise `pwlJCell ≤ 0` contradicting `hpos`!
      have hR_pos : 0 < R j := by
        by_contra hRnp
        push Not at hRnp
        have hJle : pwlJCell n L R j s ≤ 0 := by
          unfold pwlJCell
          rw [hu_eq]
          have hrewrite :
              pwlJ n L R j + pwlD n L R j * (θ / (n : ℝ)) + L j / 2 * (θ / (n : ℝ)) ^ 2 +
                (n : ℝ) / 6 * (R j - L j) * (θ / (n : ℝ)) ^ 3 =
              pwlJ n L R j + pwlD n L R j * (θ / (n : ℝ)) +
                θ ^ 2 / (6 * (n : ℝ) ^ 2) * ((3 - θ) * L j + θ * R j) := by
            field_simp [hnR.ne']; ring
          rw [hrewrite]
          have t1 : pwlD n L R j * (θ / (n : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hDj_np (div_nonneg hθ0 hnR.le)
          have t2 : θ ^ 2 / (6 * (n : ℝ) ^ 2) * ((3 - θ) * L j + θ * R j) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
          linarith
        linarith
      -- Now `L j < 0 < R j`. Let `θ0 := -L j / (R j - L j) ∈ (0, 1)`.
      set dLR := R j - L j
      have hdLR : 0 < dLR := by dsimp [dLR]; linarith
      set θ0 := -L j / dLR
      have hθ0_pos : 0 < θ0 := div_pos (by linarith) hdLR
      have hθ0_lt1 : θ0 < 1 := by
        dsimp [θ0]; rw [div_lt_one hdLR]; dsimp [dLR]; linarith
      -- First show `θ0 < θ`, because for `θ ≤ θ0`, `(3 - θ) L j + θ R j ≤ 2 L j < 0` so `pwlJCell ≤ 0`!
      have hθ_gt : θ0 < θ := by
        by_contra hle
        push Not at hle
        have hlin : L j + dLR * θ ≤ 0 := by
          have hmul := mul_le_mul_of_nonneg_left hle hdLR.le
          have : dLR * θ0 = -L j := mul_div_cancel₀ _ hdLR.ne'
          linarith
        have hJle : pwlJCell n L R j s ≤ 0 := by
          unfold pwlJCell
          rw [hu_eq]
          have hrewrite :
              pwlJ n L R j + pwlD n L R j * (θ / (n : ℝ)) + L j / 2 * (θ / (n : ℝ)) ^ 2 +
                (n : ℝ) / 6 * (R j - L j) * (θ / (n : ℝ)) ^ 3 =
              pwlJ n L R j + pwlD n L R j * (θ / (n : ℝ)) +
                θ ^ 2 / (6 * (n : ℝ) ^ 2) * (2 * L j + (L j + dLR * θ)) := by
            dsimp [dLR]; field_simp [hnR.ne']; ring
          rw [hrewrite]
          have t1 : pwlD n L R j * (θ / (n : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hDj_np (div_nonneg hθ0 hnR.le)
          have t2 : θ ^ 2 / (6 * (n : ℝ) ^ 2) * (2 * L j + (L j + dLR * θ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          linarith
        linarith
      -- At `s0 = (j + θ0) / n`, we have `pwlJCell n L R j s0 ≤ 0` as well!
      set s0 := ((j : ℝ) + θ0) / (n : ℝ)
      have hs0_u : s0 - (j : ℝ) / (n : ℝ) = θ0 / (n : ℝ) := by
        dsimp [s0]; field_simp [hnR.ne']; ring
      have hJs0_np : pwlJCell n L R j s0 ≤ 0 := by
        unfold pwlJCell
        rw [hs0_u]
        have hcancel : L j + dLR * θ0 = 0 := by
          dsimp [θ0]; rw [mul_div_cancel₀ _ hdLR.ne']; ring
        have hrewrite :
            pwlJ n L R j + pwlD n L R j * (θ0 / (n : ℝ)) + L j / 2 * (θ0 / (n : ℝ)) ^ 2 +
              (n : ℝ) / 6 * (R j - L j) * (θ0 / (n : ℝ)) ^ 3 =
            pwlJ n L R j + pwlD n L R j * (θ0 / (n : ℝ)) +
              θ0 ^ 2 / (6 * (n : ℝ) ^ 2) * (2 * L j + (L j + dLR * θ0)) := by
          dsimp [dLR]; field_simp [hnR.ne']; ring
        rw [hrewrite, hcancel, add_zero]
        have t1 : pwlD n L R j * (θ0 / (n : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hDj_np (div_nonneg hθ0_pos.le hnR.le)
        have t2 : θ0 ^ 2 / (6 * (n : ℝ) ^ 2) * (2 * L j) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        linarith
      -- Now use exact cubic convexity on `[θ0, 1]` with `α = (θ - θ0) / (1 - θ0) ∈ (0, 1]`!
      set α := (θ - θ0) / (1 - θ0)
      have h1mθ0 : 0 < 1 - θ0 := by linarith
      have hα0 : 0 ≤ α := div_nonneg (by linarith) h1mθ0.le
      have hα1 : α ≤ 1 := by dsimp [α]; rw [div_le_one h1mθ0]; linarith
      have hα_le_θ : α ≤ θ := by
        dsimp [α]; rw [div_le_iff₀ h1mθ0]; nlinarith
      have hθ_eq : θ = (1 - α) * θ0 + α := by
        dsimp [α]; field_simp [h1mθ0.ne']; ring
      have hsub_id :
          (1 - α) * pwlJCell n L R j s0 + α * pwlJ n L R (j + 1) - pwlJCell n L R j s =
          α * (1 - α) * (1 - θ0) ^ 2 / (6 * (n : ℝ) ^ 2) * ((1 + α) * R j) := by
        simp only [pwlJCell, pwlJ]
        rw [hs0_u, hu_eq, hθ_eq]
        have hL_eq : L j = -dLR * θ0 := by
          dsimp [θ0]; rw [neg_mul, mul_div_cancel₀ _ hdLR.ne', neg_neg]
        have hR_eq : R j = dLR * (1 - θ0) := by
          have hdne : R j - L j ≠ 0 := hdLR.ne'
          dsimp [θ0, dLR]; field_simp [hdne]; ring
        have hRL : R j - L j = dLR := rfl
        rw [hRL, hL_eq, hR_eq]
        field_simp [hnR.ne']
        ring
      have hsub_nn : 0 ≤ (1 - α) * pwlJCell n L R j s0 + α * pwlJ n L R (j + 1) - pwlJCell n L R j s := by
        rw [hsub_id]
        apply mul_nonneg
        · exact div_nonneg (mul_nonneg (mul_nonneg hα0 (by linarith)) (sq_nonneg _)) (by positivity)
        · nlinarith
      have h1mα_Js0 : (1 - α) * pwlJCell n L R j s0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hJs0_np
      have hJ_le_α : pwlJCell n L R j s ≤ α * pwlJ n L R (j + 1) := by linarith
      have hJ1_pos : 0 ≤ pwlJ n L R (j + 1) := by
        by_contra hneg
        push Not at hneg
        have : α * pwlJ n L R (j + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0 hneg.le
        linarith
      have h1 : α * pwlJ n L R (j + 1) ≤ θ * pwlJ n L R (j + 1) :=
        mul_le_mul_of_nonneg_right hα_le_θ hJ1_pos
      have h2 : θ * pwlJ n L R (j + 1) ≤ θ * max 0 (pwlJ n L R (j + 1)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hθ0
      have h3 : 0 ≤ (1 - θ) * max 0 (pwlJ n L R j) :=
        mul_nonneg (by linarith) (le_max_left _ _)
      linarith

end PiecewiseSecondOrder

/-! ## Section 4A: Continuous Lemma 4.1 and reverse lower bound for `R(S, v)` -/

section ContinuousSecondOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Master continuous second-order upper bound for any nonnegative direction `u` on `S`:
    given `fieldQ S (s • (B • u))` on `[0, E/n]` with `∑_{v ∈ S} u v = τ` and
    `μ := ∑_{i ≠ j} u i u j β_{ij}`, if `projDir α (pairCurv ...)` is bounded by the
    piecewise-linear function `(L, R)` on each cell `[j/n, (j+1)/n]`, then
    `projDir α (Q_S(t * B • u)) ≤ cos α + t * τ * projDir α (-B / q) + μ * J(t)`. -/
theorem continuous_second_order_line_upper {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0) {B : ℝ} (_hB : 0 < B)
    (S : Finset V) (u : V → ℝ) (hu_nn : ∀ v ∈ S, 0 ≤ u v)
    (α : ℝ) {n E : ℕ} (hn : 0 < n) (L R : ℕ → ℝ)
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZi : ∀ i ∈ S, 0 < u i → fieldZ G p q (S.erase i) 0 ≠ 0)
    (hZij : ∀ i ∈ S, 0 < u i → ∀ j ∈ S.erase i, 0 < u j →
      fieldZ G p q ((S.erase i).erase j) 0 ≠ 0)
    (hcurv : ∀ j < E, ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)),
      ∀ i ∈ S, 0 < u i → ∀ k ∈ S.erase i, 0 < u k →
        projDir α (pairCurv G p q B S i k (fun v => B * s * u v)) ≤
          L j + (R j - L j) * ((n : ℝ) * s - (j : ℝ))) :
    let μ := ∑ i ∈ S, ∑ k ∈ S.erase i, u i * u k * beta p i k
    let τ := ∑ i ∈ S, u i
    ∀ j ≤ E,
      projDir α (fieldQ G p q S (fun v => B * ((j : ℝ) / (n : ℝ)) * u v)) ≤
        Real.cos α + ((j : ℝ) / (n : ℝ)) * (τ * projDir α (-(B : ℂ) / q)) + μ * pwlJ n L R j ∧
      (j < E → ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)),
        projDir α (fieldQ G p q S (fun v => B * s * u v)) ≤
          Real.cos α + s * (τ * projDir α (-(B : ℂ) / q)) + μ * pwlJCell n L R j s) := by
  intro μ τ
  have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk =>
    mul_nonneg (mul_nonneg (hu_nn i hi) (hu_nn k (Finset.mem_erase.mp hk).2)) (hp.beta_nonneg i k)
  let Qline (s : ℝ) : ℂ := fieldQ G p q S (fun v => B * s * u v)
  let d1line (s : ℝ) : ℂ :=
    (- ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
      fieldZ G p q (S.erase i) (fieldOr (fun v => B * s * u v) (nbhdField p i))) /
      fieldZ G p q S 0
  let d2line (s : ℝ) : ℂ :=
    (∑ i ∈ S, ∑ k ∈ S.erase i,
      (((B * u i) * (B * u k) * beta p i k : ℝ) : ℂ) *
        fieldZ G p q ((S.erase i).erase k)
          (fieldOr (fieldOr (fun v => B * s * u v) (nbhdField p i)) (nbhdField p k))) /
      fieldZ G p q S 0
  have hd1 : ∀ s : ℝ, HasDerivAt Qline (d1line s) s := by
    intro s
    have hline := hasDerivAt_fieldZ_line hp q S 0 (fun v => B * u v) s
    have hfun : (fun t : ℝ => fieldZ G p q S (fun v => (0 : V → ℝ) v + t * (B * u v))) =
        (fun t : ℝ => fieldZ G p q S (fun v => B * t * u v)) := by
      funext t; refine congrArg (fieldZ G p q S) (funext fun v => by simp; ring)
    rw [hfun] at hline
    have hdiv := hline.div_const (fieldZ G p q S 0)
    have heq_d : (- ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
        fieldZ G p q (S.erase i) (fieldOr (fun v => (0 : V → ℝ) v + s * (B * u v)) (nbhdField p i))) /
        fieldZ G p q S 0 = d1line s := by
      dsimp [d1line]
      refine congrArg (· / fieldZ G p q S 0) (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_))
      refine congrArg _ (congrArg (fieldZ G p q (S.erase i)) (funext fun v => by simp [fieldOr]; ring))
    rw [heq_d] at hdiv
    exact hdiv
  have hd2 : ∀ s : ℝ, HasDerivAt d1line (d2line s) s := by
    intro s
    have hline2 := hasDerivAt_fieldZ_line_second hp q S 0 (fun v => B * u v) s
    have hfun : (fun t : ℝ => - ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
        fieldZ G p q (S.erase i) (fieldOr (fun v => (0 : V → ℝ) v + t * (B * u v)) (nbhdField p i))) =
        (fun t : ℝ => - ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
          fieldZ G p q (S.erase i) (fieldOr (fun v => B * t * u v) (nbhdField p i))) := by
      funext t; refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
      refine congrArg _ (congrArg (fieldZ G p q (S.erase i)) (funext fun v => by simp [fieldOr]; ring))
    rw [hfun] at hline2
    have hdiv := hline2.div_const (fieldZ G p q S 0)
    have heq_d : (∑ i ∈ S, ∑ k ∈ S.erase i,
        (((B * u i) * (B * u k) * beta p i k : ℝ) : ℂ) *
          fieldZ G p q ((S.erase i).erase k)
            (fieldOr (fieldOr (fun v => (0 : V → ℝ) v + s * (B * u v)) (nbhdField p i)) (nbhdField p k))) /
        fieldZ G p q S 0 = d2line s := by
      dsimp [d2line]
      refine congrArg (· / fieldZ G p q S 0) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_)
      refine congrArg _ (congrArg (fieldZ G p q ((S.erase i).erase k)) (funext fun v => by simp [fieldOr]; ring))
    rw [heq_d] at hdiv
    exact hdiv
  have hφ0 : projDir α (Qline 0) ≤ Real.cos α := by
    have hq0 : Qline 0 = 1 := by
      have : (fun v => B * (0 : ℝ) * u v) = 0 := by funext v; simp
      dsimp [Qline]; rw [this, fieldQ_zero hZ]
    rw [hq0, projDir_one]
  have hd1_0 : projDir α (d1line 0) ≤ τ * projDir α (-(B : ℂ) / q) := by
    have h0eq : d1line 0 = (τ : ℂ) * (-(B : ℂ) / q) := by
      dsimp [d1line, τ]
      have harg : ∀ i ∈ S, fieldOr (fun v => B * (0 : ℝ) * u v) (nbhdField p i) = nbhdField p i := by
        intro i _; funext v; simp [fieldOr]
      have hsum : - ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
          fieldZ G p q (S.erase i) (fieldOr (fun v => B * (0 : ℝ) * u v) (nbhdField p i)) =
          ((∑ i ∈ S, u i : ℝ) : ℂ) * (-(B : ℂ) / q) * fieldZ G p q S 0 := by
        have hterm : ∀ i ∈ S, ((B * u i : ℝ) : ℂ) *
            fieldZ G p q (S.erase i) (fieldOr (fun v => B * (0 : ℝ) * u v) (nbhdField p i)) =
            ((u i : ℝ) : ℂ) * ((B : ℂ) / q * fieldZ G p q S 0) := by
          intro i hi
          rw [harg i hi, fieldZ_zero_eq_mul_erase hp q S hi]
          push_cast; field_simp [hq]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Complex.ofReal_sum]
        ring
      rw [hsum, mul_div_cancel_right₀ _ hZ]
    rw [h0eq, projDir_ofReal_mul]
  have hd2_le : ∀ j < E, ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)),
      projDir α (d2line s) ≤ μ * (L j + (R j - L j) * ((n : ℝ) * s - (j : ℝ))) := by
    intro j hj s hs
    have hsplit : d2line s = ∑ i ∈ S, ∑ k ∈ S.erase i,
        ((u i * u k * beta p i k : ℝ) : ℂ) *
          (if u i > 0 ∧ u k > 0 then pairCurv G p q B S i k (fun v => B * s * u v) else 0) := by
      dsimp [d2line]
      simp_rw [div_eq_mul_inv]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hpos : u i > 0 ∧ u k > 0
      · split_ifs
        have heq := pairCurv_eq_div_Z hq B hZ (hZi i hi hpos.1) (hZij i hi hpos.1 k hk hpos.2)
          (fun v => B * s * u v)
        rw [← heq, div_eq_mul_inv]
        push_cast; ring
      · split_ifs
        rw [mul_zero]
        have hzero : u i * u k = 0 := by
          by_cases hui : u i > 0
          · have huk : u k = 0 := le_antisymm (not_lt.mp (fun h => hpos ⟨hui, h⟩))
              (hu_nn k (Finset.mem_erase.mp hk).2)
            rw [huk, mul_zero]
          · have hui0 : u i = 0 := le_antisymm (not_lt.mp hui) (hu_nn i hi)
            rw [hui0, zero_mul]
        have hzero2 : (B * u i) * (B * u k) * beta p i k = 0 := by
          have : (B * u i) * (B * u k) = B * B * (u i * u k) := by ring
          rw [this, hzero, mul_zero, zero_mul]
        rw [hzero2, Complex.ofReal_zero, zero_mul, zero_mul]
    rw [hsplit, projDir_sum]
    calc ∑ i ∈ S, projDir α (∑ k ∈ S.erase i,
            ((u i * u k * beta p i k : ℝ) : ℂ) *
              (if u i > 0 ∧ u k > 0 then pairCurv G p q B S i k (fun v => B * s * u v) else 0))
        = ∑ i ∈ S, ∑ k ∈ S.erase i,
            (u i * u k * beta p i k) *
              projDir α (if u i > 0 ∧ u k > 0 then pairCurv G p q B S i k (fun v => B * s * u v) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [projDir_sum]
          refine Finset.sum_congr rfl fun k _ => projDir_ofReal_mul _ _ _
      _ ≤ ∑ i ∈ S, ∑ k ∈ S.erase i,
            (u i * u k * beta p i k) * (L j + (R j - L j) * ((n : ℝ) * s - (j : ℝ))) := by
          refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
          by_cases hpos : u i > 0 ∧ u k > 0
          · simp only [hpos]
            apply mul_le_mul_of_nonneg_left (hcurv j hj s hs i hi hpos.1 k hk hpos.2)
            exact mul_nonneg (mul_nonneg (hu_nn i hi) (hu_nn k (Finset.mem_erase.mp hk).2))
              (hp.beta_nonneg i k)
          · have hzero : u i * u k = 0 := by
              by_cases hui : u i > 0
              · have huk : u k = 0 := le_antisymm (not_lt.mp (fun h => hpos ⟨hui, h⟩))
                  (hu_nn k (Finset.mem_erase.mp hk).2)
                rw [huk, mul_zero]
              · have hui0 : u i = 0 := le_antisymm (not_lt.mp hui) (hu_nn i hi)
                rw [hui0, zero_mul]
            simp [hzero]
      _ = μ * (L j + (R j - L j) * ((n : ℝ) * s - (j : ℝ))) := by
          dsimp [μ]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
  have hmain := second_order_pwl_upper (n := n) (E := E) hn (L := L) (R := R)
    (φ := fun s => projDir α (Qline s))
    (φ' := fun s => projDir α (d1line s))
    (φ'' := fun s => projDir α (d2line s))
    (c0 := Real.cos α) (f0 := τ * projDir α (-(B : ℂ) / q)) (μ := μ)
    hμ_nn hφ0 hd1_0
    (fun s _ => hasDerivAt_projDir α (hd1 s))
    (fun s _ => hasDerivAt_projDir α (hd2 s))
    hd2_le
  intro j hj
  exact ⟨(hmain j hj).2.1, (hmain j hj).2.2⟩

/-- Lemma 4.1 (continuous case): for any eligible field `A` of size `t ∈ [j/n, (j+1)/n]` (`j < E`)
    and `f_α ≥ projDir α (-B/q)`, `projDir α (Q_S(A)) ≤ cos α + t * f_α + max(0, pwlJCell n L R j t)`! -/
theorem continuous_second_order_upper {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0) {B : ℝ} (hB : 0 < B)
    (S : Finset V) (A : V → ℝ) (hA : ContEligibleField p B S A)
    (α fα : ℝ) (hfα : projDir α (-(B : ℂ) / q) ≤ fα)
    {n E : ℕ} (hn : 0 < n) (L R : ℕ → ℝ)
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZi : ∀ i, ContEligible p B S i → fieldZ G p q (S.erase i) 0 ≠ 0)
    (hZij : ∀ i, ContEligible p B S i → ∀ k, ContEligible p B (S.erase i) k →
      fieldZ G p q ((S.erase i).erase k) 0 ≠ 0)
    (hcurv : ∀ j < E, ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)),
      ∀ i, ContEligible p B S i → ∀ k, ContEligible p B (S.erase i) k →
      ∀ A' : V → ℝ, ContEligibleField p B S A' → contFieldSize B S A' ≤ s →
        projDir α (pairCurv G p q B S i k A') ≤
          L j + (R j - L j) * ((n : ℝ) * s - (j : ℝ))) :
    let t := contFieldSize B S A
    ∀ j < E, t ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)) →
      projDir α (fieldQ G p q S A) ≤ Real.cos α + t * fα + max 0 (pwlJCell n L R j t) := by
  intro t j hj ht
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg j) hnR.le) ht.1
  by_cases ht_eq0 : t = 0
  · -- `A = 0` on `S`, so `Q_S(A) = 1`!
    have hA0 : ∀ v ∈ S, A v = 0 := by
      have hsum0 : ∑ v ∈ S, A v = 0 := by
        unfold t contFieldSize at ht_eq0
        rcases mul_eq_zero.mp ht_eq0 with hBinv | hs
        · exact absurd (inv_eq_zero.mp hBinv) hB.ne'
        · exact hs
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun v hv => (hA v hv).1)).mp hsum0
    have hQ1 : fieldQ G p q S A = 1 := by
      rw [← fieldQ_zero hZ]
      unfold fieldQ; congr 1; apply fieldZ_depends_on_S
      intro v hv; exact hA0 v hv
    rw [hQ1, projDir_one, ht_eq0, zero_mul, add_zero]
    linarith [le_max_left 0 (pwlJCell n L R j 0)]
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
    -- Write `A v = B * t * u v` with `u v = A v / (B * t)`, `u v ≥ 0`, `∑_{v ∈ S} u v = 1`.
    let u : V → ℝ := fun v => A v / (B * t)
    have hBt_pos : 0 < B * t := mul_pos hB ht_pos
    have hu_nn : ∀ v ∈ S, 0 ≤ u v := fun v hv => div_nonneg (hA v hv).1 hBt_pos.le
    have hu_sum : ∑ v ∈ S, u v = 1 := by
      dsimp [u]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← div_eq_mul_inv]
      have hsumA : ∑ v ∈ S, A v = B * t := by
        dsimp [t, contFieldSize]; field_simp [hB.ne']
      rw [hsumA, div_self hBt_pos.ne']
    have hμ_le1 : ∑ i ∈ S, ∑ k ∈ S.erase i, u i * u k * beta p i k ≤ 1 := by
      calc ∑ i ∈ S, ∑ k ∈ S.erase i, u i * u k * beta p i k
          ≤ ∑ i ∈ S, ∑ k ∈ S.erase i, u i * u k := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
            exact mul_le_of_le_one_right (mul_nonneg (hu_nn i hi) (hu_nn k (Finset.mem_erase.mp hk).2))
              (hp.beta_le_one i k)
        _ ≤ ∑ i ∈ S, ∑ k ∈ S, u i * u k := by
            refine Finset.sum_le_sum fun i hi =>
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i S)
                (fun k hk _ => mul_nonneg (hu_nn i hi) (hu_nn k hk))
        _ = (∑ i ∈ S, u i) * (∑ k ∈ S, u k) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 1 := by rw [hu_sum, mul_one]
    have hμ_nn : 0 ≤ ∑ i ∈ S, ∑ k ∈ S.erase i, u i * u k * beta p i k :=
      Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun k hk =>
        mul_nonneg (mul_nonneg (hu_nn i hi) (hu_nn k (Finset.mem_erase.mp hk).2)) (hp.beta_nonneg i k)
    -- Apply `continuous_second_order_line_upper` to `E' = j + 1` (so `s ∈ [0, (j+1)/n]`? Wait:
    -- `s ≤ t` might be `< (j+1)/n`, so on cell `j` for `s > t` we might have `B * s * u v > 1`!
    -- Even better: pass `s` only up to `t`! Wait: `A` is in `[0, 1]` on `S`, so `B * s * u v = (s / t) * A v`
    -- is in `[0, 1]` for ALL `s ∈ [0, t]`! What about `s ∈ (t, (j+1)/n]`?
    -- Just rescale the last cell or apply `second_order_pwl_upper` to `j` and then ONE cell `[j/n, t]`!)
    -- Let's do `[0, j/n]` via `continuous_second_order_line_upper` with `E := j`, and then `[j/n, t]` directly!
    have hA_scale_elig : ∀ s ∈ Set.Icc (0 : ℝ) t,
        ContEligibleField p B S (fun v => B * s * u v) ∧
        contFieldSize B S (fun v => B * s * u v) = s := by
      intro s hs
      have hst0 : 0 ≤ s / t := div_nonneg hs.1 ht_pos.le
      have hst1 : s / t ≤ 1 := (div_le_one ht_pos).mpr hs.2
      have hval : ∀ v, B * s * u v = (s / t) * A v := by
        intro v; dsimp [u]; field_simp [hB.ne', ht_pos.ne']
      refine ⟨fun v hv => ?_, ?_⟩
      · dsimp only
        rw [hval v]
        refine ⟨mul_nonneg hst0 (hA v hv).1,
          (mul_le_of_le_one_left (hA v hv).1 hst1).trans (hA v hv).2.1, fun hpos => ?_⟩
        apply (hA v hv).2.2
        by_contra hnp
        have h0 : A v = 0 := le_antisymm (not_lt.mp hnp) (hA v hv).1
        rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
      · unfold contFieldSize
        have hsum : ∑ v ∈ S, B * s * u v = B * s := by
          rw [← Finset.mul_sum, hu_sum, mul_one]
        rw [hsum]; field_simp [hB.ne']
    have hu_elig : ∀ i ∈ S, 0 < u i → ContEligible p B S i := fun i hi hui =>
      (hA i hi).2.2 (by
        dsimp [u] at hui
        exact (div_pos_iff_of_pos_right hBt_pos).mp hui)
    -- Use `second_order_pwl_upper` up to `j` (every `s ≤ j/n` satisfies `s ≤ t`), then integrate on `[j/n, t]`!
    set μ := ∑ i ∈ S, ∑ k ∈ S.erase i, u i * u k * beta p i k
    let Qline (s : ℝ) : ℂ := fieldQ G p q S (fun v => B * s * u v)
    let d1line (s : ℝ) : ℂ :=
      (- ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
        fieldZ G p q (S.erase i) (fieldOr (fun v => B * s * u v) (nbhdField p i))) /
        fieldZ G p q S 0
    let d2line (s : ℝ) : ℂ :=
      (∑ i ∈ S, ∑ k ∈ S.erase i,
        (((B * u i) * (B * u k) * beta p i k : ℝ) : ℂ) *
          fieldZ G p q ((S.erase i).erase k)
            (fieldOr (fieldOr (fun v => B * s * u v) (nbhdField p i)) (nbhdField p k))) /
        fieldZ G p q S 0
    have hd1 : ∀ s : ℝ, HasDerivAt Qline (d1line s) s := by
      intro s
      have hline := hasDerivAt_fieldZ_line hp q S 0 (fun v => B * u v) s
      have hfun : (fun x : ℝ => fieldZ G p q S (fun v => (0 : V → ℝ) v + x * (B * u v))) =
          (fun x : ℝ => fieldZ G p q S (fun v => B * x * u v)) := by
        funext x; refine congrArg (fieldZ G p q S) (funext fun v => by simp; ring)
      rw [hfun] at hline
      have hdiv := hline.div_const (fieldZ G p q S 0)
      have heq_d : (- ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
          fieldZ G p q (S.erase i) (fieldOr (fun v => (0 : V → ℝ) v + s * (B * u v)) (nbhdField p i))) /
          fieldZ G p q S 0 = d1line s := by
        dsimp [d1line]
        refine congrArg (· / fieldZ G p q S 0) (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_))
        refine congrArg _ (congrArg (fieldZ G p q (S.erase i)) (funext fun v => by simp [fieldOr]; ring))
      rw [heq_d] at hdiv
      exact hdiv
    have hd2 : ∀ s : ℝ, HasDerivAt d1line (d2line s) s := by
      intro s
      have hline2 := hasDerivAt_fieldZ_line_second hp q S 0 (fun v => B * u v) s
      have hfun : (fun x : ℝ => - ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
          fieldZ G p q (S.erase i) (fieldOr (fun v => (0 : V → ℝ) v + x * (B * u v)) (nbhdField p i))) =
          (fun x : ℝ => - ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
            fieldZ G p q (S.erase i) (fieldOr (fun v => B * x * u v) (nbhdField p i))) := by
        funext x; refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
        refine congrArg _ (congrArg (fieldZ G p q (S.erase i)) (funext fun v => by simp [fieldOr]; ring))
      rw [hfun] at hline2
      have hdiv := hline2.div_const (fieldZ G p q S 0)
      have heq_d : (∑ i ∈ S, ∑ k ∈ S.erase i,
          (((B * u i) * (B * u k) * beta p i k : ℝ) : ℂ) *
            fieldZ G p q ((S.erase i).erase k)
              (fieldOr (fieldOr (fun v => (0 : V → ℝ) v + s * (B * u v)) (nbhdField p i)) (nbhdField p k))) /
          fieldZ G p q S 0 = d2line s := by
        dsimp [d2line]
        refine congrArg (· / fieldZ G p q S 0) (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_)
        refine congrArg _ (congrArg (fieldZ G p q ((S.erase i).erase k)) (funext fun v => by simp [fieldOr]; ring))
      rw [heq_d] at hdiv
      exact hdiv
    have hcurv_d2 : ∀ r < E, ∀ s ∈ Set.Icc ((r : ℝ) / (n : ℝ)) (((r + 1 : ℕ) : ℝ) / (n : ℝ)),
        s ≤ t → projDir α (d2line s) ≤ μ * (L r + (R r - L r) * ((n : ℝ) * s - (r : ℝ))) := by
      intro r hr s hs hst
      have hs0 : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg r) hnR.le) hs.1
      obtain ⟨hAs_elig, hAs_size⟩ := hA_scale_elig s ⟨hs0, hst⟩
      have hsplit : d2line s = ∑ i ∈ S, ∑ k ∈ S.erase i,
          ((u i * u k * beta p i k : ℝ) : ℂ) *
            (if u i > 0 ∧ u k > 0 then pairCurv G p q B S i k (fun v => B * s * u v) else 0) := by
        dsimp [d2line]
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        by_cases hpos : u i > 0 ∧ u k > 0
        · split_ifs
          have hiE := hu_elig i hi hpos.1
          have hkE := contEligible_erase hp (hu_elig k (Finset.mem_erase.mp hk).2 hpos.2)
            (Finset.mem_erase.mp hk).1
          have heq := pairCurv_eq_div_Z hq B hZ (hZi i hiE) (hZij i hiE k hkE) (fun v => B * s * u v)
          rw [← heq, div_eq_mul_inv]
          push_cast; ring
        · split_ifs
          rw [mul_zero]
          have hzero : u i * u k = 0 := by
            by_cases hui : u i > 0
            · have huk : u k = 0 := le_antisymm (not_lt.mp (fun h => hpos ⟨hui, h⟩))
                (hu_nn k (Finset.mem_erase.mp hk).2)
              rw [huk, mul_zero]
            · have hui0 : u i = 0 := le_antisymm (not_lt.mp hui) (hu_nn i hi)
              rw [hui0, zero_mul]
          have hzero2 : (B * u i) * (B * u k) * beta p i k = 0 := by
            have : (B * u i) * (B * u k) = B * B * (u i * u k) := by ring
            rw [this, hzero, mul_zero, zero_mul]
          rw [hzero2, Complex.ofReal_zero, zero_mul, zero_mul]
      rw [hsplit, projDir_sum]
      calc ∑ i ∈ S, projDir α (∑ k ∈ S.erase i,
              ((u i * u k * beta p i k : ℝ) : ℂ) *
                (if u i > 0 ∧ u k > 0 then pairCurv G p q B S i k (fun v => B * s * u v) else 0))
          = ∑ i ∈ S, ∑ k ∈ S.erase i,
              (u i * u k * beta p i k) *
                projDir α (if u i > 0 ∧ u k > 0 then pairCurv G p q B S i k (fun v => B * s * u v) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [projDir_sum]
            refine Finset.sum_congr rfl fun k _ => projDir_ofReal_mul _ _ _
        _ ≤ ∑ i ∈ S, ∑ k ∈ S.erase i,
              (u i * u k * beta p i k) * (L r + (R r - L r) * ((n : ℝ) * s - (r : ℝ))) := by
            refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk => ?_
            by_cases hpos : u i > 0 ∧ u k > 0
            · simp only [hpos]
              have hiE := hu_elig i hi hpos.1
              have hkE := contEligible_erase hp (hu_elig k (Finset.mem_erase.mp hk).2 hpos.2)
                (Finset.mem_erase.mp hk).1
              apply mul_le_mul_of_nonneg_left
                (hcurv r hr s hs i hiE k hkE _ hAs_elig hAs_size.le)
              exact mul_nonneg (mul_nonneg (hu_nn i hi) (hu_nn k (Finset.mem_erase.mp hk).2))
                (hp.beta_nonneg i k)
            · have hzero : u i * u k = 0 := by
                by_cases hui : u i > 0
                · have huk : u k = 0 := le_antisymm (not_lt.mp (fun h => hpos ⟨hui, h⟩))
                    (hu_nn k (Finset.mem_erase.mp hk).2)
                  rw [huk, mul_zero]
                · have hui0 : u i = 0 := le_antisymm (not_lt.mp hui) (hu_nn i hi)
                  rw [hui0, zero_mul]
              simp [hzero]
        _ = μ * (L r + (R r - L r) * ((n : ℝ) * s - (r : ℝ))) := by
            dsimp [μ]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    have hφ0 : projDir α (Qline 0) ≤ Real.cos α := by
      have hq0 : Qline 0 = 1 := by
        have : (fun v => B * (0 : ℝ) * u v) = 0 := by funext v; simp
        dsimp [Qline]; rw [this, fieldQ_zero hZ]
      rw [hq0, projDir_one]
    have hd1_0 : projDir α (d1line 0) ≤ fα := by
      have h0eq : d1line 0 = -(B : ℂ) / q := by
        dsimp [d1line]
        have harg : ∀ i ∈ S, fieldOr (fun v => B * (0 : ℝ) * u v) (nbhdField p i) = nbhdField p i := by
          intro i _; funext v; simp [fieldOr]
        have hsum : - ∑ i ∈ S, ((B * u i : ℝ) : ℂ) *
            fieldZ G p q (S.erase i) (fieldOr (fun v => B * (0 : ℝ) * u v) (nbhdField p i)) =
            (-(B : ℂ) / q) * fieldZ G p q S 0 := by
          have hterm : ∀ i ∈ S, ((B * u i : ℝ) : ℂ) *
              fieldZ G p q (S.erase i) (fieldOr (fun v => B * (0 : ℝ) * u v) (nbhdField p i)) =
              ((u i : ℝ) : ℂ) * ((B : ℂ) / q * fieldZ G p q S 0) := by
            intro i hi
            rw [harg i hi, fieldZ_zero_eq_mul_erase hp q S hi]
            push_cast; field_simp [hq]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, hu_sum,
            Complex.ofReal_one, one_mul]
          ring
        rw [hsum, mul_div_cancel_right₀ _ hZ]
      rw [h0eq]; exact hfα
    -- Step 1: get bounds at `j / n` via `second_order_pwl_upper` with `E := j`.
    have hupto := second_order_pwl_upper (n := n) (E := j) hn (L := L) (R := R)
      (φ := fun s => projDir α (Qline s))
      (φ' := fun s => projDir α (d1line s))
      (φ'' := fun s => projDir α (d2line s))
      (c0 := Real.cos α) (f0 := fα) (μ := μ)
      hμ_nn hφ0 hd1_0
      (fun s _ => hasDerivAt_projDir α (hd1 s))
      (fun s _ => hasDerivAt_projDir α (hd2 s))
      (fun r hr s hs => hcurv_d2 r (lt_trans hr hj) s hs
        (hs.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hr) hnR.le).trans ht.1)))
      j (le_refl j)
    -- Step 2: integrate on `[j / n, t]`!
    have hcellD : ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) t,
        projDir α (d1line s) ≤ fα + μ * pwlDCell n L R j s := by
      refine le_of_hasDerivAt_le_Icc
        (fun s _ => hasDerivAt_projDir α (hd2 s))
        (fun s _ => by simpa using (hasDerivAt_const s fα).fun_add ((hasDerivAt_pwlDCell hnR.ne' L R j s).const_mul μ))
        ?_ (fun s hs => hcurv_d2 j hj s ⟨hs.1, hs.2.trans ht.2⟩ hs.2)
      rw [pwlDCell_left]; exact hupto.1
    have hcellJ : ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) t,
        projDir α (Qline s) ≤ Real.cos α + s * fα + μ * pwlJCell n L R j s := by
      refine le_of_hasDerivAt_le_Icc
        (fun s _ => hasDerivAt_projDir α (hd1 s))
        (fun s _ => by
          have hl : HasDerivAt (fun x : ℝ => Real.cos α + x * fα) fα s := by
            simpa using (hasDerivAt_const s (Real.cos α)).fun_add ((hasDerivAt_id s).mul_const fα)
          exact hl.fun_add ((hasDerivAt_pwlJCell n L R j s).const_mul μ))
        ?_ (fun s hs => hcellD s hs)
      rw [pwlJCell_left]; exact hupto.2.1
    have hAt := hcellJ t ⟨ht.1, le_refl t⟩
    have hQt_eq : Qline t = fieldQ G p q S A := by
      dsimp [Qline, u]; unfold fieldQ; congr 1; apply fieldZ_depends_on_S
      intro v _; field_simp [hB.ne', ht_pos.ne']
    rw [hQt_eq] at hAt
    have hμJ : μ * pwlJCell n L R j t ≤ max 0 (pwlJCell n L R j t) := by
      calc μ * pwlJCell n L R j t
          ≤ μ * max 0 (pwlJCell n L R j t) := mul_le_mul_of_nonneg_left (le_max_right _ _) hμ_nn
        _ ≤ 1 * max 0 (pwlJCell n L R j t) := mul_le_mul_of_nonneg_right hμ_le1 (le_max_left _ _)
        _ = max 0 (pwlJCell n L R j t) := one_mul _
    linarith

/-- Reverse continuous second-order lower bound for `R(S, v) = Q_{S-v}(N_v)` (eq:R_lower):
    `projDir φ (delRatio G p q S v) ≥ cos φ - l_p * τ + γ * contLambda p B S v`. -/
theorem continuous_reverse_ratio_lower {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0) {B : ℝ} (hB : 0 < B) (hBD : weightedRemDeg G p ≤ B)
    (S : Finset V) {v : V} (hv : ContEligible p B S v)
    (φ l_p : ℝ) (hl_p : -projDir φ (-(B : ℂ) / q) ≤ l_p)
    {n : ℕ} (hn : 0 < n) (g : ℕ → ℝ)
    (hZv : fieldZ G p q (S.erase v) 0 ≠ 0)
    (hZvi : ∀ i, ContEligible p B (S.erase v) i → fieldZ G p q ((S.erase v).erase i) 0 ≠ 0)
    (hZvik : ∀ i, ContEligible p B (S.erase v) i → ∀ k, ContEligible p B ((S.erase v).erase i) k →
      fieldZ G p q (((S.erase v).erase i).erase k) 0 ≠ 0)
    (hcurv : ∀ j < n, ∀ s ∈ Set.Icc ((j : ℝ) / (n : ℝ)) (((j + 1 : ℕ) : ℝ) / (n : ℝ)),
      ∀ i, ContEligible p B (S.erase v) i → ∀ k, ContEligible p B ((S.erase v).erase i) k →
      ∀ A' : V → ℝ, ContEligibleField p B (S.erase v) A' → contFieldSize B (S.erase v) A' ≤ s →
        g j + (g (j + 1) - g j) * ((n : ℝ) * s - (j : ℝ)) ≤
          projDir φ (pairCurv G p q B (S.erase v) i k A')) :
    let τ := B⁻¹ * ∑ u ∈ S.erase v, p v u
    let γ := (6 * (n : ℝ) ^ 2)⁻¹ *
      ∑ j ∈ Finset.range n,
        ((3 * ((n : ℝ) - (j : ℝ)) - 1) * g j + (3 * ((n : ℝ) - (j : ℝ)) - 2) * g (j + 1))
    Real.cos φ - l_p * τ + γ * contLambda p B S v ≤ projDir φ (delRatio G p q S v) := by
  intro τ γ
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let u : V → ℝ := fun x => p v x / B
  have hu_nn : ∀ x ∈ S.erase v, 0 ≤ u x := fun x _ => div_nonneg (hp.nonneg v x) hB.le
  have hτ_eq : ∑ x ∈ S.erase v, u x = τ := by
    dsimp [u, τ]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, mul_comm]
  have hτ_le1 : τ ≤ 1 := by
    dsimp [τ]
    rw [inv_mul_le_iff₀ hB, mul_one]
    calc ∑ x ∈ S.erase v, p v x
        ≤ ∑ x ∈ S, p v x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset v S)
            (fun x _ _ => hp.nonneg v x)
      _ ≤ B := hv.2
  have hτ_nn : 0 ≤ τ := mul_nonneg (inv_nonneg.mpr hB.le)
    (Finset.sum_nonneg fun x _ => hp.nonneg v x)
  have hμ_eq : ∑ i ∈ S.erase v, ∑ k ∈ (S.erase v).erase i, u i * u k * beta p i k =
      contLambda p B S v := by
    unfold contLambda u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hμ_nn : 0 ≤ contLambda p B S v := contLambda_nonneg hp hB S v
  -- Apply `continuous_second_order_line_upper` with `φ + π` (or `second_order_pwl_lower` directly)!
  -- Even simpler: use `continuous_second_order_line_upper` at angle `φ + Real.pi` with `L := -g`, `R := -(g · + 1)`!
  have hup := continuous_second_order_line_upper hp hq hB (S.erase v) u hu_nn
    (φ + Real.pi) hn (fun j => -g j) (fun j => -g (j + 1)) hZv
    (fun i hi hui => by
      have hppos : 0 < p v i := (div_pos_iff_of_pos_right hB).mp hui
      exact hZvi i (contEligible_of_pos_weight hp hBD hi hppos))
    (fun i hi hui k hk huk => by
      have hppos_i : 0 < p v i := (div_pos_iff_of_pos_right hB).mp hui
      have hppos_k : 0 < p v k := (div_pos_iff_of_pos_right hB).mp huk
      have hiE := contEligible_of_pos_weight hp hBD hi hppos_i
      have hkE := contEligible_erase hp
        (contEligible_of_pos_weight hp hBD (Finset.mem_erase.mp hk).2 hppos_k)
        (Finset.mem_erase.mp hk).1
      exact hZvik i hiE k hkE)
    (fun j hj s hs i hi hui k hk huk => by
      have hppos_i : 0 < p v i := (div_pos_iff_of_pos_right hB).mp hui
      have hppos_k : 0 < p v k := (div_pos_iff_of_pos_right hB).mp huk
      have hiE := contEligible_of_pos_weight hp hBD hi hppos_i
      have hkE := contEligible_erase hp
        (contEligible_of_pos_weight hp hBD (Finset.mem_erase.mp hk).2 hppos_k)
        (Finset.mem_erase.mp hk).1
      have hs0 : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg j) hnR.le) hs.1
      have hs1 : s ≤ 1 := hs.2.trans (by
        rw [div_le_one hnR]; exact_mod_cast hj)
      have hA'_elig : ContEligibleField p B (S.erase v) (fun x => B * s * u x) := by
        intro x hx
        have hval : B * s * u x = s * p v x := by dsimp [u]; field_simp [hB.ne']
        dsimp only
        rw [hval]
        refine ⟨mul_nonneg hs0 (hp.nonneg v x),
          (mul_le_of_le_one_left (hp.nonneg v x) hs1).trans (hp.le_one v x),
          fun hpos => ?_⟩
        have hpx : 0 < p v x := by
          by_contra hnp
          have h0 : p v x = 0 := le_antisymm (not_lt.mp hnp) (hp.nonneg v x)
          rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
        exact contEligible_of_pos_weight hp hBD hx hpx
      have hA'_size : contFieldSize B (S.erase v) (fun x => B * s * u x) ≤ s := by
        unfold contFieldSize
        have hsum : ∑ x ∈ S.erase v, B * s * u x = B * s * τ := by
          rw [← Finset.mul_sum, hτ_eq]
        rw [hsum]
        have : B⁻¹ * (B * s * τ) = s * τ := by field_simp [hB.ne']
        rw [this]
        exact mul_le_of_le_one_right hs0 hτ_le1
      have hc := hcurv j hj s hs i hiE k hkE _ hA'_elig hA'_size
      rw [projDir_add_pi]
      linarith)
    n (le_refl n)
  have h1 := hup.1
  rw [div_self hnR.ne', one_mul, hτ_eq, hμ_eq, Real.cos_add_pi, projDir_add_pi, projDir_add_pi] at h1
  have hfield_eq : fieldQ G p q (S.erase v) (fun x => B * 1 * u x) = delRatio G p q S v := by
    rw [delRatio_eq_fieldQ_nbhd hp hq hv.1]
    unfold fieldQ; congr 1; apply fieldZ_depends_on_S
    intro x _; dsimp [u, nbhdField]; field_simp [hB.ne']
  rw [hfield_eq] at h1
  have hJneg : ∀ k : ℕ, pwlD n (fun j => -g j) (fun j => -g (j + 1)) k =
      -pwlD n g (fun j => g (j + 1)) k ∧
      pwlJ n (fun j => -g j) (fun j => -g (j + 1)) k =
      -pwlJ n g (fun j => g (j + 1)) k := by
    intro k
    induction k with
    | zero => simp [pwlD, pwlJ]
    | succ m ih =>
      constructor
      · simp only [pwlD, ih.1]; ring
      · simp only [pwlJ, ih.1, ih.2]; ring
  rw [(hJneg n).2, pwlJ_exact_formula hn g] at h1
  have hlin : τ * (-projDir φ (-(B : ℂ) / q)) ≤ l_p * τ := by
    rw [mul_comm l_p τ]
    exact mul_le_mul_of_nonneg_left hl_p hτ_nn
  change Real.cos φ - l_p * τ + γ * contLambda p B S v ≤ projDir φ (delRatio G p q S v)
  dsimp [γ]
  linarith

end ContinuousSecondOrder

/-! ## Section 4B: Discrete Lemma 4.1 and reverse lower bound for `R(S, v)` -/

section DiscreteSecondOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_range_triangle_swap {β : Type*} [AddCommMonoid β] (k : ℕ) (F : ℕ → ℕ → β) :
    ∑ m ∈ Finset.range k, ∑ r ∈ Finset.range m, F m r =
    ∑ r ∈ Finset.range (k - 1), ∑ m ∈ Finset.Ico (r + 1) k, F m r := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ (fun r => ∑ x ∈ Finset.Ico (r + 1) (m + 2), F x r) m]
      have hlast : ∑ x ∈ Finset.Ico (m + 1) (m + 2), F x m = F (m + 1) m := by
        have : Finset.Ico (m + 1) (m + 2) = {m + 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [this, Finset.sum_singleton]
      rw [hlast, Finset.sum_range_succ (F (m + 1)) m]
      have hsplit : ∑ r ∈ Finset.range m, ∑ x ∈ Finset.Ico (r + 1) (m + 2), F x r =
          (∑ r ∈ Finset.range m, ∑ x ∈ Finset.Ico (r + 1) (m + 1), F x r) +
          ∑ r ∈ Finset.range m, F (m + 1) r := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r < m := Finset.mem_range.mp hr
        have hico : Finset.Ico (r + 1) (m + 2) = insert (m + 1) (Finset.Ico (r + 1) (m + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hico, Finset.sum_insert (by simp), add_comm]
      rw [hsplit, add_assoc]

/-- Exact discrete double-telescoping identity for a sequence of `k` optional distinct slots in `S`
    with real weights `w : ℕ → ℝ`. Covers both binary fields (`w ≡ 1`) and padded neighborhood
    slots (`w_r = p v x_r`). -/
lemma fieldQ_double_telescope {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0) {d : ℕ} (hd : 0 < d)
    (S : Finset V) (k : ℕ) (slotN : ℕ → Option V) (wN : ℕ → ℝ)
    (hslot_inj : ∀ r₁ < k, ∀ r₂ < k, ∀ x : V, slotN r₁ = some x → slotN r₂ = some x → r₁ = r₂)
    (hslot_mem : ∀ r < k, ∀ x : V, slotN r = some x → x ∈ S)
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZi : ∀ r < k, ∀ i : V, slotN r = some i → fieldZ G p q (S.erase i) 0 ≠ 0)
    (hZij : ∀ r₁ < k, ∀ r₂ < k, r₁ ≠ r₂ → ∀ i j : V, slotN r₁ = some i → slotN r₂ = some j →
      fieldZ G p q ((S.erase i).erase j) 0 ≠ 0) :
    let fieldAt (m : ℕ) : V → ℝ := fun x =>
      ∑ r ∈ Finset.range m, if slotN r = some x then wN r else 0
    fieldQ G p q S (fieldAt k) =
      (1 : ℂ) + ((∑ m ∈ Finset.range k, match slotN m with | none => (0 : ℝ) | some _ => wN m : ℝ) : ℂ) /
            (d : ℂ) * (-(d : ℂ) / q) +
      ((d : ℂ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (k - 1), ∑ m ∈ Finset.Ico (r + 1) k,
        match slotN m, slotN r with
        | some i, some j =>
          ((wN m * wN r * beta p i j : ℝ) : ℂ) * pairCurv G p q (d : ℝ) S i j (fieldAt r)
        | _, _ => 0 := by
  intro fieldAt
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hfield0 : fieldAt 0 = 0 := by funext x; simp [fieldAt]
  have hQ0 : fieldQ G p q S (fieldAt 0) = 1 := by rw [hfield0, fieldQ_zero hZ]
  have hfield_zero_at : ∀ (m : ℕ), m < k → ∀ i : V, slotN m = some i → fieldAt m i = 0 := by
    intro m hm i hsm
    dsimp [fieldAt]
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrm : r < m := Finset.mem_range.mp hr
    split_ifs with hsr
    · exact absurd (hslot_inj r (lt_trans hrm hm) m hm i hsr hsm) (ne_of_lt hrm)
    · rfl
  have hfield_succ_none : ∀ (m : ℕ), slotN m = none → fieldAt (m + 1) = fieldAt m := by
    intro m hnone; funext x
    dsimp [fieldAt]; rw [Finset.sum_range_succ, hnone]; simp
  have hfield_succ_some : ∀ (m : ℕ), m < k → ∀ i : V, slotN m = some i →
      fieldAt (m + 1) = Function.update (fieldAt m) i (wN m) := by
    intro m hm i hsm; funext x
    dsimp [fieldAt]; rw [Finset.sum_range_succ, hsm]
    by_cases hxi : x = i
    · subst hxi
      have h0 := hfield_zero_at m hm x hsm
      dsimp [fieldAt] at h0
      simp [h0]
    · simp [Function.update_of_ne hxi, Ne.symm hxi]
  have hfield_upd0 : ∀ (m : ℕ), m < k → ∀ i : V, slotN m = some i →
      fieldAt m = Function.update (fieldAt m) i 0 := by
    intro m hm i hsm; funext x
    by_cases hxi : x = i
    · subst hxi; simp [hfield_zero_at m hm x hsm]
    · simp [Function.update_of_ne hxi]
  -- Outer telescope
  have houter : fieldQ G p q S (fieldAt k) - 1 =
      ∑ m ∈ Finset.range k, (fieldQ G p q S (fieldAt (m + 1)) - fieldQ G p q S (fieldAt m)) := by
    rw [Finset.sum_range_sub (fun m => fieldQ G p q S (fieldAt m)) k, hQ0]
  -- Compute each outer increment `m < k`
  have hinc : ∀ m ∈ Finset.range k,
      fieldQ G p q S (fieldAt (m + 1)) - fieldQ G p q S (fieldAt m) =
      ((match slotN m with | none => (0 : ℝ) | some _ => wN m : ℝ) : ℂ) / (d : ℂ) * (-(d : ℂ) / q) +
      ((d : ℂ) ^ 2)⁻¹ * ∑ r ∈ Finset.range m,
        match slotN m, slotN r with
        | some i, some j =>
          ((wN m * wN r * beta p i j : ℝ) : ℂ) * pairCurv G p q (d : ℝ) S i j (fieldAt r)
        | _, _ => 0 := by
    intro m hm_mem
    have hm : m < k := Finset.mem_range.mp hm_mem
    cases hsm : slotN m with
    | none =>
      rw [hfield_succ_none m hsm, sub_self]
      simp
    | some i =>
      have hiS : i ∈ S := hslot_mem m hm i hsm
      have hZ_i : fieldZ G p q (S.erase i) 0 ≠ 0 := hZi m hm i hsm
      have hstep1 : fieldQ G p q S (fieldAt (m + 1)) - fieldQ G p q S (fieldAt m) =
          -((wN m : ℝ) : ℂ) *
            (fieldQ G p q (S.erase i) (fieldOr (fieldAt m) (nbhdField p i)) /
              (q * delRatio G p q S i)) := by
        have hsub : fieldQ G p q S (fieldAt (m + 1)) - fieldQ G p q S (fieldAt m) =
            fieldQ G p q S (Function.update (fieldAt m) i (wN m)) -
            fieldQ G p q S (Function.update (fieldAt m) i 0) := by
          rw [← hfield_succ_some m hm i hsm, ← hfield_upd0 m hm i hsm]
        rw [hsub, fieldQ_update_sub hp hq (fieldAt m) hiS hZ hZ_i 0 (wN m)]
        simp
      rw [hstep1]
      -- Inner telescope of `r ↦ fieldQ (S.erase i) (fieldOr (fieldAt r) N_i) / (q * R(S, i))` from `0` to `m`
      let gInner (r : ℕ) : ℂ :=
        fieldQ G p q (S.erase i) (fieldOr (fieldAt r) (nbhdField p i)) / (q * delRatio G p q S i)
      have hg0 : gInner 0 = 1 / q := by
        dsimp [gInner]
        rw [hfield0, fieldOr_zero_left, ← delRatio_eq_fieldQ_nbhd hp hq hiS]
        have hRne : delRatio G p q S i ≠ 0 := by
          unfold delRatio
          exact div_ne_zero hZ (mul_ne_zero hq hZ_i)
        field_simp [hq, hRne]
      have hinner_tel : gInner m = 1 / q + ∑ r ∈ Finset.range m, (gInner (r + 1) - gInner r) := by
        have ht := Finset.sum_range_sub gInner m
        rw [hg0] at ht
        linear_combination -ht
      have hinner_step : ∀ r ∈ Finset.range m,
          gInner (r + 1) - gInner r =
          match slotN r with
          | none => 0
          | some j =>
            -((wN r * beta p i j : ℝ) : ℂ) * ((d : ℂ) ^ 2)⁻¹ *
              pairCurv G p q (d : ℝ) S i j (fieldAt r) := by
        intro r hr_mem
        have hrm : r < m := Finset.mem_range.mp hr_mem
        have hrk : r < k := lt_trans hrm hm
        cases hsr : slotN r with
        | none =>
          dsimp [gInner]; rw [hfield_succ_none r hsr, sub_self]
        | some j =>
          have hjS : j ∈ S := hslot_mem r hrk j hsr
          have hji : j ≠ i := fun h => ne_of_lt hrm (hslot_inj r hrk m hm j hsr (h ▸ hsm))
          have hj_ei : j ∈ S.erase i := Finset.mem_erase.mpr ⟨hji, hjS⟩
          have hZ_ij : fieldZ G p q ((S.erase i).erase j) 0 ≠ 0 :=
            hZij m hm r hrk (ne_of_gt hrm) i j hsm hsr
          dsimp [gInner]
          have hsub : fieldQ G p q (S.erase i) (fieldOr (fieldAt (r + 1)) (nbhdField p i)) /
                (q * delRatio G p q S i) -
              fieldQ G p q (S.erase i) (fieldOr (fieldAt r) (nbhdField p i)) /
                (q * delRatio G p q S i) =
              fieldQ G p q (S.erase i) (fieldOr (Function.update (fieldAt r) j (wN r)) (nbhdField p i)) /
                (q * delRatio G p q S i) -
              fieldQ G p q (S.erase i) (fieldOr (Function.update (fieldAt r) j 0) (nbhdField p i)) /
                (q * delRatio G p q S i) := by
            rw [← hfield_succ_some r hrk j hsr, ← hfield_upd0 r hrk j hsr]
          rw [hsub, fieldQ_second_diff hp hq (fieldAt r) hiS hj_ei hZ hZ_i hZ_ij 0 (wN r)]
          unfold pairCurv
          push_cast
          field_simp [hdC, hq]
          ring
      change -((wN m : ℝ) : ℂ) * gInner m = _
      rw [hinner_tel, Finset.sum_congr rfl hinner_step, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · field_simp [hdC, hq]
      · refine Finset.sum_congr rfl fun r _ => ?_
        cases slotN r with
        | none => simp
        | some j => push_cast; ring
  have hsum_all := Finset.sum_congr rfl hinc
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum_all
  have hlin_eq : ∑ m ∈ Finset.range k,
      ((match slotN m with | none => (0 : ℝ) | some _ => wN m : ℝ) : ℂ) / (d : ℂ) =
      ((∑ m ∈ Finset.range k, match slotN m with | none => (0 : ℝ) | some _ => wN m : ℝ) : ℂ) /
        (d : ℂ) := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Complex.ofReal_sum]
  rw [hlin_eq, sum_range_triangle_swap] at hsum_all
  rw [← houter, sub_eq_iff_eq_add'] at hsum_all
  rw [hsum_all, ← add_assoc]
  congr 1

/-- Lemma 4.1 (discrete case): for any binary eligible subset `U ⊆ S` of cardinality `k` and
    upper curvature bounds `F : ℕ → ℝ`,
    `projDir α (Q_S(1_U)) ≤ cos α + (k/d) * f_α + max(0, d⁻² ∑_{r=0}^{k-2} (k - 1 - r) F r)`. -/
theorem discrete_second_order_upper {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0) {d : ℕ} (hd : 0 < d)
    (S U : Finset V) (hU : DiscEligibleSet G d S U)
    (α fα : ℝ) (hfα : projDir α (-(d : ℂ) / q) ≤ fα) (F : ℕ → ℝ)
    (hZ : fieldZ G p q S 0 ≠ 0)
    (hZi : ∀ i, DiscEligible G d S i → fieldZ G p q (S.erase i) 0 ≠ 0)
    (hZij : ∀ i, DiscEligible G d S i → ∀ j, DiscEligible G d (S.erase i) j →
      fieldZ G p q ((S.erase i).erase j) 0 ≠ 0)
    (hcurv : ∀ r < U.card - 1,
      ∀ i, DiscEligible G d S i → ∀ j, DiscEligible G d (S.erase i) j →
      ∀ P : Finset V, DiscEligibleSet G d ((S.erase i).erase j) P → P.card = r →
        projDir α (pairCurv G p q (d : ℝ) S i j (indField P)) ≤ F r) :
    projDir α (fieldQ G p q S (indField U)) ≤
      Real.cos α + ((U.card : ℝ) / (d : ℝ)) * fα +
        max 0 (((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (U.card - 1),
          ((U.card - 1 - r : ℕ) : ℝ) * F r) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  set k := U.card
  by_cases hk2 : k < 2
  · have hrange0 : Finset.range (k - 1) = ∅ := by
      have : k - 1 = 0 := by omega
      rw [this]; rfl
    rw [hrange0, Finset.sum_empty, mul_zero, max_self, add_zero]
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with hk_val | hk_val
    · -- `k = 0`: `U = ∅`
      have hUe : U = ∅ := Finset.card_eq_zero.mp hk_val
      have hQ1 : fieldQ G p q S (indField U) = 1 := by
        rw [← fieldQ_zero hZ]; unfold fieldQ; congr 1
        apply fieldZ_depends_on_S; intro v _; simp [indField, hUe]
      rw [hQ1, projDir_one, hk_val]; simp
    · -- `k = 1`: `U = {i}`
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hk_val
      have hi_elig : DiscEligible G d S i := hU.2 i (Finset.mem_singleton_self i)
      have hsub := fieldQ_update_sub hp hq (0 : V → ℝ) hi_elig.1 hZ (hZi i hi_elig) 0 1
      have hupd1 : Function.update (0 : V → ℝ) i 1 = indField {i} := by
        funext x; by_cases hx : x = i <;> simp [Function.update, indField, hx]
      have hupd0 : Function.update (0 : V → ℝ) i 0 = 0 := by
        funext x; by_cases hx : x = i <;> simp [Function.update, hx]
      rw [hupd1, hupd0, fieldQ_zero hZ, fieldOr_zero_left, ← delRatio_eq_fieldQ_nbhd hp hq hi_elig.1] at hsub
      have hRne : delRatio G p q S i ≠ 0 := by
        unfold delRatio; exact div_ne_zero hZ (mul_ne_zero hq (hZi i hi_elig))
      have hQeq : fieldQ G p q S (indField {i}) = 1 + ((1 / (d : ℝ) : ℝ) : ℂ) * (-(d : ℂ) / q) := by
        have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
        have h1 : fieldQ G p q S (indField {i}) - 1 = -(1 : ℂ) / q := by
          rw [hsub]; push_cast; field_simp [hq, hRne]; ring
        have h2 : ((1 / (d : ℝ) : ℝ) : ℂ) * (-(d : ℂ) / q) = -(1 : ℂ) / q := by
          push_cast; field_simp [hdC, hq]
        linear_combination h1 - h2
      rw [hQeq, projDir_add, projDir_one, projDir_ofReal_mul]
      have h1 : (1 / (d : ℝ)) * projDir α (-(d : ℂ) / q) ≤ (1 / (d : ℝ)) * fα :=
        mul_le_mul_of_nonneg_left hfα (div_nonneg zero_le_one hdR.le)
      have hcard1 : (({i} : Finset V).card : ℝ) = 1 := by simp
      rw [hcard1]; linarith
  · -- Main case `k ≥ 2`: average `fieldQ_double_telescope` over all `π : Equiv.Perm (Fin k)`!
    push Not at hk2
    let e : U ≃ Fin k := (Fintype.equivFin U).trans (finCongr (Fintype.card_coe U))
    let vert (a : Fin k) : V := (e.symm a).1
    have hvert_inj : Function.Injective vert := fun a₁ a₂ h =>
      e.symm.injective (Subtype.ext h)
    have hvert_memU : ∀ a : Fin k, vert a ∈ U := fun a => (e.symm a).2
    have hperm_bound : ∀ π : Equiv.Perm (Fin k),
        projDir α (fieldQ G p q S (indField U)) ≤
          Real.cos α + ((k : ℝ) / (d : ℝ)) * fα +
          ((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (k - 1), ∑ m ∈ Finset.Ico (r + 1) k,
            if hrm : r < m ∧ m < k then
              beta p (vert (π ⟨m, hrm.2⟩)) (vert (π ⟨r, lt_trans hrm.1 hrm.2⟩)) * F r
            else 0 := by
      intro π
      let slotN (m : ℕ) : Option V := if hm : m < k then some (vert (π ⟨m, hm⟩)) else none
      let wN (_ : ℕ) : ℝ := 1
      have hslot_inj : ∀ r₁ < k, ∀ r₂ < k, ∀ x : V, slotN r₁ = some x → slotN r₂ = some x → r₁ = r₂ := by
        intro r₁ hr₁ r₂ hr₂ x h1 h2
        simp only [slotN, hr₁, hr₂, ↓reduceDIte, Option.some.injEq] at h1 h2
        have := π.injective (hvert_inj (h1.trans h2.symm))
        exact congrArg Fin.val this
      have hslot_mem : ∀ r < k, ∀ x : V, slotN r = some x → x ∈ S := by
        intro r hr x h1
        simp only [slotN, hr, ↓reduceDIte, Option.some.injEq] at h1
        rw [← h1]; exact hU.1 (hvert_memU _)
      have htel := fieldQ_double_telescope hp hq hd S k slotN wN hslot_inj hslot_mem hZ
        (fun r hr i h1 => by
          simp only [slotN, hr, ↓reduceDIte, Option.some.injEq] at h1
          rw [← h1]; exact hZi _ (hU.2 _ (hvert_memU _)))
        (fun r₁ hr₁ r₂ hr₂ hne i j h1 h2 => by
          simp only [slotN, hr₁, hr₂, ↓reduceDIte, Option.some.injEq] at h1 h2
          rw [← h1, ← h2]
          have hiE := hU.2 _ (hvert_memU (π ⟨r₁, hr₁⟩))
          have hji : vert (π ⟨r₂, hr₂⟩) ≠ vert (π ⟨r₁, hr₁⟩) := fun heq =>
            hne (congrArg Fin.val (π.injective (hvert_inj heq))).symm
          exact hZij _ hiE _ (discEligible_erase (hU.2 _ (hvert_memU (π ⟨r₂, hr₂⟩))) hji))
      -- Match `fieldAt k` with `indField U`
      have hfk_eq : (fun x => ∑ r ∈ Finset.range k, if slotN r = some x then wN r else 0) = indField U := by
        funext x
        by_cases hxU : x ∈ U
        · let r0 : Fin k := π.symm (e ⟨x, hxU⟩)
          have hr0_mem : r0.val ∈ Finset.range k := Finset.mem_range.mpr r0.isLt
          rw [Finset.sum_eq_single r0.val]
          · have hsr0 : slotN r0.val = some x := by
              simp [slotN, r0.isLt, r0, vert]
            simp [hsr0, wN, indField, hxU]
          · intro r hr hne
            have hrk : r < k := Finset.mem_range.mp hr
            split_ifs with hsr
            · have hsr0 : slotN r0.val = some x := by simp [slotN, r0.isLt, r0, vert]
              exact absurd (hslot_inj r hrk r0.val r0.isLt x hsr hsr0) hne
            · rfl
          · intro hnot; exact absurd hr0_mem hnot
        · simp only [indField, hxU, ↓reduceIte]
          refine Finset.sum_eq_zero fun r hr => ?_
          have hrk : r < k := Finset.mem_range.mp hr
          split_ifs with hsr
          · simp only [slotN, hrk, ↓reduceDIte, Option.some.injEq] at hsr
            exact absurd (hsr ▸ hvert_memU _) hxU
          · rfl
      dsimp only at htel
      rw [hfk_eq] at htel
      have hlin_sum : (∑ m ∈ Finset.range k, match slotN m with | none => (0 : ℝ) | some _ => wN m) = (k : ℝ) := by
        have h1 : ∀ m ∈ Finset.range k, (match slotN m with | none => (0 : ℝ) | some _ => wN m) = 1 := by
          intro m hm; simp [slotN, Finset.mem_range.mp hm, wN]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hlin_sum] at htel
      -- Project `htel` along `α`
      have hproj := congrArg (projDir α) htel
      rw [projDir_add, projDir_add, projDir_one] at hproj
      have hlin_cast : ((k : ℝ) : ℂ) / (d : ℂ) = (((k : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      have hinv_cast : ((d : ℂ) ^ 2)⁻¹ = ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hlin_cast, hinv_cast, projDir_ofReal_mul, projDir_ofReal_mul, projDir_sum] at hproj
      rw [hproj]
      have hlin_le : ((k : ℝ) / (d : ℝ)) * projDir α (-(d : ℂ) / q) ≤ ((k : ℝ) / (d : ℝ)) * fα :=
        mul_le_mul_of_nonneg_left hfα (div_nonneg (Nat.cast_nonneg k) hdR.le)
      refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg (d : ℝ))))
      refine Finset.sum_le_sum fun r hr => by
        have hrk1 : r < k - 1 := Finset.mem_range.mp hr
        have hrk : r < k := by omega
        rw [projDir_sum]
        refine Finset.sum_le_sum fun m hm_mem => ?_
        have hrm : r < m := by have := (Finset.mem_Ico.mp hm_mem).1; omega
        have hmk : m < k := (Finset.mem_Ico.mp hm_mem).2
        simp only [hrm, hmk, and_self, ↓reduceDIte, slotN, hrk, wN, one_mul]
        rw [projDir_ofReal_mul]
        set vi := vert (π ⟨m, hmk⟩)
        set vj := vert (π ⟨r, hrk⟩)
        have hviE : DiscEligible G d S vi := hU.2 vi (hvert_memU _)
        have hvji : vj ≠ vi := fun h => ne_of_lt hrm (congrArg Fin.val (π.injective (hvert_inj h)))
        have hvjE : DiscEligible G d (S.erase vi) vj :=
          discEligible_erase (hU.2 vj (hvert_memU _)) hvji
        -- Prefix subset `P := image (fun t : Fin r => vert (π ⟨t.val, ...⟩)) univ` has cardinality `r`
        let P : Finset V := (Finset.univ : Finset (Fin r)).image
          (fun t => vert (π ⟨t.val, lt_trans t.isLt hrk⟩))
        have hP_card : P.card = r := by
          rw [Finset.card_image_of_injective]
          · simp
          · intro t₁ t₂ h
            have := π.injective (hvert_inj h)
            exact Fin.ext (Fin.mk.inj this)
        have hP_elig : DiscEligibleSet G d ((S.erase vi).erase vj) P := by
          refine ⟨fun x hx => ?_, fun x hx => ?_⟩
          · rw [Finset.mem_image] at hx
            obtain ⟨t, _, rfl⟩ := hx
            have hne_i : vert (π ⟨t.val, lt_trans t.isLt hrk⟩) ≠ vi := fun h =>
              ne_of_lt (lt_trans t.isLt hrm) (congrArg Fin.val (π.injective (hvert_inj h)))
            have hne_j : vert (π ⟨t.val, lt_trans t.isLt hrk⟩) ≠ vj := fun h =>
              ne_of_lt t.isLt (congrArg Fin.val (π.injective (hvert_inj h)))
            exact Finset.mem_erase.mpr ⟨hne_j, Finset.mem_erase.mpr ⟨hne_i, hU.1 (hvert_memU _)⟩⟩
          · rw [Finset.mem_image] at hx
            obtain ⟨t, _, rfl⟩ := hx
            have hne_i : vert (π ⟨t.val, lt_trans t.isLt hrk⟩) ≠ vi := fun h =>
              ne_of_lt (lt_trans t.isLt hrm) (congrArg Fin.val (π.injective (hvert_inj h)))
            have hne_j : vert (π ⟨t.val, lt_trans t.isLt hrk⟩) ≠ vj := fun h =>
              ne_of_lt t.isLt (congrArg Fin.val (π.injective (hvert_inj h)))
            exact discEligible_erase (discEligible_erase (hU.2 _ (hvert_memU _)) hne_i) hne_j
        have hfield_P : (fun x => ∑ t ∈ Finset.range r,
            if (if ht : t < k then some (vert (π ⟨t, ht⟩)) else none) = some x then (1 : ℝ) else 0) =
            indField P := by
          funext x
          by_cases hxP : x ∈ P
          · rw [Finset.mem_image] at hxP
            obtain ⟨t0, _, rfl⟩ := hxP
            have ht0_mem : t0.val ∈ Finset.range r := Finset.mem_range.mpr t0.isLt
            rw [Finset.sum_eq_single t0.val]
            · simp [lt_trans t0.isLt hrk, indField, P, Finset.mem_image]
            · intro t ht hne
              have htr : t < r := Finset.mem_range.mp ht
              simp only [lt_trans htr hrk, ↓reduceDIte, Option.some.injEq]
              split_ifs with hst
              · have := congrArg Fin.val (π.injective (hvert_inj hst))
                exact absurd this hne
              · rfl
            · intro hnot; exact absurd ht0_mem hnot
          · simp only [indField, hxP, ↓reduceIte]
            refine Finset.sum_eq_zero fun t ht => ?_
            have htr : t < r := Finset.mem_range.mp ht
            simp only [lt_trans htr hrk, ↓reduceDIte, Option.some.injEq]
            split_ifs with hst
            · apply absurd _ hxP
              rw [Finset.mem_image]
              exact ⟨⟨t, htr⟩, Finset.mem_univ _, hst⟩
            · rfl
        rw [hfield_P]
        exact mul_le_mul_of_nonneg_left (hcurv r hrk1 vi hviE vj hvjE P hP_elig hP_card)
          (hp.beta_nonneg vi vj)
    -- Average `hperm_bound` over all `π : Equiv.Perm (Fin k)` via `perm_pair_avg`!
    set βbar : ℝ := ((k * (k - 1) : ℕ) : ℝ)⁻¹ *
      ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a, beta p (vert a) (vert b)
    have hkk_pos : (0 : ℝ) < ((k * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have hβbar_nn : 0 ≤ βbar := mul_nonneg (inv_nonneg.mpr hkk_pos.le)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => hp.beta_nonneg _ _)
    have hβbar_le1 : βbar ≤ 1 := by
      dsimp [βbar]
      rw [inv_mul_le_iff₀ hkk_pos, mul_one]
      calc ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a, beta p (vert a) (vert b)
          ≤ ∑ a : Fin k, ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hp.beta_le_one _ _
        _ = ((k * (k - 1) : ℕ) : ℝ) := by
            have h1 : ∀ a : Fin k, ∑ _b ∈ Finset.univ.erase a, (1 : ℝ) = ((k - 1 : ℕ) : ℝ) := by
              intro a; simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
            rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
    have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin k)⟩
    have havg : projDir α (fieldQ G p q S (indField U)) ≤
        Real.cos α + ((k : ℝ) / (d : ℝ)) * fα +
        βbar * (((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (k - 1), ((k - 1 - r : ℕ) : ℝ) * F r) := by
      have hL : projDir α (fieldQ G p q S (indField U)) =
          (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ *
            ∑ _π : Equiv.Perm (Fin k), projDir α (fieldQ G p q S (indField U)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hL]
      calc (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ *
            ∑ _π : Equiv.Perm (Fin k), projDir α (fieldQ G p q S (indField U))
          ≤ (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ *
            ∑ π : Equiv.Perm (Fin k), (Real.cos α + ((k : ℝ) / (d : ℝ)) * fα +
              ((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (k - 1), ∑ m ∈ Finset.Ico (r + 1) k,
                if hrm : r < m ∧ m < k then
                  beta p (vert (π ⟨m, hrm.2⟩)) (vert (π ⟨r, lt_trans hrm.1 hrm.2⟩)) * F r
                else 0) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hperm_bound π)
              (inv_nonneg.mpr hperm_pos.le)
        _ = Real.cos α + ((k : ℝ) / (d : ℝ)) * fα +
            βbar * (((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (k - 1), ((k - 1 - r : ℕ) : ℝ) * F r) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              mul_add, inv_mul_cancel_left₀ hperm_pos.ne']
            congr 1
            rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹,
              mul_assoc, ← mul_assoc βbar, mul_comm βbar, mul_assoc]
            congr 1
            rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrk1 : r < k - 1 := Finset.mem_range.mp hr
            rw [Finset.sum_comm, Finset.mul_sum]
            have heach : ∀ m ∈ Finset.Ico (r + 1) k,
                (Fintype.card (Equiv.Perm (Fin k)) : ℝ)⁻¹ *
                  ∑ π : Equiv.Perm (Fin k),
                    (if hrm : r < m ∧ m < k then
                      beta p (vert (π ⟨m, hrm.2⟩)) (vert (π ⟨r, lt_trans hrm.1 hrm.2⟩)) * F r
                    else 0) = βbar * F r := by
              intro m hm_mem
              have hrm : r < m := by have := (Finset.mem_Ico.mp hm_mem).1; omega
              have hmk : m < k := (Finset.mem_Ico.mp hm_mem).2
              simp only [hrm, hmk, and_self, ↓reduceDIte]
              rw [← Finset.sum_mul, ← mul_assoc]
              have hne : (⟨m, hmk⟩ : Fin k) ≠ ⟨r, lt_trans hrm hmk⟩ := by
                intro h; exact absurd (congrArg Fin.val h) (ne_of_gt hrm)
              have hpavg := perm_pair_avg (fun a b => beta p (vert a) (vert b)) hne
              rw [Fintype.card_fin] at hpavg
              rw [hpavg]
            rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            have hsub_eq : k - (r + 1) = k - 1 - r := by omega
            rw [hsub_eq]; ring
    have hmul_max :
        βbar * (((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (k - 1), ((k - 1 - r : ℕ) : ℝ) * F r) ≤
        max 0 (((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (k - 1), ((k - 1 - r : ℕ) : ℝ) * F r) := by
      calc βbar * _
          ≤ βbar * max 0 _ := mul_le_mul_of_nonneg_left (le_max_right _ _) hβbar_nn
        _ ≤ 1 * max 0 _ := mul_le_mul_of_nonneg_right hβbar_le1 (le_max_left _ _)
        _ = max 0 _ := one_mul _
    linarith

/-- Reverse discrete second-order lower bound for `R(S, v) = Q_{S-v}(N_v)` (eq:R_lower):
    `projDir φ (delRatio G p q S v) ≥ cos φ - l_p * τ + (d⁻² ∑_{r < d-1} (d-1-r) g r) * discLambda`. -/
theorem discrete_reverse_ratio_lower {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {q : ℂ} (hq : q ≠ 0) {d : ℕ} (hd : 2 ≤ d) (hdeg : HasMaxDegLe G (d + 1))
    (S : Finset V) {v : V} (hv : DiscEligible G d S v)
    (φ l_p : ℝ) (hl_p : -projDir φ (-(d : ℂ) / q) ≤ l_p) (g : ℕ → ℝ)
    (hZv : fieldZ G p q (S.erase v) 0 ≠ 0)
    (hZvi : ∀ i, DiscEligible G d (S.erase v) i → fieldZ G p q ((S.erase v).erase i) 0 ≠ 0)
    (hZvik : ∀ i, DiscEligible G d (S.erase v) i → ∀ j, DiscEligible G d ((S.erase v).erase i) j →
      fieldZ G p q (((S.erase v).erase i).erase j) 0 ≠ 0)
    (hcurv : ∀ r < d - 1,
      ∀ i, DiscEligible G d (S.erase v) i → ∀ j, DiscEligible G d ((S.erase v).erase i) j →
      ∀ T : Finset V, DiscEligibleSet G d (((S.erase v).erase i).erase j) T → T.card ≤ r →
      ∀ A : V → ℝ, (∀ x ∈ T, 0 ≤ A x ∧ A x ≤ 1) →
        (∀ x ∈ ((S.erase v).erase i).erase j, x ∉ T → A x = 0) →
        g r ≤ projDir φ (pairCurv G p q (d : ℝ) (S.erase v) i j A)) :
    let τ := (d : ℝ)⁻¹ * ∑ u ∈ S.erase v, p v u
    let γ := ((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (d - 1), ((d - 1 - r : ℕ) : ℝ) * g r
    Real.cos φ - l_p * τ + γ * discLambda p d S v ≤ projDir φ (delRatio G p q S v) := by
  intro τ γ
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  set nbrs := (S.erase v).filter (G.Adj v)
  have hnbrs_card : nbrs.card ≤ d :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))).trans hv.2
  obtain ⟨slot, hslot_inj, hslot_mem, hslot_surj⟩ := exists_padded_slots nbrs hnbrs_card
  let pairWt (a c : Fin d) : ℝ :=
    match slot a, slot c with
    | some x, some y => p v x * p v y * beta p x y
    | _, _ => 0
  have hτ_nn : 0 ≤ τ := mul_nonneg (inv_nonneg.mpr hdR.le)
    (Finset.sum_nonneg fun u _ => hp.nonneg v u)
  -- For any `π : Equiv.Perm (Fin d)`, apply `fieldQ_double_telescope` to `slot ∘ π` with `w = p v x`!
  have hperm_lb : ∀ π : Equiv.Perm (Fin d),
      Real.cos φ - l_p * τ +
        ((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (d - 1), ∑ m ∈ Finset.Ico (r + 1) d,
          (if hrm : r < m ∧ m < d then pairWt (π ⟨m, hrm.2⟩) (π ⟨r, lt_trans hrm.1 hrm.2⟩) * g r else 0) ≤
      projDir φ (delRatio G p q S v) := by
    intro π
    let slotN (m : ℕ) : Option V := if hm : m < d then slot (π ⟨m, hm⟩) else none
    let wN (m : ℕ) : ℝ := match slotN m with | none => 0 | some x => p v x
    have hslotN_inj : ∀ r₁ < d, ∀ r₂ < d, ∀ x : V, slotN r₁ = some x → slotN r₂ = some x → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ x h1 h2
      simp only [slotN, hr₁, hr₂, ↓reduceDIte] at h1 h2
      exact congrArg Fin.val (π.injective (hslot_inj _ _ x h1 h2))
    have hslotN_mem : ∀ r < d, ∀ x : V, slotN r = some x → x ∈ S.erase v := by
      intro r hr x h1
      simp only [slotN, hr, ↓reduceDIte] at h1
      exact (Finset.mem_filter.mp (hslot_mem _ x h1)).1
    have hslotN_elig : ∀ r < d, ∀ x : V, slotN r = some x → DiscEligible G d (S.erase v) x := by
      intro r hr x h1
      simp only [slotN, hr, ↓reduceDIte] at h1
      have hN := Finset.mem_filter.mp (hslot_mem _ x h1)
      exact discEligible_of_adj_erase hdeg hN.1 hN.2
    have htel := fieldQ_double_telescope hp hq hd0 (S.erase v) d slotN wN hslotN_inj hslotN_mem hZv
      (fun r hr i h1 => hZvi i (hslotN_elig r hr i h1))
      (fun r₁ hr₁ r₂ hr₂ hne i j h1 h2 => by
        have hji : j ≠ i := fun h => hne (hslotN_inj r₁ hr₁ r₂ hr₂ i h1 (h ▸ h2))
        exact hZvik i (hslotN_elig r₁ hr₁ i h1) j (discEligible_erase (hslotN_elig r₂ hr₂ j h2) hji))
    -- Match `fieldAt d` with `nbhdField p v` on `S.erase v`
    have hfd_eq : fieldQ G p q (S.erase v)
        (fun x => ∑ r ∈ Finset.range d, if slotN r = some x then wN r else 0) =
        delRatio G p q S v := by
      rw [delRatio_eq_fieldQ_nbhd hp hq hv.1]
      unfold fieldQ; congr 1; apply fieldZ_depends_on_S
      intro x hx
      by_cases hadj : G.Adj v x
      · obtain ⟨t, ht⟩ := hslot_surj x (Finset.mem_filter.mpr ⟨hx, hadj⟩)
        let r0 : Fin d := π.symm t
        rw [Finset.sum_eq_single r0.val]
        · have hsr0 : slotN r0.val = some x := by simp [slotN, r0.isLt, r0, ht]
          simp [hsr0, wN, nbhdField]
        · intro r hr hne
          have hrd : r < d := Finset.mem_range.mp hr
          split_ifs with hsr
          · have hsr0 : slotN r0.val = some x := by simp [slotN, r0.isLt, r0, ht]
            exact absurd (hslotN_inj r hrd r0.val r0.isLt x hsr hsr0) hne
          · rfl
        · intro hnot; exact absurd (Finset.mem_range.mpr r0.isLt) hnot
      · simp only [nbhdField, hp.zero_of_not_adj v x hadj]
        refine Finset.sum_eq_zero fun r hr => ?_
        have hrd : r < d := Finset.mem_range.mp hr
        split_ifs with hsr
        · simp only [slotN, hrd, ↓reduceDIte] at hsr
          exact absurd (Finset.mem_filter.mp (hslot_mem _ x hsr)).2 hadj
        · rfl
    dsimp only at htel
    rw [hfd_eq] at htel
    -- Match linear sum with `∑ u ∈ S.erase v, p v u`
    have hlin_sum : (∑ m ∈ Finset.range d, match slotN m with | none => (0 : ℝ) | some _ => wN m) =
        ∑ u ∈ S.erase v, p v u := by
      have h1 : ∑ u ∈ S.erase v, p v u = ∑ u ∈ nbrs, p v u := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro u hu hnot
        simp only [Finset.mem_filter, hu, true_and] at hnot
        exact hp.zero_of_not_adj v u hnot
      rw [h1]
      let active : Finset ℕ := (Finset.range d).filter (fun m => (slotN m).isSome)
      have h2 : ∑ m ∈ Finset.range d, (match slotN m with | none => (0 : ℝ) | some _ => wN m) =
          ∑ m ∈ active, match slotN m with | none => (0 : ℝ) | some _ => wN m := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro m hm hnot
        have hnone : slotN m = none := by
          cases hsm : slotN m with
          | none => rfl
          | some x => exact absurd (Finset.mem_filter.mpr ⟨hm, by simp [hsm]⟩) hnot
        simp [hnone]
      rw [h2]
      refine Finset.sum_nbij (fun m => (slotN m).getD v) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_filter] at hm
        have hmd : m < d := Finset.mem_range.mp hm.1
        cases hsm : slotN m with
        | none => simp [hsm] at hm
        | some x =>
          simp only [slotN, hmd, ↓reduceDIte] at hsm
          simpa [slotN, hmd, hsm] using hslot_mem _ x hsm
      · intro m₁ hm₁ m₂ hm₂ heq
        rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
        have hm1d : m₁ < d := Finset.mem_range.mp hm₁.1
        have hm2d : m₂ < d := Finset.mem_range.mp hm₂.1
        cases hs1 : slotN m₁ with
        | none => simp [hs1] at hm₁
        | some x₁ =>
          cases hs2 : slotN m₂ with
          | none => simp [hs2] at hm₂
          | some x₂ =>
            simp [hs1, hs2] at heq; subst heq
            exact hslotN_inj m₁ hm1d m₂ hm2d x₁ hs1 hs2
      · intro x hx
        obtain ⟨t, ht⟩ := hslot_surj x hx
        let r0 : Fin d := π.symm t
        have hsr0 : slotN r0.val = some x := by simp [slotN, r0.isLt, r0, ht]
        exact ⟨r0.val, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr r0.isLt, by simp [hsr0]⟩), by simp [hsr0]⟩
      · intro m hm
        rw [Finset.mem_filter] at hm
        cases hsm : slotN m with
        | none => simp [hsm] at hm
        | some x => simp [wN, hsm]
    rw [hlin_sum] at htel
    have hproj := congrArg (projDir φ) htel
    rw [projDir_add, projDir_add, projDir_one] at hproj
    have hτ_cast : ((∑ u ∈ S.erase v, p v u : ℝ) : ℂ) / (d : ℂ) = (τ : ℂ) := by
      dsimp [τ]; push_cast; rw [div_eq_inv_mul]
    have hinv_cast : ((d : ℂ) ^ 2)⁻¹ = ((((d : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hτ_cast, hinv_cast, projDir_ofReal_mul, projDir_ofReal_mul, projDir_sum] at hproj
    rw [hproj]
    have hlin_ge : -l_p * τ ≤ τ * projDir φ (-(d : ℂ) / q) := by
      have : -l_p ≤ projDir φ (-(d : ℂ) / q) := by linarith
      have h1 := mul_le_mul_of_nonneg_left this hτ_nn
      linarith
    refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg (d : ℝ))))
    refine Finset.sum_le_sum fun r hr => by
      have hrd1 : r < d - 1 := Finset.mem_range.mp hr
      have hrd : r < d := by omega
      rw [projDir_sum]
      refine Finset.sum_le_sum fun m hm_mem => ?_
      have hrm : r < m := by have := (Finset.mem_Ico.mp hm_mem).1; omega
      have hmd : m < d := (Finset.mem_Ico.mp hm_mem).2
      simp only [hrm, hmd, and_self, ↓reduceDIte, pairWt, slotN, hrd]
      cases hsm : slot (π ⟨m, hmd⟩) with
      | none => simp [projDir_zero]
      | some i =>
        cases hsr : slot (π ⟨r, hrd⟩) with
        | none => simp [projDir_zero]
        | some j =>
          have hsm' : slotN m = some i := by simp [slotN, hmd, hsm]
          have hsr' : slotN r = some j := by simp [slotN, hrd, hsr]
          have hwm : wN m = p v i := by simp [wN, hsm']
          have hwr : wN r = p v j := by simp [wN, hsr']
          rw [hwm, hwr, projDir_ofReal_mul]
          have hiE := hslotN_elig m hmd i hsm'
          have hji : j ≠ i := fun h => ne_of_lt hrm (hslotN_inj r hrd m hmd j hsr' (h ▸ hsm'))
          have hjE := discEligible_erase (hslotN_elig r hrd j hsr') hji
          let T : Finset V := (Finset.range r).biUnion
            (fun t => match slotN t with | none => ∅ | some x => {x})
          have hT_card : T.card ≤ r := by
            calc T.card
                ≤ ∑ t ∈ Finset.range r, (match slotN t with | none => (∅ : Finset V) | some x => {x}).card :=
                  Finset.card_biUnion_le
              _ ≤ ∑ _t ∈ Finset.range r, 1 := by
                  apply Finset.sum_le_sum; intro t _; cases slotN t <;> simp
              _ = r := by simp
          have hT_elig : DiscEligibleSet G d (((S.erase v).erase i).erase j) T := by
            refine ⟨fun x hx => ?_, fun x hx => ?_⟩
            · rw [Finset.mem_biUnion] at hx
              obtain ⟨t, ht, hx'⟩ := hx
              have htr : t < r := Finset.mem_range.mp ht
              cases hst : slotN t with
              | none => simp [hst] at hx'
              | some y =>
                simp [hst] at hx'; subst hx'
                have hxi : x ≠ i := fun h => ne_of_lt (lt_trans htr hrm)
                  (hslotN_inj t (lt_trans htr hrd) m hmd x hst (h ▸ hsm'))
                have hxj : x ≠ j := fun h => ne_of_lt htr
                  (hslotN_inj t (lt_trans htr hrd) r hrd x hst (h ▸ hsr'))
                exact Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, hslotN_mem t (lt_trans htr hrd) x hst⟩⟩
            · rw [Finset.mem_biUnion] at hx
              obtain ⟨t, ht, hx'⟩ := hx
              have htr : t < r := Finset.mem_range.mp ht
              cases hst : slotN t with
              | none => simp [hst] at hx'
              | some y =>
                simp [hst] at hx'; subst hx'
                have hxi : x ≠ i := fun h => ne_of_lt (lt_trans htr hrm)
                  (hslotN_inj t (lt_trans htr hrd) m hmd x hst (h ▸ hsm'))
                have hxj : x ≠ j := fun h => ne_of_lt htr
                  (hslotN_inj t (lt_trans htr hrd) r hrd x hst (h ▸ hsr'))
                exact discEligible_erase (discEligible_erase (hslotN_elig t (lt_trans htr hrd) x hst) hxi) hxj
          have hA_01 : ∀ x ∈ T,
              0 ≤ (∑ t ∈ Finset.range r, if slotN t = some x then wN t else 0) ∧
              (∑ t ∈ Finset.range r, if slotN t = some x then wN t else 0) ≤ 1 := by
            intro x hx
            rw [Finset.mem_biUnion] at hx
            obtain ⟨t0, ht0, hx'⟩ := hx
            have ht0r : t0 < r := Finset.mem_range.mp ht0
            cases hst0 : slotN t0 with
            | none => simp [hst0] at hx'
            | some y =>
              simp [hst0] at hx'; subst hx'
              rw [Finset.sum_eq_single t0]
              · simp [hst0, wN, hp.nonneg v x, hp.le_one v x]
              · intro t ht hne
                split_ifs with hst
                · exact absurd (hslotN_inj t (lt_trans (Finset.mem_range.mp ht) hrd) t0 (lt_trans ht0r hrd) x hst hst0) hne
                · rfl
              · intro hnot; exact absurd ht0 hnot
          have hA_supp : ∀ x ∈ ((S.erase v).erase i).erase j, x ∉ T →
              (∑ t ∈ Finset.range r, if slotN t = some x then wN t else 0) = 0 := by
            intro x _ hxT
            refine Finset.sum_eq_zero fun t ht => ?_
            split_ifs with hst
            · apply absurd _ hxT
              rw [Finset.mem_biUnion]
              exact ⟨t, ht, by simp [hst]⟩
            · rfl
          have hcb := hcurv r hrd1 i hiE j hjE T hT_elig hT_card
            (fun x => ∑ t ∈ Finset.range r, if slotN t = some x then wN t else 0) hA_01 hA_supp
          exact mul_le_mul_of_nonneg_left hcb
            (mul_nonneg (mul_nonneg (hp.nonneg v i) (hp.nonneg v j)) (hp.beta_nonneg i j))
  -- Average `hperm_lb` over all `π : Equiv.Perm (Fin d)` using `perm_pair_avg`!
  have hpair_sum : ∑ a : Fin d, ∑ c ∈ Finset.univ.erase a, pairWt a c =
      ∑ i ∈ S.erase v, ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j := by
    have hR_nbrs : ∑ i ∈ S.erase v, ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j =
        ∑ i ∈ nbrs, ∑ j ∈ nbrs.erase i, p v i * p v j * beta p i j := by
      have hin : ∀ i ∈ S.erase v,
          ∑ j ∈ (S.erase v).erase i, p v i * p v j * beta p i j =
          ∑ j ∈ nbrs.erase i, p v i * p v j * beta p i j := by
        intro i _; symm
        apply Finset.sum_subset (Finset.erase_subset_erase i (Finset.filter_subset _ _))
        intro j hj hnot
        rw [Finset.mem_erase] at hj hnot
        have hna : ¬ G.Adj v j := fun hadj => hnot ⟨hj.1, Finset.mem_filter.mpr ⟨hj.2, hadj⟩⟩
        rw [hp.zero_of_not_adj v j hna, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl hin]; symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      simp only [Finset.mem_filter, hi, true_and] at hnot
      exact Finset.sum_eq_zero fun j _ => by rw [hp.zero_of_not_adj v i hnot, zero_mul, zero_mul]
    rw [hR_nbrs]
    let active : Finset (Fin d) := Finset.univ.filter (fun a : Fin d => (slot a).isSome)
    have hL_act : ∑ a : Fin d, ∑ c ∈ Finset.univ.erase a, pairWt a c =
        ∑ a ∈ active, ∑ c ∈ active.erase a, pairWt a c := by
      have hin : ∀ a : Fin d, ∑ c ∈ Finset.univ.erase a, pairWt a c =
          ∑ c ∈ active.erase a, pairWt a c := by
        intro a; symm
        apply Finset.sum_subset (Finset.erase_subset_erase a (Finset.filter_subset _ _))
        intro c hc hnot
        rw [Finset.mem_erase] at hc hnot
        have hnone : slot c = none := by
          cases hsc : slot c with
          | none => rfl
          | some y => exact absurd ⟨hc.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsc]⟩⟩ hnot
        dsimp [pairWt]; rw [hnone]; cases slot a <;> rfl
      rw [Finset.sum_congr rfl (fun a _ => hin a)]; symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro a _ hnot
      have hnone : slot a = none := by
        cases hsa : slot a with
        | none => rfl
        | some y => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hsa]⟩) hnot
      exact Finset.sum_eq_zero fun c _ => by dsimp [pairWt]; rw [hnone]
    rw [hL_act]
    refine Finset.sum_nbij (fun a => (slot a).getD v) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha
      cases hsa : slot a with
      | none => simp [hsa] at ha
      | some x => simpa [hsa] using hslot_mem a x hsa
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
      cases hs1 : slot a₁ with
      | none => simp [hs1] at ha₁
      | some x₁ =>
        cases hs2 : slot a₂ with
        | none => simp [hs2] at ha₂
        | some x₂ =>
          simp [hs1, hs2] at heq; subst heq
          exact hslot_inj a₁ a₂ x₁ hs1 hs2
    · intro x hx
      obtain ⟨a, ha⟩ := hslot_surj x hx
      exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ha]⟩), by simp [ha]⟩
    · intro a ha
      rw [Finset.mem_filter] at ha
      cases hsa : slot a with
      | none => simp [hsa] at ha
      | some x =>
        simp only [Option.getD_some]
        refine Finset.sum_nbij (fun c => (slot c).getD v) ?_ ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_erase, Finset.mem_filter] at hc
          cases hsc : slot c with
          | none => simp [hsc] at hc
          | some y =>
            simp only [Option.getD_some]
            exact Finset.mem_erase.mpr ⟨fun h => hc.1 (hslot_inj c a y hsc (h ▸ hsa)), hslot_mem c y hsc⟩
        · intro c₁ hc₁ c₂ hc₂ heq
          rw [Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hc₁ hc₂
          cases hs1 : slot c₁ with
          | none => simp [hs1] at hc₁
          | some y₁ =>
            cases hs2 : slot c₂ with
            | none => simp [hs2] at hc₂
            | some y₂ =>
              simp [hs1, hs2] at heq; subst heq
              exact hslot_inj c₁ c₂ y₁ hs1 hs2
        · intro y hy
          rw [Finset.mem_coe, Finset.mem_erase] at hy
          obtain ⟨c, hc⟩ := hslot_surj y hy.2
          refine ⟨c, Finset.mem_coe.mpr (Finset.mem_erase.mpr
            ⟨fun h => hy.1 (Option.some.inj (hc.symm.trans (h ▸ hsa))),
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hc]⟩⟩), by simp [hc]⟩
        · intro c hc
          rw [Finset.mem_erase, Finset.mem_filter] at hc
          cases hsc : slot c with
          | none => simp [hsc] at hc
          | some y => simp [pairWt, hsa, hsc]
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin d)) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin d)⟩
  have hR : projDir φ (delRatio G p q S v) =
      (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ *
        ∑ _π : Equiv.Perm (Fin d), projDir φ (delRatio G p q S v) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hR]
  calc Real.cos φ - l_p * τ + γ * discLambda p d S v
      = (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ *
          ∑ π : Equiv.Perm (Fin d), (Real.cos φ - l_p * τ +
            ((d : ℝ) ^ 2)⁻¹ * ∑ r ∈ Finset.range (d - 1), ∑ m ∈ Finset.Ico (r + 1) d,
              (if hrm : r < m ∧ m < d then pairWt (π ⟨m, hrm.2⟩) (π ⟨r, lt_trans hrm.1 hrm.2⟩) * g r else 0)) := by
        symm
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_add, inv_mul_cancel_left₀ hperm_pos.ne']
        congr 1
        dsimp [γ]
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹,
          mul_assoc, Finset.sum_comm, Finset.mul_sum, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrd1 : r < d - 1 := Finset.mem_range.mp hr
        rw [Finset.sum_comm, Finset.mul_sum]
        have heach : ∀ m ∈ Finset.Ico (r + 1) d,
            (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ *
              ∑ π : Equiv.Perm (Fin d),
                (if hrm : r < m ∧ m < d then pairWt (π ⟨m, hrm.2⟩) (π ⟨r, lt_trans hrm.1 hrm.2⟩) * g r else 0) =
            discLambda p d S v * g r := by
          intro m hm_mem
          have hrm : r < m := by have := (Finset.mem_Ico.mp hm_mem).1; omega
          have hmd : m < d := (Finset.mem_Ico.mp hm_mem).2
          simp only [hrm, hmd, and_self, ↓reduceDIte]
          rw [← Finset.sum_mul, ← mul_assoc]
          have hne : (⟨m, hmd⟩ : Fin d) ≠ ⟨r, lt_trans hrm hmd⟩ := by
            intro h; exact absurd (congrArg Fin.val h) (ne_of_gt hrm)
          have hpavg := perm_pair_avg pairWt hne
          rw [Fintype.card_fin, hpair_sum] at hpavg
          rw [hpavg]; rfl
        rw [Finset.sum_congr rfl heach, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        have hsub_eq : d - (r + 1) = d - 1 - r := by omega
        rw [hsub_eq]; ring
    _ ≤ (Fintype.card (Equiv.Perm (Fin d)) : ℝ)⁻¹ *
          ∑ _π : Equiv.Perm (Fin d), projDir φ (delRatio G p q S v) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => hperm_lb π)
          (inv_nonneg.mpr hperm_pos.le)

end DiscreteSecondOrder

end ChromaticZeros
