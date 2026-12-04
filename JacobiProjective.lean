module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import JacobiDiagonalControls
public import Mathlib.Data.Nat.Choose.Basic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiProjective

open Polynomial

/-- The first-order operator after the substitution x = y/(1+y). -/
noncomputable def step (a b : ℝ) (p : ℝ[X]) : ℝ[X] :=
  X * (1+X) * p.derivative + (C a + C b * X) * p

theorem step_at_negOne (a b : ℝ) (p : ℝ[X]) :
    (step a b p).eval (-1) = (a-b)*p.eval (-1) := by
  simp [step, sub_eq_add_neg]

theorem step_at_zero (a b : ℝ) (p : ℝ[X]) :
    (step a b p).eval 0 = a*p.eval 0 := by
  simp [step]

theorem step_at_root {a b r : ℝ} {p : ℝ[X]} (hr : p.eval r = 0) :
    (step a b p).eval r = r*(1+r)*p.derivative.eval r := by
  simp [step, hr]

private theorem step_pole_once (a b : ℝ) (p : ℝ[X]) :
    step a b ((1+X)*p) = (1+X)*step a (b+1) p := by
  simp [step, derivative_mul, map_add]
  ring

/-- Extract a boundary root at y = -1 with any multiplicity before counting the open gaps. -/
theorem step_pole (a b : ℝ) (m : ℕ) (p : ℝ[X]) :
    step a b ((1+X)^m*p) = (1+X)^m*step a (b+m) p := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, step_pole_once, ih]
    simp only [Nat.cast_succ]
    rw [show b+1+(m : ℝ) = b+((m : ℝ)+1) by ring]
    ring

private theorem exists_root_between {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (h : p.eval a * p.eval b < 0) :
    ∃ r ∈ Set.Ioo a b, p.eval r = 0 := by
  have hin : (0 : ℝ) ∈ p.eval '' Set.Icc a b := by
    rcases le_or_gt (p.eval a) 0 with ha | ha
    · have hb : 0 ≤ p.eval b := by
        by_contra! hb
        exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos ha hb.le)) h
      exact intermediate_value_Icc hab.le p.differentiable.continuous.continuousOn ⟨ha,hb⟩
    · have hb : p.eval b ≤ 0 := by
        by_contra! hb
        exact (not_lt_of_ge (mul_nonneg ha.le hb.le)) h
      exact intermediate_value_Icc' hab.le p.differentiable.continuous.continuousOn ⟨hb,ha.le⟩
  obtain ⟨r,⟨hl,hr⟩,hz⟩ := hin
  change p.eval r = 0 at hz
  have hneL : a ≠ r := by
    intro he
    rw [he,hz,zero_mul] at h
    exact (lt_irrefl _) h
  have hneR : r ≠ b := by
    intro he
    rw [← he,hz,mul_zero] at h
    exact (lt_irrefl _) h
  exact ⟨r,⟨lt_of_le_of_ne hl hneL, lt_of_le_of_ne hr hneR⟩,hz⟩

/-- Opposite signs on successive gaps account for all roots once there are at least
as many gaps as the degree. In particular all roots are below a common node bound. -/
theorem splits_and_roots_lt_of_alternating_values {p : ℝ[X]} {n : ℕ}
    (hdeg : p.natDegree ≤ n)
    (points : Fin (n+1) → ℝ) (hmono : StrictMono points)
    (hflip : ∀ i : Fin n, p.eval (points i.castSucc) * p.eval (points i.succ) < 0)
    {bound : ℝ} (hbound : ∀ i, points i ≤ bound) :
    p.Splits ∧ ∀ r ∈ p.roots, r < bound := by
  classical
  by_cases hp : p = 0
  · simp [hp]
  choose root hgap hz using (fun i : Fin n =>
    exists_root_between (hmono i.castSucc_lt_succ) (hflip i))
  have hroots : StrictMono root := by
    intro i j hij
    have hij' : i.succ ≤ j.castSucc := by
      change i.val+1 ≤ j.val
      exact hij
    exact (hgap i).2.trans_le ((hmono.monotone hij').trans (hgap j).1.le)
  have hsub : Finset.univ.image root ⊆ p.roots.toFinset := by
    intro r hr
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hr
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (hz i))
  have hcard := Finset.card_le_card hsub
  have himg : (Finset.univ.image root).card = n := by
    rw [Finset.card_image_of_injective _ hroots.injective, Finset.card_univ, Fintype.card_fin]
  have hlow : n ≤ p.roots.card :=
    (himg ▸ hcard).trans (Multiset.toFinset_card_le p.roots)
  have heq : Finset.univ.image root = p.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by
      rw [himg]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hdeg))
  refine ⟨splits_iff_card_roots.mpr (le_antisymm (card_roots' p) (hdeg.trans hlow)), ?_⟩
  intro r hr
  have hr' := Multiset.mem_toFinset.mpr hr
  rw [← heq] at hr'
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hr'
  exact (hgap i).2.trans_le (hbound i.succ)

/-- Opposite signs on each of the degree-many successive gaps force splitting. -/
theorem splits_of_alternating_values {p : ℝ[X]} {n : ℕ} (hdeg : p.natDegree = n)
    (points : Fin (n+1) → ℝ) (hmono : StrictMono points)
    (hflip : ∀ i : Fin n, p.eval (points i.castSucc) * p.eval (points i.succ) < 0) :
    p.Splits :=
  (splits_and_roots_lt_of_alternating_values hdeg.le points hmono hflip
    (fun i => hmono.monotone (Fin.le_last i))).1

end JacobiProjective

namespace JacobiProjective

open Polynomial
open scoped BigOperators

noncomputable def nodeProduct (s : Finset ℝ) : ℝ[X] :=
  ∏ r ∈ s, (X - C r)

/-- The numerator of a sum of simple fractions with the given nodes. -/
noncomputable def cofactorSum (s : Finset ℝ) (weights : ℝ → ℝ) : ℝ[X] := by
  classical
  exact ∑ r ∈ s, C (weights r) * nodeProduct (s.erase r)

theorem nodeProduct_eval (s : Finset ℝ) (x : ℝ) :
    (nodeProduct s).eval x = ∏ r ∈ s, (x-r) := by
  simp [nodeProduct, eval_prod]

theorem cofactorSum_at_node (s : Finset ℝ) (weights : ℝ → ℝ) {r : ℝ} (hr : r ∈ s) :
    (cofactorSum s weights).eval r =
      weights r * ∏ q ∈ s.erase r, (r-q) := by
  classical
  unfold cofactorSum
  change evalRingHom r _ = _
  rw [map_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, nodeProduct_eval]
  apply Finset.sum_eq_single_of_mem r hr
  intro q _ hqr
  have hh : r ∈ s.erase q := Finset.mem_erase.mpr ⟨Ne.symm hqr,hr⟩
  rw [← Finset.mul_prod_erase _ _ hh, sub_self, zero_mul, mul_zero]

theorem adjacent_cofactor_signs (s : Finset ℝ) (weights : ℝ → ℝ)
    {r t : ℝ} (hr : r ∈ s) (ht : t ∈ s) (hrt : r < t)
    (hw : ∀ q ∈ s, 0 < weights q)
    (hgap : ∀ q ∈ s, q ≤ r ∨ t ≤ q) :
    (cofactorSum s weights).eval r * (cofactorSum s weights).eval t < 0 := by
  classical
  have hr' : r ∈ s.erase t := Finset.mem_erase.mpr ⟨hrt.ne,hr⟩
  have ht' : t ∈ s.erase r := Finset.mem_erase.mpr ⟨hrt.ne',ht⟩
  rw [cofactorSum_at_node s weights hr, cofactorSum_at_node s weights ht]
  have hs : (s.erase t).erase r = (s.erase r).erase t := by
    ext q
    simp only [Finset.mem_erase]
    exact and_left_comm
  rw [← Finset.mul_prod_erase _ _ ht', ← Finset.mul_prod_erase _ _ hr', hs]
  let rem := (s.erase r).erase t
  change
    (weights r * ((r-t) * ∏ q ∈ rem, (r-q))) *
      (weights t * ((t-r) * ∏ q ∈ rem, (t-q))) < 0
  have hprod : 0 < ∏ q ∈ rem, (r-q)*(t-q) := by
    apply Finset.prod_pos
    intro q hq
    have htq := Finset.mem_erase.mp hq
    have hrq := Finset.mem_erase.mp htq.2
    rcases hgap q hrq.2 with h | h
    · have hq' := lt_of_le_of_ne h hrq.1
      exact mul_pos (sub_pos.mpr hq') (sub_pos.mpr (hq'.trans hrt))
    · have hq' := lt_of_le_of_ne h htq.1.symm
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (hrt.trans hq')) (sub_neg.mpr hq')
  rw [Finset.prod_mul_distrib] at hprod
  have heq :
      (weights r * ((r-t) * ∏ q ∈ rem, (r-q))) *
        (weights t * ((t-r) * ∏ q ∈ rem, (t-q))) =
      (r-t) * ((t-r) * ((weights r * weights t) *
        ((∏ q ∈ rem, (r-q)) * (∏ q ∈ rem, (t-q))))) := by ring
  rw [heq]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hrt)
    (mul_pos (sub_pos.mpr hrt) (mul_pos (mul_pos (hw r hr) (hw t ht)) hprod))

theorem cofactorSum_degree_le (s : Finset ℝ) (weights : ℝ → ℝ) :
    (cofactorSum s weights).natDegree ≤ s.card-1 := by
  classical
  unfold cofactorSum
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r hr
  have h := Polynomial.natDegree_mul_le
    (p := C (weights r)) (q := nodeProduct (s.erase r))
  simp only [natDegree_C, zero_add] at h
  exact h.trans (by
    unfold nodeProduct
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem hr])

theorem cofactorSum_eval_off_nodes (s : Finset ℝ) (weights : ℝ → ℝ) {x : ℝ}
    (hx : x ∉ s) :
    (cofactorSum s weights).eval x =
      (nodeProduct s).eval x * ∑ r ∈ s, weights r/(x-r) := by
  classical
  unfold cofactorSum
  change evalRingHom x _ = _
  rw [map_sum, Finset.mul_sum]
  simp only [coe_evalRingHom, eval_mul, eval_C, nodeProduct_eval]
  apply Finset.sum_congr rfl
  intro r hr
  have hne : x-r ≠ 0 := sub_ne_zero.mpr (fun h => hx (h ▸ hr))
  rw [← Finset.mul_prod_erase _ _ hr]
  field_simp

/-- Positive weighted cofactors have one new root in every open node gap. -/
theorem cofactorSum_splits_and_roots_lt (s : Finset ℝ) (weights : ℝ → ℝ)
    (hs : s.Nonempty) (hw : ∀ r ∈ s, 0 < weights r)
    {bound : ℝ} (hbound : ∀ r ∈ s, r ≤ bound) :
    (cofactorSum s weights).Splits ∧
      ∀ r ∈ (cofactorSum s weights).roots, r < bound := by
  let n := s.card-1
  have hn : s.card = n+1 := by
    dsimp [n]
    exact (Nat.sub_add_cancel (Finset.card_pos.mpr hs)).symm
  let pts := s.orderEmbOfFin hn
  refine splits_and_roots_lt_of_alternating_values (cofactorSum_degree_le s weights)
    pts pts.strictMono ?_ (fun i => hbound _ (s.orderEmbOfFin_mem hn i))
  intro i
  refine adjacent_cofactor_signs s weights
    (s.orderEmbOfFin_mem hn _) (s.orderEmbOfFin_mem hn _) (pts.strictMono i.castSucc_lt_succ) hw ?_
  intro r hr
  have hrep : r ∈ Set.range pts := by simpa [pts, s.range_orderEmbOfFin hn] using hr
  obtain ⟨j,rfl⟩ := hrep
  rcases le_or_gt j i.castSucc with h | h
  · exact Or.inl (pts.monotone h)
  · exact Or.inr (pts.monotone (show i.succ ≤ j from h))

end JacobiProjective

namespace JacobiProjective

open Polynomial
open scoped BigOperators

private noncomputable def augmented (p : ℝ[X]) : ℝ[X] := X*(1+X)*p

private theorem augmented_eq_factors (p : ℝ[X]) :
    augmented p = (X-C 0)*(X-C (-1))*p := by
  simp [augmented, sub_eq_add_neg, add_comm]

private theorem augmented_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : augmented p ≠ 0 := by
  rw [augmented_eq_factors]
  exact mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hp

private theorem augmented_splits {p : ℝ[X]} (hp : p.Splits) : (augmented p).Splits := by
  rw [augmented_eq_factors]
  exact ((Splits.X_sub_C _).mul (Splits.X_sub_C _)).mul hp

private theorem augmented_roots {p : ℝ[X]} (hp : p ≠ 0) :
    (augmented p).roots = ({0, -1} : Multiset ℝ) + p.roots := by
  rw [augmented_eq_factors,
    roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)) hp),
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl

private theorem step_eval_eq_augmented_derivative (a b x : ℝ) (p : ℝ[X]) :
    (step a b p).eval x =
      (augmented p).derivative.eval x + ((a-1)*(1+x)+(b-a-1)*x)*p.eval x := by
  simp [step, augmented, derivative_mul]
  ring

private noncomputable def poleWeights (a b : ℝ) (F : ℝ[X]) (r : ℝ) : ℝ := by
  classical
  exact (F.roots.count r : ℝ) + (if r=0 then a-1 else 0) +
    (if r= -1 then b-a-1 else 0)

private theorem poleWeights_pos {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (F : ℝ[X]) {r : ℝ} (hr : r ∈ F.roots.toFinset) :
    0 < poleWeights a b F r := by
  classical
  have hn : (1 : ℝ) ≤ (F.roots.count r : ℝ) := by
    exact_mod_cast (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr))
  by_cases h₀ : r = 0
  · have h₁ : r ≠ -1 := by rw [h₀]; norm_num
    simp only [poleWeights, ite_eq_left h₀, ite_eq_right h₁, add_zero]
    linarith
  · by_cases h₁ : r = -1
    · simp only [poleWeights, ite_eq_right h₀, ite_eq_left h₁, add_zero]
      linarith
    · simp only [poleWeights, ite_eq_right h₀, ite_eq_right h₁, add_zero]
      linarith

private theorem weighted_reciprocal_sum (a b : ℝ) (F : ℝ[X]) (x : ℝ)
    (h₀ : (0 : ℝ) ∈ F.roots.toFinset) (h₁ : (-1 : ℝ) ∈ F.roots.toFinset) :
    ∑ r ∈ F.roots.toFinset, poleWeights a b F r/(x-r) =
      (F.roots.map fun r => 1/(x-r)).sum + (a-1)/x+(b-a-1)/(1+x) := by
  classical
  simp only [poleWeights, add_div, Finset.sum_add_distrib, ite_div, zero_div]
  rw [Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left h₀, ite_eq_left h₁]
  simp only [sub_zero, sub_neg_eq_add, add_comm x 1]
  congr 2
  rw [Finset.sum_multiset_map_count]
  exact Finset.sum_congr rfl fun r _ => by simp [nsmul_eq_mul, div_eq_mul_inv]

private noncomputable def retainedRoots (F : ℝ[X]) : Multiset ℝ := by
  classical
  exact F.roots - F.roots.toFinset.val

private theorem retainedRoots_add_nodes (F : ℝ[X]) :
    retainedRoots F + F.roots.toFinset.val = F.roots := by
  classical
  exact tsub_add_cancel_of_le (Multiset.dedup_le _)

private noncomputable def retained (F : ℝ[X]) : ℝ[X] :=
  C F.leadingCoeff * ((retainedRoots F).map (X-C ·)).prod

private theorem retained_mul_nodeProduct {F : ℝ[X]} (hF : F.Splits) :
    retained F * nodeProduct F.roots.toFinset = F := by
  rw [retained, nodeProduct, Finset.prod, mul_assoc, ← Multiset.prod_add, ← Multiset.map_add,
    retainedRoots_add_nodes, ← hF.eq_prod_roots]

private theorem step_eq_retained_mul (a b : ℝ) {p : ℝ[X]}
    (hp : p ≠ 0) (hps : p.Splits) :
    step a b p = retained (augmented p) *
      cofactorSum (augmented p).roots.toFinset (poleWeights a b (augmented p)) := by
  classical
  let F := augmented p
  let s := F.roots.toFinset
  let Q := nodeProduct s
  let W := cofactorSum s (poleWeights a b F)
  have hF := augmented_ne_zero hp
  have hFs := augmented_splits hps
  have h0 : (0 : ℝ) ∈ s := by simp [s, F, augmented_roots hp]
  have h1 : (-1 : ℝ) ∈ s := by simp [s, F, augmented_roots hp]
  have hid : Q*step a b p = F*W := by
    apply Polynomial.funext
    intro x
    simp only [eval_mul]
    by_cases hx : x ∈ s
    · have hfx : F.eval x = 0 :=
        (mem_roots hF).mp (Multiset.mem_toFinset.mp hx)
      have hqx : Q.eval x = 0 := by
        rw [show Q = nodeProduct s from rfl, nodeProduct_eval, ← Finset.mul_prod_erase _ _ hx]
        simp
      rw [hfx,hqx,zero_mul,zero_mul]
    · have hfx : F.eval x ≠ 0 := by
        intro hx'
        exact hx (Multiset.mem_toFinset.mpr ((mem_roots hF).mpr hx'))
      have hx0 : x ≠ 0 := fun h => hx (h ▸ h0)
      have hx1 : 1+x ≠ 0 := by
        intro h
        have h' : x = -1 := by linarith
        exact hx (h' ▸ h1)
      have hFe : F.eval x = x*(1+x)*p.eval x := by simp [F, augmented]
      have hder := hFs.eval_derivative_eq_eval_mul_sum hfx
      rw [show W = cofactorSum s (poleWeights a b F) from rfl,
        cofactorSum_eval_off_nodes s _ hx, weighted_reciprocal_sum a b F x h0 h1,
        step_eval_eq_augmented_derivative]
      change Q.eval x *
        (F.derivative.eval x + ((a-1)*(1+x)+(b-a-1)*x)*p.eval x) = _
      rw [hder, hFe]
      field_simp
      ring
  have hQ : Q ≠ 0 := (monic_prod_X_sub_C id s).ne_zero
  apply mul_left_cancel₀ hQ
  calc
    Q * step a b p = F * W := hid
    _ = Q * (retained F * W) := by
      have hfac : retained F * Q = F := retained_mul_nodeProduct hFs
      calc
        F * W = (retained F * Q) * W := congrArg (fun z => z * W) hfac.symm
        _ = _ := by ring

/-- The first-order projective operator preserves splitting with all roots negative.
Repeated input roots are retained with their exact product multiplicities. -/
theorem step_splits_negative {a b : ℝ} {p : ℝ[X]} (ha : 0 < a) (hab : a < b)
    (hp : p.Splits) (hneg : ∀ r ∈ p.roots, r < 0) :
    (step a b p).Splits ∧ ∀ r ∈ (step a b p).roots, r < 0 := by
  classical
  by_cases hp₀ : p = 0
  · simp [step, hp₀]
  let F := augmented p
  let s := F.roots.toFinset
  let W := cofactorSum s (poleWeights a b F)
  have h0 : (0 : ℝ) ∈ s := by simp [s, F, augmented_roots hp₀]
  have hs : ∀ r ∈ s, r ≤ 0 := by
    intro r hr
    have hm : r ∈ F.roots := Multiset.mem_toFinset.mp hr
    rw [show F = augmented p from rfl, augmented_roots hp₀, Multiset.mem_add] at hm
    rcases hm with hm | hm
    · simp at hm
      rcases hm with rfl | rfl <;> norm_num
    · exact (hneg r hm).le
  obtain ⟨hWs, hWneg⟩ := cofactorSum_splits_and_roots_lt s (poleWeights a b F)
    ⟨0,h0⟩ (fun _ hr => poleWeights_pos ha hab F hr) hs
  have hre : step a b p = retained F * W := step_eq_retained_mul a b hp₀ hp
  have hE : (retained F).Splits := by
    unfold retained
    apply (Splits.C _).mul
    apply Splits.multisetProd
    intro q hq
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hq
    exact Splits.X_sub_C r
  rw [hre]
  refine ⟨hE.mul hWs, ?_⟩
  by_cases hE₀ : retained F = 0
  · simp [hE₀]
  by_cases hW₀ : W = 0
  · simp [hW₀]
  rw [roots_mul (mul_ne_zero hE₀ hW₀)]
  have hC : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (augmented_ne_zero hp₀)
  intro r hr
  rcases Multiset.mem_add.mp hr with hr | hr
  · have hret : (retained F).roots = retainedRoots F := by
      unfold retained
      rw [roots_C_mul _ hC, roots_multiset_prod_X_sub_C]
    rw [hret] at hr
    have hrF : r ∈ F.roots := Multiset.mem_of_le tsub_le_self hr
    have hle := hs r (Multiset.mem_toFinset.mpr hrF)
    refine lt_of_le_of_ne hle ?_
    rintro rfl
    have hcount : F.roots.count 0 = 1 := by
      rw [show F = augmented p from rfl, augmented_roots hp₀, Multiset.count_add]
      have hnone : (0 : ℝ) ∉ p.roots := fun h => lt_irrefl _ (hneg _ h)
      simp [Multiset.count_eq_zero_of_notMem hnone]
    have hc := congrArg (Multiset.count (0 : ℝ)) (retainedRoots_add_nodes F)
    rw [Multiset.count_add, hcount] at hc
    have hh : 0 < F.roots.toFinset.val.count 0 :=
      Multiset.count_pos.mpr (Finset.mem_val.mpr h0)
    have ht : 0 < (retainedRoots F).count 0 := Multiset.count_pos.mpr hr
    omega
  · exact hWneg r hr

end JacobiProjective

namespace JacobiProjective

open Polynomial JacobiDiagonalControls

/-- Coefficients in the binomial basis associated to the projective substitution. -/
noncomputable def binomialLift (top lower : ℕ) (p : ℝ[X]) : ℝ :=
  p.sum fun i c => c * (top.choose (lower+i) : ℝ)

theorem binomialLift_add (top lower : ℕ) (p q : ℝ[X]) :
    binomialLift top lower (p+q) = binomialLift top lower p + binomialLift top lower q := by
  unfold binomialLift
  rw [Polynomial.sum_add_index]
  · intro i; exact zero_mul _
  · intro i a b; exact add_mul _ _ _

theorem binomialLift_monomial (top lower i : ℕ) (c : ℝ) :
    binomialLift top lower (monomial i c) = c * (top.choose (lower+i) : ℝ) := by
  unfold binomialLift
  rw [sum_monomial_index]
  exact zero_mul _

private theorem choose_linear (top low : ℕ) :
    ((top : ℝ) - low) * (top.choose low : ℝ) =
      ((low : ℝ)+1) * (top.choose (low+1) : ℝ) := by
  by_cases ht : low ≤ top
  · exact_mod_cast (by
      rw [← Nat.cast_sub ht]
      norm_cast
      exact ((Nat.choose_succ_right_eq top low).trans (Nat.mul_comm _ _)).symm.trans
        (Nat.mul_comm _ _) :
      ((top : ℝ) - low) * (top.choose low : ℝ) =
        ((low : ℝ)+1) * (top.choose (low+1) : ℝ))
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge ht),
      Nat.choose_eq_zero_of_lt ((lt_of_not_ge ht).trans (Nat.lt_succ_self low))]
    simp

theorem step_add (a b : ℝ) (p q : ℝ[X]) :
    step a b (p+q) = step a b p + step a b q := by
  simp [step, mul_add]
  ring

private theorem step_monomial (a b c : ℝ) (i : ℕ) :
    step a b (monomial i c) =
      monomial i ((i+a)*c) + monomial (i+1) ((i+b)*c) := by
  have h : X * (monomial i c).derivative = monomial i ((i : ℝ)*c) := by
    cases i with
    | zero => simp
    | succ i =>
      rw [derivative_monomial_succ, X_mul_monomial, Nat.cast_succ, mul_comm]
  rw [step, mul_comm X (1+X), mul_assoc, h, add_mul, one_mul, X_mul_monomial,
    add_mul, mul_assoc, X_mul_monomial, C_mul_monomial, C_mul_monomial,
    add_add_add_comm, ← map_add, ← map_add, add_mul, add_mul]

/-- Multiplication by the series index plus a shift in the binomial representation. -/
theorem binomialLift_step (top lower : ℕ) (c : ℝ) (p : ℝ[X]) :
    binomialLift top lower (step (1+c) ((lower : ℝ)+1) p) =
      ((top : ℝ) - lower + 1 + c) * binomialLift top lower p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [step_add, binomialLift_add, hp, hq, binomialLift_add, mul_add]
  | monomial i a =>
    rw [step_monomial, binomialLift_add]
    simp only [binomialLift_monomial]
    have hh := choose_linear top (lower+i)
    simp only [Nat.cast_add] at hh
    rw [← Nat.add_assoc]
    linear_combination -a*hh

/-- Pascal's rule converts the difference in the diagonal index to an adjacent lower basis. -/
theorem binomialLift_pascal (top lower : ℕ) (p : ℝ[X]) :
    binomialLift (top+1) (lower+1) p =
      binomialLift top lower p + binomialLift top (lower+1) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [binomialLift_add, hp, hq]
    ring
  | monomial i a =>
    simp only [binomialLift_monomial]
    rw [show lower+1+i = (lower+i)+1 by omega, Nat.choose_succ_succ, Nat.cast_add, mul_add]

/-- Representation of the k-th projective numerator with index k−1. -/
noncomputable def projective (u : ℝ) : ℕ → ℝ[X] :=
  Nat.rec (monomial 0 (1+u) + monomial 1 2)
    (fun m p => step 1 ((m : ℝ)+3) (step (1+u) ((m : ℝ)+3) p))

theorem projective_zero (u : ℝ) :
    projective u 0 = monomial 0 (1+u) + monomial 1 2 := rfl

theorem projective_succ (u : ℝ) (m : ℕ) :
    projective u (m+1) = step 1 ((m : ℝ)+3) (step (1+u) ((m : ℝ)+3) (projective u m)) := rfl

theorem projective_step_splits {u : ℝ} {m : ℕ} (hu : 0 ≤ u) (hmargin : u < (m : ℝ)+2)
    (hp : (projective u m).Splits) (hneg : ∀ r ∈ (projective u m).roots, r < 0) :
    (projective u (m+1)).Splits ∧ ∀ r ∈ (projective u (m+1)).roots, r < 0 := by
  obtain ⟨h₁,h₂⟩ :=
    step_splits_negative (a := 1+u) (b := (m : ℝ)+3) (by linarith) (by linarith) hp hneg
  have hm : (0 : ℝ) ≤ m := by positivity
  exact step_splits_negative (a := 1) (b := (m : ℝ)+3) (by norm_num) (by linarith) h₁ h₂

theorem all_projective_from_rank_two {u : ℝ} (hu : 0 ≤ u) (h₃ : u < 3)
    (hbase : (projective u 1).Splits)
    (hneg : ∀ r ∈ (projective u 1).roots, r < 0) (k : ℕ) :
    (projective u (k+1)).Splits ∧ ∀ r ∈ (projective u (k+1)).roots, r < 0 := by
  induction k with
  | zero => exact ⟨hbase, hneg⟩
  | succ k ih =>
    have hn : (0 : ℝ) ≤ k := by positivity
    have hm : u < ((k+1 : ℕ) : ℝ)+2 := by rw [Nat.cast_succ]; linarith
    exact projective_step_splits hu hm ih.1 ih.2

private theorem lift_lt_lower {top lower : ℕ} (h : top < lower) (p : ℝ[X]) :
    binomialLift top lower p = 0 := by
  unfold binomialLift Polynomial.sum
  apply Finset.sum_eq_zero
  intro i _
  change p.coeff i * (top.choose (lower+i) : ℝ) = 0
  rw [Nat.choose_eq_zero_of_lt (show top < lower+i by omega)]
  simp

/-- The projective polynomials reproduce every entry in the literal source diagonal. -/
theorem diagonal_eq_binomialLift (u : ℝ) (m n : ℕ) :
    diagonal u (m+1) n = binomialLift (n+(m+1)) (m+2) (projective u m) := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => exact (lift_lt_lower (by decide) _).symm
    | succ n ih =>
      change diagonal u 1 n + ((n+1 : ℕ) : ℝ)*(((n+1 : ℕ) : ℝ)+u)*1 =
        binomialLift (n+1+1) 2 (projective u 0)
      rw [Nat.cast_succ, mul_one, ih, binomialLift_pascal (n+1) 1]
      have hh := choose_linear (n+1) 1
      simp only [projective_zero, binomialLift_add, binomialLift_monomial]
      norm_num [Nat.choose_one_right, Nat.cast_succ] at hh ⊢
      linear_combination hh
  | succ m ihm =>
    induction n with
    | zero => exact (lift_lt_lower (by omega) _).symm
    | succ n ihn =>
      change diagonal u (m+2) n +
          ((((n+1 : ℕ) : ℝ))*(((n+1 : ℕ) : ℝ)+u))*diagonal u (m+1) (n+1) =
        binomialLift (n+1+(m+2)) (m+2+1) (projective u (m+1))
      rw [Nat.cast_succ, ihn, ihm, show n+1+(m+1)=n+(m+2) by omega,
        show n+1+(m+2)=(n+(m+2))+1 by omega, binomialLift_pascal]
      have hproj : projective u (m+1) =
          step (1+0) (((m+2 : ℕ) : ℝ)+1)
            (step (1+u) (((m+2 : ℕ) : ℝ)+1) (projective u m)) := by
        simp only [projective_succ, Nat.cast_add, Nat.cast_ofNat, add_zero]
        ring
      rw [hproj, binomialLift_step, binomialLift_step]
      simp only [Nat.cast_add, add_zero]
      ring

end JacobiProjective
