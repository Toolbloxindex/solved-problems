import PFRTorsion.Ruzsa
import Mathlib.Data.Nat.Factors
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PFRTorsion

open scoped BigOperators Pointwise

/-! ### Bounded Torsion and Admissible Penalties (Definition 1.1) -/

/-- An additive abelian group has torsion `m` if `m • g = 0` for every element `g`. -/
def HasTorsion (m : ℕ) (G : Type*) [AddCommGroup G] : Prop :=
  ∀ g : G, m • g = 0

theorem hasTorsion_pi {m : ℕ} {ι : Type*} {G : Type*} [AddCommGroup G] (hG : HasTorsion m G) :
    HasTorsion m (ι → G) := by
  intro f
  funext i
  exact hG (f i)

theorem hasTorsion_subgroup {m : ℕ} {G : Type*} [AddCommGroup G] (hG : HasTorsion m G)
    (H : AddSubgroup G) : HasTorsion m H := by
  intro ⟨x, hx⟩
  apply Subtype.ext
  exact hG x

theorem hasTorsion_quotient {m : ℕ} {G : Type*} [AddCommGroup G] (hG : HasTorsion m G)
    (K : AddSubgroup G) : HasTorsion m (G ⧸ K) := by
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H g =>
    change ((m • g : G) : G ⧸ K) = 0
    rw [hG g]
    rfl

/-- Conditional penalty `τ(X | D) = ∑ d, P(D = d) * τ(X | D = d)`. -/
noncomputable def condPenalty {G : Type*} {ι : Type*} [Fintype G] [Fintype ι]
    (τ : Dist G → ℝ) (μ : Dist (G × ι)) : ℝ :=
  ∑ d : ι, μ.snd.p d * τ (μ.condFst d)

theorem condPenalty_map_equiv_right {G : Type*} {ι₁ ι₂ : Type*}
    [Fintype G] [Fintype ι₁] [Fintype ι₂]
    (τ : Dist G → ℝ) (μ : Dist (G × ι₁)) (e : ι₁ ≃ ι₂) :
    condPenalty τ (μ.map (fun p => (p.1, e p.2))) = condPenalty τ μ := by
  unfold condPenalty
  rw [← Equiv.sum_comp e (fun d₂ => (μ.map (fun p => (p.1, e p.2))).snd.p d₂ *
      τ ((μ.map (fun p => (p.1, e p.2))).condFst d₂))]
  refine Finset.sum_congr rfl (fun d₁ _ => ?_)
  have hsnd : (μ.map (fun p => (p.1, e p.2))).snd.p (e d₁) = μ.snd.p d₁ := by
    have hs : (μ.map (fun p => (p.1, e p.2))).snd = μ.snd.map e := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [hs, Dist.map_p_equiv, Equiv.symm_apply_apply]
  rw [hsnd, Dist.condFst_map_equiv_right]

/-- One-sided admissible penalty on a finite abelian group (Liao 2024; Definition 1.1(a)). -/
structure OneSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G] (τ : Dist G → ℝ) : Prop where
  trans_inv : ∀ (X : Dist G) (g : G), τ (X.translate g) = τ X
  conv_bound : ∀ (X Y : Dist G), τ (X.conv Y) ≤ τ X + (1 / 2) * (H (X.conv Y) - H X)
  cond_bound : ∀ {ι : Type} [Fintype ι] (μ : Dist (G × ι)),
    condPenalty τ μ ≤ τ μ.fst + (1 / 2) * I_mut μ

/-- Two-sided admissible penalty on a finite abelian group (Song-Yue 2026; Definition 1.1(b)). -/
structure TwoSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G] (τ : Dist G → ℝ) : Prop where
  trans_inv : ∀ (X : Dist G) (g : G), τ (X.translate g) = τ X
  cond_bound : ∀ {ι : Type} [Fintype ι] (μ : Dist (G × ι)),
    |condPenalty τ μ - τ μ.fst| ≤ (1 / 2) * I_mut μ

/-- Conditioning bound holds for conditioning variables in any universe `Type v`. -/
theorem OneSidedAdmissible.cond_bound_any {G : Type*} [AddCommGroup G] [Fintype G]
    {τ : Dist G → ℝ} (hτ : OneSidedAdmissible τ)
    {ι : Type*} [Fintype ι] (μ : Dist (G × ι)) :
    condPenalty τ μ ≤ τ μ.fst + (1 / 2) * I_mut μ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h := hτ.cond_bound (μ.map (fun p => (p.1, e p.2)))
  have hfst : (μ.map (fun p => (p.1, e p.2))).fst = μ.fst := by
    rw [← Dist.map_fst_eq_fst, Dist.map_comp]; exact Dist.map_fst_eq_fst μ
  have hI : I_mut (μ.map (fun p => (p.1, e p.2))) = I_mut μ :=
    I_mut_map_equiv μ (Equiv.refl G) e
  rw [condPenalty_map_equiv_right, hfst, hI] at h
  exact h

theorem TwoSidedAdmissible.cond_bound_any {G : Type*} [AddCommGroup G] [Fintype G]
    {τ : Dist G → ℝ} (hτ : TwoSidedAdmissible τ)
    {ι : Type*} [Fintype ι] (μ : Dist (G × ι)) :
    |condPenalty τ μ - τ μ.fst| ≤ (1 / 2) * I_mut μ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have h := hτ.cond_bound (μ.map (fun p => (p.1, e p.2)))
  have hfst : (μ.map (fun p => (p.1, e p.2))).fst = μ.fst := by
    rw [← Dist.map_fst_eq_fst, Dist.map_comp]; exact Dist.map_fst_eq_fst μ
  have hI : I_mut (μ.map (fun p => (p.1, e p.2))) = I_mut μ :=
    I_mut_map_equiv μ (Equiv.refl G) e
  rw [condPenalty_map_equiv_right, hfst, hI] at h
  exact h

/-- Proposition 2.5(a): Every two-sided-admissible penalty satisfies the two-sided convolution bound
and is therefore one-sided admissible. -/
theorem TwoSidedAdmissible.conv_bound_abs {G : Type*} [AddCommGroup G] [Fintype G]
    {τ : Dist G → ℝ} (hτ : TwoSidedAdmissible τ) (X Y : Dist G) :
    |τ (X.conv Y) - τ X| ≤ (1 / 2) * (H (X.conv Y) - H X) := by
  let μ : Dist (G × G) := (X.prod Y).map (fun p => (p.1 + p.2, p.2))
  have hfst : μ.fst = X.conv Y := by rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have hsnd : μ.snd = Y := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    change (X.prod Y).map Prod.snd = Y
    rw [Dist.map_snd_eq_snd, Dist.prod_snd]
  have hcond_law : ∀ y : G, 0 < Y.p y → μ.condFst y = X.translate y := by
    intro y hy
    have hy' : 0 < μ.snd.p y := by rwa [hsnd]
    ext z
    rw [Dist.condFst_p_of_pos hy', hsnd, Dist.translate_p]
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.1 + p.2, p.2)
        invFun := fun q => (q.1 - q.2, q.2)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨c, b⟩ => by simp }
    have hp : μ.p (z, y) = X.p (z - y) * Y.p y := Dist.map_p_equiv (X.prod Y) e (z, y)
    rw [hp]
    exact mul_div_cancel_right₀ (X.p (z - y)) hy.ne'
  have hcp : condPenalty τ μ = τ X := by
    unfold condPenalty
    rw [hsnd]
    have hterm : ∀ y : G, Y.p y * τ (μ.condFst y) = Y.p y * τ X := by
      intro y
      by_cases hy : 0 < Y.p y
      · rw [hcond_law y hy, hτ.trans_inv]
      · have hy0 : Y.p y = 0 := le_antisymm (not_lt.mp hy) (Y.nonneg y)
        simp [hy0]
    simp_rw [hterm, ← Finset.sum_mul, Y.sum_eq_one, one_mul]
  have hI : I_mut μ = H (X.conv Y) - H X := by
    unfold I_mut
    have hμH : H μ = H X + H Y := by
      let e : G × G ≃ G × G :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun q => (q.1 - q.2, q.2)
          left_inv := fun ⟨a, b⟩ => by simp
          right_inv := fun ⟨c, b⟩ => by simp }
      simpa [μ, e, H_prod] using H_map_equiv (X.prod Y) e
    rw [hfst, hsnd, hμH]
    ring
  have hcb := hτ.cond_bound_any μ
  rw [hcp, hfst, hI, abs_sub_comm] at hcb
  exact hcb

theorem TwoSidedAdmissible.toOneSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G]
    {τ : Dist G → ℝ} (hτ : TwoSidedAdmissible τ) : OneSidedAdmissible τ where
  trans_inv := hτ.trans_inv
  conv_bound := fun X Y => by
    have h := (abs_le.mp (hτ.conv_bound_abs X Y)).2
    linarith
  cond_bound := fun μ => by
    have h := (abs_le.mp (hτ.cond_bound μ)).2
    linarith

/-- Convex combination of two-sided-admissible penalties is two-sided-admissible. -/
theorem twoSidedAdmissible_convexComb {G ι : Type*} [AddCommGroup G] [Fintype G] [Fintype ι]
    (w : Dist ι) (τ : ι → Dist G → ℝ) (hτ : ∀ i, TwoSidedAdmissible (τ i)) :
    TwoSidedAdmissible (fun X => ∑ i : ι, w.p i * τ i X) where
  trans_inv := fun X g => by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [(hτ i).trans_inv]
  cond_bound := fun {κ} _ μ => by
    have hrew : condPenalty (fun X => ∑ i : ι, w.p i * τ i X) μ -
          ∑ i : ι, w.p i * τ i μ.fst =
        ∑ i : ι, w.p i * (condPenalty (τ i) μ - τ i μ.fst) := by
      unfold condPenalty
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun i _ => by ring))
    rw [hrew]
    calc |∑ i : ι, w.p i * (condPenalty (τ i) μ - τ i μ.fst)|
        ≤ ∑ i : ι, |w.p i * (condPenalty (τ i) μ - τ i μ.fst)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, w.p i * |condPenalty (τ i) μ - τ i μ.fst| := by
          refine Finset.sum_congr rfl (fun i _ => by rw [abs_mul, abs_of_nonneg (w.nonneg i)])
      _ ≤ ∑ i : ι, w.p i * ((1 / 2) * I_mut μ) :=
          Finset.sum_le_sum (fun i _ =>
            mul_le_mul_of_nonneg_left ((hτ i).cond_bound μ) (w.nonneg i))
      _ = (1 / 2) * I_mut μ := by rw [← Finset.sum_mul, w.sum_eq_one, one_mul]

/-- Proposition 2.5(c): Reference Ruzsa distance `Z ↦ d[R; Z]` is two-sided admissible. -/
theorem reference_twoSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G] (R : Dist G) :
    TwoSidedAdmissible (fun Z => ruzsaDist R Z) where
  trans_inv := fun Z g => ruzsaDist_translate_right R Z g
  cond_bound := fun {ι} _ μ => by
    let Ω : Dist (G × (G × ι)) := R.prod μ
    -- Data processing: I(R - Z : D) ≤ I(Z : D)
    have hdp : I_mut (Ω.map (fun p => (p.1 - p.2.1, p.2.2))) ≤ I_mut μ := by
      have h1 := I_mut_data_processing (Ω.map (fun p => ((p.1, p.2.1), p.2.2)))
        (fun q : G × G => q.1 - q.2) id
      have hmap1 : (Ω.map (fun p => ((p.1, p.2.1), p.2.2))).map (fun p => (p.1.1 - p.1.2, id p.2)) =
          Ω.map (fun p => (p.1 - p.2.1, p.2.2)) := by
        rw [Dist.map_comp]; rfl
      rw [hmap1] at h1
      -- Show I((R, Z) : D) = I(Z : D) since R is independent of (Z, D)
      have h2 : I_mut (Ω.map (fun p => ((p.1, p.2.1), p.2.2))) = I_mut μ := by
        unfold I_mut
        have hfst : (Ω.map (fun p => ((p.1, p.2.1), p.2.2))).fst = R.prod μ.fst := by
          rw [← Dist.map_fst_eq_fst, Dist.map_comp]
          change (R.prod μ).map (fun p => (id p.1, Prod.fst p.2)) = _
          rw [Dist.prod_map, Dist.map_id, Dist.map_fst_eq_fst]
        have hsnd : (Ω.map (fun p => ((p.1, p.2.1), p.2.2))).snd = μ.snd := by
          rw [← Dist.map_snd_eq_snd, Dist.map_comp]
          calc (R.prod μ).map (fun p => p.2.2)
              = ((R.prod μ).map Prod.snd).map Prod.snd := by rw [Dist.map_comp]; rfl
            _ = μ.snd := by rw [Dist.map_snd_eq_snd, Dist.map_snd_eq_snd, Dist.prod_snd]
        have hH : H (Ω.map (fun p => ((p.1, p.2.1), p.2.2))) = H R + H μ := by
          change H (Ω.map (Equiv.prodAssoc G G ι).symm) = H R + H μ
          rw [H_map_equiv Ω (Equiv.prodAssoc G G ι).symm, H_prod]
        rw [hfst, hsnd, hH, H_prod]
        ring
      linarith
    have hnonneg : 0 ≤ I_mut (Ω.map (fun p => (p.1 - p.2.1, p.2.2))) := I_mut_nonneg _
    -- Express condPenalty (ruzsaDist R) μ - ruzsaDist R μ.fst = (1/2) I(Z : D) - I(R - Z : D)
    have hident : condPenalty (fun Z => ruzsaDist R Z) μ - ruzsaDist R μ.fst =
        (1 / 2) * I_mut μ - I_mut (Ω.map (fun p => (p.1 - p.2.1, p.2.2))) := by
      have hcondR : H_cond (Ω.map (fun p => (p.1 - p.2.1, p.2.2))) =
          ∑ d : ι, μ.snd.p d * H (R.sub (μ.condFst d)) := by
        unfold H_cond
        have hsnd : (Ω.map (fun p => (p.1 - p.2.1, p.2.2))).snd = μ.snd := by
          rw [← Dist.map_snd_eq_snd, Dist.map_comp]
          calc (R.prod μ).map (fun p => p.2.2)
              = ((R.prod μ).map Prod.snd).map Prod.snd := by rw [Dist.map_comp]; rfl
            _ = μ.snd := by rw [Dist.map_snd_eq_snd, Dist.map_snd_eq_snd, Dist.prod_snd]
        rw [hsnd]
        refine Finset.sum_congr rfl (fun d _ => ?_)
        by_cases hd : 0 < μ.snd.p d
        · congr 2
          have hpair : (Ω.map (fun p => (p.1 - p.2.1, p.2.2))).condFst d =
              ((Ω.map (fun p => ((p.1, p.2.1), p.2.2))).condFst d).map (fun q => q.1 - q.2) := by
            rw [← Dist.condFst_map_left (Ω.map (fun p => ((p.1, p.2.1), p.2.2)))
              (fun q => q.1 - q.2) d, Dist.map_comp]
            rfl
          rw [hpair]
          have hcf : (Ω.map (fun p => ((p.1, p.2.1), p.2.2))).condFst d = R.prod (μ.condFst d) := by
            let ν : Dist ((G × G) × ι) := Ω.map (fun p => ((p.1, p.2.1), p.2.2))
            have hνsnd : ν.snd = μ.snd := by
              rw [← Dist.map_snd_eq_snd, Dist.map_comp]
              calc (R.prod μ).map (fun p => p.2.2)
                  = ((R.prod μ).map Prod.snd).map Prod.snd := by rw [Dist.map_comp]; rfl
                _ = μ.snd := by rw [Dist.map_snd_eq_snd, Dist.map_snd_eq_snd, Dist.prod_snd]
            have hd' : 0 < ν.snd.p d := by rwa [hνsnd]
            ext ⟨r, z⟩
            rw [Dist.condFst_p_of_pos hd', hνsnd, Dist.prod_p, Dist.condFst_p_of_pos hd]
            have hp : ν.p ((r, z), d) = R.p r * μ.p (z, d) := by
              exact Dist.map_p_equiv Ω (Equiv.prodAssoc G G ι).symm ((r, z), d)
            rw [hp]
            ring
          rw [hcf]; rfl
        · have hd0 : μ.snd.p d = 0 := le_antisymm (not_lt.mp hd) (μ.snd.nonneg d)
          simp [hd0]
      have hfstR : (Ω.map (fun p => (p.1 - p.2.1, p.2.2))).fst = R.sub μ.fst := by
        rw [← Dist.map_fst_eq_fst, Dist.map_comp]
        calc (R.prod μ).map (fun p => p.1 - p.2.1)
            = ((R.prod μ).map (fun p => (id p.1, Prod.fst p.2))).map (fun q => q.1 - q.2) := by
              rw [Dist.map_comp]; rfl
          _ = ((R.map id).prod (μ.map Prod.fst)).map (fun q => q.1 - q.2) := by rw [Dist.prod_map]
          _ = R.sub μ.fst := by rw [Dist.map_id, Dist.map_fst_eq_fst]; rfl
      rw [I_mut_eq_sub_cond μ, I_mut_eq_sub_cond (Ω.map (fun p => (p.1 - p.2.1, p.2.2))),
        hfstR, hcondR]
      unfold condPenalty ruzsaDist H_cond
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hRsum : ∑ d : ι, μ.snd.p d * ((1 / 2) * H R) = (1 / 2) * H R := by
        rw [← Finset.sum_mul, μ.snd.sum_eq_one, one_mul]
      have hZsum : ∑ d : ι, μ.snd.p d * ((1 / 2) * H (μ.condFst d)) =
          (1 / 2) * ∑ d : ι, μ.snd.p d * H (μ.condFst d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun d _ => by ring)
      rw [hRsum, hZsum]
      ring
    rw [hident, abs_le]
    constructor <;> linarith

/-! ### Compactness, Lower Semicontinuity, and Minimizer Existence (Proposition 2.5(b)) -/

/-- The probability simplex `Δ(α) ⊆ (α → ℝ)`. -/
def simplex (α : Type*) [Fintype α] : Set (α → ℝ) :=
  { f | (∀ x : α, 0 ≤ f x) ∧ ∑ x : α, f x = 1 }

/-- Convert a point of `simplex α` into a `Dist α`. -/
def ofSimplex {α : Type*} [Fintype α] (f : α → ℝ) (hf : f ∈ simplex α) : Dist α where
  p := f
  nonneg := hf.1
  sum_eq_one := hf.2

theorem isCompact_simplex (α : Type*) [Fintype α] : IsCompact (simplex α) := by
  have hsub : simplex α ⊆ Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1) := by
    intro f hf x _
    refine ⟨hf.1 x, ?_⟩
    have h := Finset.single_le_sum (fun y _ => hf.1 y) (Finset.mem_univ x)
    linarith [hf.2]
  have hclosed : IsClosed (simplex α) := by
    have h1 : IsClosed { f : α → ℝ | ∀ x : α, 0 ≤ f x } := by
      have : { f : α → ℝ | ∀ x : α, 0 ≤ f x } = ⋂ x : α, { f : α → ℝ | 0 ≤ f x } := by
        ext f; simp
      rw [this]
      exact isClosed_iInter (fun x => isClosed_le continuous_const (continuous_apply x))
    have h2 : IsClosed { f : α → ℝ | ∑ x : α, f x = 1 } :=
      isClosed_eq (continuous_finsetSum Finset.univ (fun x _ => continuous_apply x)) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi (fun _ : α => isCompact_Icc)).of_isClosed_subset hclosed hsub

theorem nonempty_simplex {α : Type*} [Fintype α] [Nonempty α] : (simplex α).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨(Dist.dirac a).p, (Dist.dirac a).nonneg, (Dist.dirac a).sum_eq_one⟩

/-- Extend a function on `Dist G` to `G → ℝ` (defaulting to `0` off the simplex). -/
noncomputable def liftSimplex {α : Type*} [Fintype α] (F : Dist α → ℝ) (f : α → ℝ) : ℝ :=
  open Classical in
  if h : f ∈ simplex α then F (ofSimplex f h) else 0

theorem liftSimplex_mem {α : Type*} [Fintype α] (F : Dist α → ℝ) {f : α → ℝ} (hf : f ∈ simplex α) :
    liftSimplex F f = F (ofSimplex f hf) := by
  unfold liftSimplex
  simp [hf]

theorem continuousOn_H_simplex (α : Type*) [Fintype α] :
    ContinuousOn (liftSimplex (H : Dist α → ℝ)) (simplex α) := by
  have hcont : Continuous (fun f : α → ℝ => (∑ x : α, Real.negMulLog (f x)) / Real.log 2) := by
    exact (continuous_finsetSum Finset.univ (fun x _ =>
      Real.continuous_negMulLog.comp (continuous_apply x))).div_const _
  refine hcont.continuousOn.congr (fun f hf => ?_)
  exact (liftSimplex_mem (H : Dist α → ℝ) hf).trans (H_eq_sum_negMulLog (ofSimplex f hf))

/-- Proposition 2.5(b): Every one-sided admissible penalty is lower semicontinuous on `Δ(G)`. -/
theorem lowerSemicontinuousOn_admissible {G : Type*} [AddCommGroup G] [Fintype G]
    {τ : Dist G → ℝ} (hτ : OneSidedAdmissible τ) :
    LowerSemicontinuousOn (liftSimplex τ) (simplex G) := by
  classical
  let g : Dist G → ℝ := fun P => τ P + (1 / 2) * H P
  let c₀ : ℝ := τ (Dist.dirac 0)
  -- Step 1: g(P) ≥ c₀ for every P : Dist G
  have hg_ge : ∀ P : Dist G, c₀ ≤ g P := by
    intro P
    let μ : Dist (G × G) := P.map (fun x => (x, x))
    have hcb := hτ.cond_bound_any μ
    have hfst : μ.fst = P := by
      rw [← Dist.map_fst_eq_fst, Dist.map_comp]; exact Dist.map_id P
    have hsnd : μ.snd = P := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_id P
    have hI : I_mut μ = H P := by
      have := I_mut_deterministic_right P id
      simpa [μ, Dist.map_id] using this
    have hcf : ∀ x : G, 0 < P.p x → μ.condFst x = Dist.dirac x := by
      intro x hx
      have hx' : 0 < μ.snd.p x := by rwa [hsnd]
      ext y
      rw [Dist.condFst_p_of_pos hx', hsnd, Dist.dirac_p]
      by_cases hyx : y = x
      · subst hyx
        have hdiag : μ.p (y, y) = P.p y := Dist.map_p_injective P (fun _ _ h => (Prod.mk.inj h).1) y
        rw [if_pos rfl, hdiag, div_self hx.ne']
      · have h0 : μ.p (y, x) = 0 := Dist.map_p_injective_eq_zero P (fun z hz => by
          have h1 := (Prod.mk.inj hz).1
          have h2 := (Prod.mk.inj hz).2
          exact hyx (h1.symm.trans h2))
        rw [if_neg hyx, h0, zero_div]
    have hcp : condPenalty τ μ = c₀ := by
      unfold condPenalty
      rw [hsnd]
      have hterm : ∀ x : G, P.p x * τ (μ.condFst x) = P.p x * c₀ := by
        intro x
        by_cases hx : 0 < P.p x
        · rw [hcf x hx]
          have hdir : Dist.dirac x = (Dist.dirac (0 : G)).translate x := by
            unfold Dist.translate; rw [Dist.map_dirac]; simp
          rw [hdir, hτ.trans_inv]
        · have hx0 : P.p x = 0 := le_antisymm (not_lt.mp hx) (P.nonneg x)
          simp [hx0]
      simp_rw [hterm, ← Finset.sum_mul, P.sum_eq_one, one_mul]
    rw [hcp, hfst, hI] at hcb
    exact hcb
  -- Step 2: Concavity of g on binary mixtures
  have hg_concave : ∀ (P Q : Dist G) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      t * g P + (1 - t) * g Q ≤
        g { p := fun x => t * P.p x + (1 - t) * Q.p x
            nonneg := fun x => add_nonneg (mul_nonneg ht0 (P.nonneg x))
              (mul_nonneg (by linarith) (Q.nonneg x))
            sum_eq_one := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, P.sum_eq_one,
                Q.sum_eq_one]; ring } := by
    intro P Q t ht0 ht1
    let w : Dist Bool :=
      { p := fun b => if b then t else 1 - t
        nonneg := fun b => by cases b <;> dsimp <;> linarith
        sum_eq_one := by simp }
    let fam : Bool → Dist G := fun b => if b then P else Q
    let μ : Dist (G × Bool) := Dist.jointOfCond w fam
    have hcb := hτ.cond_bound μ
    have hfst : μ.fst = { p := fun x => t * P.p x + (1 - t) * Q.p x
                          nonneg := fun x => add_nonneg (mul_nonneg ht0 (P.nonneg x))
                            (mul_nonneg (by linarith) (Q.nonneg x))
                          sum_eq_one := by
                            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                              P.sum_eq_one, Q.sum_eq_one]; ring } := by
      ext x; simp [μ, Dist.mix_p, w, fam]
    have hcp : condPenalty τ μ = t * τ P + (1 - t) * τ Q := by
      unfold condPenalty
      rw [Dist.jointOfCond_snd]
      simp only [Fintype.sum_bool]
      have ht_term : w.p true * τ (μ.condFst true) = t * τ P := by
        by_cases htp : 0 < t
        · have : 0 < w.p true := by simpa [w] using htp
          rw [Dist.jointOfCond_condFst_of_pos w fam this]; simp [w, fam]
        · have ht_eq : t = 0 := le_antisymm (not_lt.mp htp) ht0
          simp [w, ht_eq]
      have hf_term : w.p false * τ (μ.condFst false) = (1 - t) * τ Q := by
        by_cases hfp : 0 < 1 - t
        · have : 0 < w.p false := by simpa [w] using hfp
          rw [Dist.jointOfCond_condFst_of_pos w fam this]; simp [w, fam]
        · have hf_eq : 1 - t = 0 := le_antisymm (not_lt.mp hfp) (by linarith)
          simp [w, hf_eq]
      rw [ht_term, hf_term]
    have hHcond : H_cond μ = t * H P + (1 - t) * H Q := by
      unfold H_cond
      rw [Dist.jointOfCond_snd]
      simp only [Fintype.sum_bool]
      have ht_term : w.p true * H (μ.condFst true) = t * H P := by
        by_cases htp : 0 < t
        · have : 0 < w.p true := by simpa [w] using htp
          rw [Dist.jointOfCond_condFst_of_pos w fam this]; simp [w, fam]
        · have ht_eq : t = 0 := le_antisymm (not_lt.mp htp) ht0
          simp [w, ht_eq]
      have hf_term : w.p false * H (μ.condFst false) = (1 - t) * H Q := by
        by_cases hfp : 0 < 1 - t
        · have : 0 < w.p false := by simpa [w] using hfp
          rw [Dist.jointOfCond_condFst_of_pos w fam this]; simp [w, fam]
        · have hf_eq : 1 - t = 0 := le_antisymm (not_lt.mp hfp) (by linarith)
          simp [w, hf_eq]
      rw [ht_term, hf_term]
    rw [I_mut_eq_sub_cond, hcp, hHcond, hfst] at hcb
    dsimp [g]
    linarith
  -- Step 3: Prove LowerSemicontinuousOn of liftSimplex g on simplex G
  have hg_lsc : LowerSemicontinuousOn (liftSimplex g) (simplex G) := by
    intro f hf y hy
    rw [liftSimplex_mem g hf] at hy
    let P : Dist G := ofSimplex f hf
    have hgeP : c₀ ≤ g P := hg_ge P
    by_cases hceq : c₀ = g P
    · refine Filter.eventually_of_mem self_mem_nhdsWithin (fun q hq => ?_)
      dsimp only
      rw [liftSimplex_mem g hq]
      linarith [hg_ge (ofSimplex q hq)]
    · have hgap : 0 < g P - c₀ := sub_pos.mpr (lt_of_le_of_ne hgeP hceq)
      let δ : ℝ := min (1 / 2) ((g P - y) / (2 * (g P - c₀)))
      have hδpos : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hy) (by linarith))
      have hδlt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hδbound : δ * (g P - c₀) < g P - y := by
        have hle : δ ≤ (g P - y) / (2 * (g P - c₀)) := min_le_right _ _
        have hmul : δ * (g P - c₀) ≤ ((g P - y) / (2 * (g P - c₀))) * (g P - c₀) :=
          mul_le_mul_of_nonneg_right hle hgap.le
        have hsimp : ((g P - y) / (2 * (g P - c₀))) * (g P - c₀) = (g P - y) / 2 := by
          field_simp [hgap.ne']
        linarith
      let S : Finset G := P.supp
      have hSne : S.Nonempty := P.supp_nonempty
      let m : ℝ := S.inf' hSne P.p
      have hmpos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro x hx
        exact Dist.mem_supp_iff.mp hx
      let U : Set (G → ℝ) := ⋂ x ∈ S, { q : G → ℝ | f x - δ * m < q x }
      have hUopen : IsOpen U :=
        isOpen_biInter_finset (fun x _ => isOpen_lt continuous_const (continuous_apply x))
      have hfU : f ∈ U := by
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq]
        intro x _
        have : 0 < δ * m := mul_pos hδpos hmpos
        linarith
      rw [Filter.eventually_iff_exists_mem]
      refine ⟨simplex G ∩ U, inter_mem_nhdsWithin (simplex G) (hUopen.mem_nhds hfU), fun q hq => ?_⟩
      rcases hq with ⟨hqS, hqU⟩
      rw [liftSimplex_mem g hqS]
      let Q : Dist G := ofSimplex q hqS
      -- Construct R = (Q - (1 - δ) P) / δ ∈ Dist G
      have hRnn : ∀ x : G, 0 ≤ (Q.p x - (1 - δ) * P.p x) / δ := by
        intro x
        refine div_nonneg ?_ hδpos.le
        by_cases hx : x ∈ S
        · have hqx : f x - δ * m < q x := by
            simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hqU
            exact hqU x hx
          have hmx : m ≤ P.p x := Finset.inf'_le P.p hx
          have hδm : δ * m ≤ δ * P.p x := mul_le_mul_of_nonneg_left hmx hδpos.le
          have hPx : P.p x = f x := rfl
          rw [hPx] at hδm
          change 0 ≤ q x - (1 - δ) * f x
          linarith
        · have hfx0 : P.p x = 0 := Dist.p_eq_zero_of_not_mem_supp hx
          rw [hfx0, mul_zero, sub_zero]
          exact Q.nonneg x
      let R : Dist G :=
        { p := fun x => (Q.p x - (1 - δ) * P.p x) / δ
          nonneg := hRnn
          sum_eq_one := by
            rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Q.sum_eq_one,
              P.sum_eq_one]
            field_simp [hδpos.ne']
            ring }
      have hQeq : Q = { p := fun x => (1 - δ) * P.p x + (1 - (1 - δ)) * R.p x
                        nonneg := fun x => add_nonneg (mul_nonneg (by linarith) (P.nonneg x))
                          (mul_nonneg (by linarith) (R.nonneg x))
                        sum_eq_one := by
                          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                            P.sum_eq_one, R.sum_eq_one]; ring } := by
        ext x
        dsimp [R]
        field_simp [hδpos.ne']
        ring
      have hconc := hg_concave P R (1 - δ) (by linarith) (by linarith)
      rw [← hQeq] at hconc
      have hRge : c₀ ≤ g R := hg_ge R
      have hstep : g P - δ * (g P - c₀) ≤ g Q := by nlinarith
      linarith
  -- Step 4: τ = g - (1/2) H on simplex G, so τ is lower semicontinuous on simplex G
  have hHcont : ContinuousOn (fun f : G → ℝ => - ((1 / 2) * liftSimplex (H : Dist G → ℝ) f)) (simplex G) :=
    ((continuousOn_H_simplex G).const_mul (1 / 2)).neg
  have hsum : LowerSemicontinuousOn
      (fun f : G → ℝ => liftSimplex g f + - ((1 / 2) * liftSimplex (H : Dist G → ℝ) f)) (simplex G) :=
    hg_lsc.add hHcont.lowerSemicontinuousOn
  have heq : ∀ q ∈ simplex G,
      liftSimplex τ q = liftSimplex g q + - ((1 / 2) * liftSimplex (H : Dist G → ℝ) q) := by
    intro q hq
    simp only [liftSimplex_mem g hq, liftSimplex_mem H hq, liftSimplex_mem τ hq, g]
    ring
  intro f hf y hy
  have hy' : y < liftSimplex g f + - ((1 / 2) * liftSimplex (H : Dist G → ℝ) f) := by
    rwa [← heq f hf]
  have h1 := hsum f hf y hy'
  exact (h1.and self_mem_nhdsWithin).mono (fun q ⟨hq1, hq2⟩ => by
    change y < liftSimplex τ q
    rw [heq q hq2]
    exact hq1)

/-- Global minimizer of `Φ(Z) = D[Z_0, ..., Z_{p-1}] + η ∑ τ(Z_r)` on `Δ(G)^p` (Theorem 2 setup). -/
theorem exists_min_phi {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (η : ℝ) (hη : 0 ≤ η)
    {τ : Dist G → ℝ} (hτ : OneSidedAdmissible τ) :
    ∃ X : Fin p → Dist G, ∀ Z : Fin p → Dist G,
      multiDist X + η * ∑ r : Fin p, τ (X r) ≤ multiDist Z + η * ∑ r : Fin p, τ (Z r) := by
  classical
  let K : Set (Fin p → G → ℝ) := Set.pi Set.univ (fun _ : Fin p => simplex G)
  have hKcompact : IsCompact K := isCompact_univ_pi (fun _ => isCompact_simplex G)
  have hKne : K.Nonempty := by
    have : Nonempty G := ⟨0⟩
    obtain ⟨f0, hf0⟩ := nonempty_simplex (α := G)
    exact ⟨fun _ => f0, fun _ _ => hf0⟩
  let Φ : (Fin p → G → ℝ) → ℝ := fun F =>
    (if h : F ∈ K then multiDist (fun r => ofSimplex (F r) (h r (Set.mem_univ r))) else 0) +
      η * ∑ r : Fin p, liftSimplex τ (F r)
  -- Continuity of multiDist on K
  have hDcont : ContinuousOn
      (fun F : Fin p → G → ℝ =>
        if h : F ∈ K then multiDist (fun r => ofSimplex (F r) (h r (Set.mem_univ r))) else 0) K := by
    let sumProb : (Fin p → G → ℝ) → G → ℝ := fun F g =>
      ∑ f ∈ Finset.univ.filter (fun f : Fin p → G => ∑ r : Fin p, f r = g),
        ∏ r : Fin p, F r (f r)
    have hsp_cont : ∀ g : G, Continuous (fun F : Fin p → G → ℝ => sumProb F g) := fun g =>
      continuous_finsetSum _ (fun f _ =>
        continuous_finsetProd Finset.univ (fun r _ =>
          (continuous_apply (f r)).comp (continuous_apply r)))
    let Dcont : (Fin p → G → ℝ) → ℝ := fun F =>
      (∑ g : G, Real.negMulLog (sumProb F g)) / Real.log 2 -
        (1 / (p : ℝ)) * ∑ r : Fin p, (∑ g : G, Real.negMulLog (F r g)) / Real.log 2
    have hcont : Continuous Dcont := by
      refine ((continuous_finsetSum Finset.univ (fun g _ =>
        Real.continuous_negMulLog.comp (hsp_cont g))).div_const _).sub ?_
      refine continuous_const.mul (continuous_finsetSum Finset.univ (fun r _ => ?_))
      exact (continuous_finsetSum Finset.univ (fun g _ =>
        Real.continuous_negMulLog.comp ((continuous_apply g).comp (continuous_apply r)))).div_const _
    refine hcont.continuousOn.congr (fun F hF => ?_)
    rw [dif_pos hF]
    unfold multiDist Dcont
    congr 1
    · rw [H_eq_sum_negMulLog]
      congr 1
    · congr 1
      refine Finset.sum_congr rfl (fun r _ => ?_)
      exact H_eq_sum_negMulLog (ofSimplex (F r) (hF r (Set.mem_univ r)))
  -- Lower semicontinuity of η * ∑ τ(F r) on K
  have hT_lsc : LowerSemicontinuousOn (fun F : Fin p → G → ℝ => η * ∑ r : Fin p, liftSimplex τ (F r)) K := by
    have hsum_lsc : LowerSemicontinuousOn (fun F : Fin p → G → ℝ => ∑ r : Fin p, liftSimplex τ (F r)) K := by
      have hterm : ∀ r : Fin p, LowerSemicontinuousOn (fun F : Fin p → G → ℝ => liftSimplex τ (F r)) K := by
        intro r F hF y hy
        have htend : Filter.Tendsto (fun G' : Fin p → G → ℝ => G' r) (nhdsWithin F K)
            (nhdsWithin (F r) (simplex G)) :=
          ((continuous_apply r).continuousWithinAt (s := K)).tendsto_nhdsWithin
            (fun G' (hG' : G' ∈ K) => hG' r (Set.mem_univ r))
        exact htend.eventually
          (lowerSemicontinuousOn_admissible hτ (F r) (hF r (Set.mem_univ r)) y hy)
      exact lowerSemicontinuousOn_sum (fun r _ => hterm r)
    exact (continuous_const.mul continuous_id).comp_lowerSemicontinuousOn hsum_lsc
      (fun _ _ hab => mul_le_mul_of_nonneg_left hab hη)
  have hΦ_lsc : LowerSemicontinuousOn Φ K := hDcont.lowerSemicontinuousOn.add hT_lsc
  obtain ⟨F0, hF0K, hF0min⟩ := hΦ_lsc.exists_isMinOn hKne hKcompact
  refine ⟨fun r => ofSimplex (F0 r) (hF0K r (Set.mem_univ r)), fun Z => ?_⟩
  let FZ : Fin p → G → ℝ := fun r => (Z r).p
  have hFZK : FZ ∈ K := fun r _ => ⟨(Z r).nonneg, (Z r).sum_eq_one⟩
  have hle : Φ F0 ≤ Φ FZ := hF0min hFZK
  have hΦ0 : Φ F0 = multiDist (fun r => ofSimplex (F0 r) (hF0K r (Set.mem_univ r))) +
      η * ∑ r : Fin p, τ (ofSimplex (F0 r) (hF0K r (Set.mem_univ r))) := by
    dsimp [Φ]
    rw [dif_pos hF0K]
    congr 2
    refine Finset.sum_congr rfl (fun r _ => liftSimplex_mem τ (hF0K r (Set.mem_univ r)))
  have hΦZ : Φ FZ = multiDist Z + η * ∑ r : Fin p, τ (Z r) := by
    dsimp [Φ]
    rw [dif_pos hFZK]
    have hZeq : (fun r => ofSimplex (FZ r) (hFZK r (Set.mem_univ r))) = Z := by
      funext r; ext x; rfl
    rw [hZeq]
    congr 2
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [liftSimplex_mem τ (hFZK r (Set.mem_univ r))]
    rfl
  rw [hΦ0, hΦZ] at hle
  exact hle

/-! ### Liao's KL Covering Penalty on Arbitrary Finite Abelian Groups (Proposition 2.5(d)) -/

/-- Liao's auxiliary KL functional `τ_A^-(Z) = inf_T D_KL(Z || U_A + T)`. -/
noncomputable def tauAMinus {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (Z : Dist G) : ℝ :=
  sInf { r : ℝ | ∃ T : Dist G, AbsCont Z ((Dist.uniform A hA).conv T) ∧
    r = DKL Z ((Dist.uniform A hA).conv T) }

/-- Liao's KL covering penalty `τ_A(Z) = τ_A^-(Z) + (1/2)(H(Z) - log₂ |A|)`. -/
noncomputable def tauA {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (Z : Dist G) : ℝ :=
  tauAMinus A hA Z + (1 / 2) * (H Z - Real.logb 2 (A.card : ℝ))

private theorem tauAMinus_set_nonempty_bddBelow {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (Z : Dist G) :
    let S := { r : ℝ | ∃ T : Dist G, AbsCont Z ((Dist.uniform A hA).conv T) ∧
      r = DKL Z ((Dist.uniform A hA).conv T) }
    S.Nonempty ∧ BddBelow S ∧ (∃ r ∈ S, r ≤ Real.logb 2 (A.card : ℝ)) := by
  classical
  intro S
  have ⟨a₀, ha₀⟩ := hA
  let T₀ : Dist G := Z.translate (-a₀)
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hconv_ge : ∀ x : G, (1 / (A.card : ℝ)) * Z.p x ≤ ((Dist.uniform A hA).conv T₀).p x := by
    intro x
    rw [Dist.conv_p]
    have hle := Finset.single_le_sum (f := fun a : G => (Dist.uniform A hA).p a * T₀.p (x - a))
      (fun a _ => mul_nonneg ((Dist.uniform A hA).nonneg a) (T₀.nonneg _)) (Finset.mem_univ a₀)
    rw [Dist.uniform_p, if_pos ha₀, Dist.translate_p, sub_neg_eq_add, sub_add_cancel] at hle
    exact hle
  have hac : AbsCont Z ((Dist.uniform A hA).conv T₀) := fun x hx =>
    lt_of_lt_of_le (mul_pos (div_pos one_pos hcard_pos) hx) (hconv_ge x)
  have hkl_le : DKL Z ((Dist.uniform A hA).conv T₀) ≤ Real.logb 2 (A.card : ℝ) := by
    unfold DKL
    have hterm : ∀ x : G, Z.p x * Real.logb 2 (Z.p x / ((Dist.uniform A hA).conv T₀).p x) ≤
        Z.p x * Real.logb 2 (A.card : ℝ) := by
      intro x
      by_cases hx : 0 < Z.p x
      · have hq : 0 < ((Dist.uniform A hA).conv T₀).p x := hac x hx
        have hratio : Z.p x / ((Dist.uniform A hA).conv T₀).p x ≤ (A.card : ℝ) := by
          rw [div_le_iff₀ hq]
          have h := mul_le_mul_of_nonneg_left (hconv_ge x) hcard_pos.le
          have hsimp : (A.card : ℝ) * ((1 / (A.card : ℝ)) * Z.p x) = Z.p x := by
            field_simp [hcard_pos.ne']
          linarith
        exact mul_le_mul_of_nonneg_left (logb2_le_logb2 (div_pos hx hq) hratio) hx.le
      · have hx0 : Z.p x = 0 := le_antisymm (not_lt.mp hx) (Z.nonneg x)
        simp [hx0]
    calc ∑ x : G, Z.p x * Real.logb 2 (Z.p x / ((Dist.uniform A hA).conv T₀).p x)
        ≤ ∑ x : G, Z.p x * Real.logb 2 (A.card : ℝ) := Finset.sum_le_sum (fun x _ => hterm x)
      _ = Real.logb 2 (A.card : ℝ) := by rw [← Finset.sum_mul, Z.sum_eq_one, one_mul]
  refine ⟨⟨_, ⟨T₀, hac, rfl⟩⟩, ⟨0, fun r ⟨T, hT, hr⟩ => hr ▸ DKL_nonneg hT⟩,
    ⟨_, ⟨T₀, hac, rfl⟩, hkl_le⟩⟩

theorem tauAMinus_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (Z : Dist G) : 0 ≤ tauAMinus A hA Z := by
  have ⟨hne, _, _⟩ := tauAMinus_set_nonempty_bddBelow A hA Z
  exact le_csInf hne (fun r ⟨T, hT, hr⟩ => hr ▸ DKL_nonneg hT)

theorem tauAMinus_le_log_card {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (Z : Dist G) :
    tauAMinus A hA Z ≤ Real.logb 2 (A.card : ℝ) := by
  have ⟨_, hbdd, ⟨r, hr, hle⟩⟩ := tauAMinus_set_nonempty_bddBelow A hA Z
  exact (csInf_le hbdd hr).trans hle

theorem tauA_uniform_eq_zero {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) : tauA A hA (Dist.uniform A hA) = 0 := by
  have hle : tauAMinus A hA (Dist.uniform A hA) ≤ 0 := by
    have ⟨_, hbdd, _⟩ := tauAMinus_set_nonempty_bddBelow A hA (Dist.uniform A hA)
    have hmem : (0 : ℝ) ∈ { r : ℝ | ∃ T : Dist G, AbsCont (Dist.uniform A hA) ((Dist.uniform A hA).conv T) ∧
        r = DKL (Dist.uniform A hA) ((Dist.uniform A hA).conv T) } := by
      refine ⟨Dist.dirac 0, ?_, ?_⟩
      · rw [Dist.conv_dirac, Dist.translate_zero]; exact fun _ h => h
      · rw [Dist.conv_dirac, Dist.translate_zero, DKL_self]
    exact csInf_le hbdd hmem
  have h0 : tauAMinus A hA (Dist.uniform A hA) = 0 := le_antisymm hle (tauAMinus_nonneg A hA _)
  unfold tauA
  rw [h0, H_uniform A hA]
  ring

theorem tauA_twoSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) : TwoSidedAdmissible (tauA A hA) where
  trans_inv := fun Z g => by
    have hminus : tauAMinus A hA (Z.translate g) = tauAMinus A hA Z := by
      have hset : { r : ℝ | ∃ T : Dist G, AbsCont (Z.translate g) ((Dist.uniform A hA).conv T) ∧
            r = DKL (Z.translate g) ((Dist.uniform A hA).conv T) } =
          { r : ℝ | ∃ T : Dist G, AbsCont Z ((Dist.uniform A hA).conv T) ∧
            r = DKL Z ((Dist.uniform A hA).conv T) } := by
        ext r
        constructor
        · rintro ⟨T, hT, rfl⟩
          refine ⟨T.translate (-g), ?_, ?_⟩
          · intro x hx
            have h1 : 0 < (Z.translate g).p (x + g) := by simpa [Dist.translate_p] using hx
            have h2 := hT (x + g) h1
            rwa [Dist.conv_translate_right, Dist.translate_p, sub_neg_eq_add]
          · unfold DKL
            rw [Dist.conv_translate_right]
            refine (Equiv.sum_comp (Equiv.addRight g)
              (fun x => (Z.translate g).p x * Real.logb 2 ((Z.translate g).p x /
                ((Dist.uniform A hA).conv T).p x))).symm.trans ?_
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp [Dist.translate_p]
        · rintro ⟨T, hT, rfl⟩
          refine ⟨T.translate g, ?_, ?_⟩
          · intro x hx
            rw [Dist.translate_p] at hx
            rw [Dist.conv_translate_right, Dist.translate_p]
            exact hT (x - g) hx
          · unfold DKL
            rw [Dist.conv_translate_right]
            refine (Equiv.sum_comp (Equiv.addRight g)
              (fun x => (Z.translate g).p x * Real.logb 2 ((Z.translate g).p x /
                (((Dist.uniform A hA).conv T).translate g).p x))).symm.trans ?_ |>.symm
            refine Finset.sum_congr rfl (fun x _ => ?_)
            simp [Dist.translate_p]
      unfold tauAMinus
      rw [hset]
    unfold tauA
    rw [hminus, H_translate]
  cond_bound := fun {ι} _ μ => by
    -- Suffices to show 0 ≤ condPenalty (tauAMinus) μ - tauAMinus μ.fst ≤ I_mut μ
    have hdiff : condPenalty (tauA A hA) μ - tauA A hA μ.fst =
        (condPenalty (tauAMinus A hA) μ - tauAMinus A hA μ.fst) - (1 / 2) * I_mut μ := by
      unfold condPenalty tauA
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hHsum : ∑ d : ι, μ.snd.p d * ((1 / 2) * (H (μ.condFst d) - Real.logb 2 (A.card : ℝ))) =
          (1 / 2) * (H_cond μ - Real.logb 2 (A.card : ℝ)) := by
        unfold H_cond
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl (fun d _ => by ring)
        · rw [← Finset.sum_mul, μ.snd.sum_eq_one, one_mul]
      rw [hHsum, I_mut_eq_sub_cond]
      ring
    -- Lower bound: tauAMinus μ.fst ≤ condPenalty (tauAMinus) μ
    have hlo : tauAMinus A hA μ.fst ≤ condPenalty (tauAMinus A hA) μ := by
      refine le_of_forall_pos_le_add (fun ε hε => ?_)
      have hchoose : ∀ d : ι, ∃ T : Dist G, AbsCont (μ.condFst d) ((Dist.uniform A hA).conv T) ∧
          DKL (μ.condFst d) ((Dist.uniform A hA).conv T) < tauAMinus A hA (μ.condFst d) + ε := by
        intro d
        have ⟨hne, _, _⟩ := tauAMinus_set_nonempty_bddBelow A hA (μ.condFst d)
        obtain ⟨r, ⟨T, hT, rfl⟩, hr⟩ := Real.lt_sInf_add_pos hne hε
        exact ⟨T, hT, hr⟩
      choose T hTac hTle using hchoose
      let Tmix : Dist G := Dist.mix μ.snd T
      have hmix_conv : (Dist.uniform A hA).conv Tmix =
          Dist.mix μ.snd (fun d => (Dist.uniform A hA).conv (T d)) :=
        Dist.conv_mix_right _ _ _
      have hfst_mix : μ.fst = Dist.mix μ.snd (fun d => μ.condFst d) := by
        ext g; exact (μ.sum_condFst_p g).symm
      have ⟨hac_mix, hkl_mix⟩ := DKL_mix_le μ.snd (fun d => μ.condFst d)
        (fun d => (Dist.uniform A hA).conv (T d)) (fun d _ => hTac d)
      rw [← hfst_mix, ← hmix_conv] at hac_mix hkl_mix
      have ⟨_, hbdd, _⟩ := tauAMinus_set_nonempty_bddBelow A hA μ.fst
      have h1 : tauAMinus A hA μ.fst ≤ DKL μ.fst ((Dist.uniform A hA).conv Tmix) :=
        csInf_le hbdd ⟨Tmix, hac_mix, rfl⟩
      have h2 : ∑ d : ι, μ.snd.p d * DKL (μ.condFst d) ((Dist.uniform A hA).conv (T d)) ≤
          condPenalty (tauAMinus A hA) μ + ε := by
        calc ∑ d : ι, μ.snd.p d * DKL (μ.condFst d) ((Dist.uniform A hA).conv (T d))
            ≤ ∑ d : ι, μ.snd.p d * (tauAMinus A hA (μ.condFst d) + ε) :=
              Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_left (hTle d).le (μ.snd.nonneg d))
          _ = condPenalty (tauAMinus A hA) μ + ε := by
              unfold condPenalty
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, μ.snd.sum_eq_one, one_mul]
      linarith
    -- Upper bound: condPenalty (tauAMinus) μ ≤ tauAMinus μ.fst + I_mut μ
    have hhi : condPenalty (tauAMinus A hA) μ ≤ tauAMinus A hA μ.fst + I_mut μ := by
      have ⟨hne, _, _⟩ := tauAMinus_set_nonempty_bddBelow A hA μ.fst
      have hle : condPenalty (tauAMinus A hA) μ - I_mut μ ≤ tauAMinus A hA μ.fst := by
        refine le_csInf hne (fun r ⟨T, hTac, hr⟩ => ?_)
        rw [hr]
        have ⟨hac_d, hident⟩ := DKL_cond_sub_eq_I_mut μ ((Dist.uniform A hA).conv T) hTac
        have hsum_le : condPenalty (tauAMinus A hA) μ ≤
            ∑ d : ι, μ.snd.p d * DKL (μ.condFst d) ((Dist.uniform A hA).conv T) := by
          unfold condPenalty
          refine Finset.sum_le_sum (fun d _ => ?_)
          by_cases hd : 0 < μ.snd.p d
          · have ⟨_, hbdd_d, _⟩ := tauAMinus_set_nonempty_bddBelow A hA (μ.condFst d)
            exact mul_le_mul_of_nonneg_left (csInf_le hbdd_d ⟨T, hac_d d hd, rfl⟩) hd.le
          · have hd0 : μ.snd.p d = 0 := le_antisymm (not_lt.mp hd) (μ.snd.nonneg d)
            simp [hd0]
        linarith
      linarith
    rw [hdiff, abs_le]
    constructor <;> linarith

/-- Maximum intersection size `m_A(H) = max_{t ∈ G} |A ∩ (H + t)|`. -/
noncomputable def cosetInterCard {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (H : AddSubgroup G) (t : G) : ℕ :=
  open Classical in (A.filter (fun a => a - t ∈ H)).card

noncomputable def maxCosetInter {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (H : AddSubgroup G) : ℕ :=
  Finset.univ.sup (cosetInterCard A H)

theorem cosetInterCard_le_max {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (H : AddSubgroup G) (t : G) :
    cosetInterCard A H t ≤ maxCosetInter A H :=
  Finset.le_sup (f := cosetInterCard A H) (Finset.mem_univ t)

theorem exists_maxCosetInter {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (H : AddSubgroup G) :
    ∃ t : G, cosetInterCard A H t = maxCosetInter A H := by
  obtain ⟨t, _, ht⟩ := Finset.exists_max_image Finset.univ (cosetInterCard A H) ⟨0, Finset.mem_univ 0⟩
  refine ⟨t, le_antisymm (cosetInterCard_le_max A H t) ?_⟩
  exact Finset.sup_le (fun s _ => ht s (Finset.mem_univ s))

theorem one_le_maxCosetInter {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : A.Nonempty) (H : AddSubgroup G) :
    1 ≤ maxCosetInter A H := by
  classical
  have ⟨a₀, ha₀⟩ := hA
  have h1 : 1 ≤ cosetInterCard A H a₀ := by
    unfold cosetInterCard
    exact Finset.card_pos.mpr ⟨a₀, Finset.mem_filter.mpr ⟨ha₀, by simp⟩⟩
  exact h1.trans (cosetInterCard_le_max A H a₀)

theorem maxCosetInter_le_card_A {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (H : AddSubgroup G) :
    maxCosetInter A H ≤ A.card := by
  classical
  refine Finset.sup_le (fun t _ => ?_)
  unfold cosetInterCard
  exact Finset.card_filter_le _ _

theorem maxCosetInter_le_card_H {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (H : AddSubgroup G) :
    maxCosetInter A H ≤ (Dist.subgroupFinset H).card := by
  classical
  refine Finset.sup_le (fun t _ => ?_)
  unfold cosetInterCard
  refine Finset.card_le_card_of_injOn (fun a => a - t) ?_ ?_
  · intro a ha
    rw [Finset.mem_coe, Dist.mem_subgroupFinset]
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
  · intro a₁ _ a₂ _ h; exact sub_left_injective h

/-- Proposition 2.5(d), eq. (2.5): Exact subgroup formula for Liao's KL penalty. -/
theorem tauA_uniformSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (A : Finset G) (hA : A.Nonempty) (H : AddSubgroup G) :
    2 * tauA A hA (Dist.uniformSubgroup H) =
      Real.logb 2 ((A.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ) /
        ((maxCosetInter A H : ℝ) ^ 2)) := by
  classical
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hHpos : (0 : ℝ) < ((Dist.subgroupFinset H).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty H))
  have hmpos : (0 : ℝ) < (maxCosetInter A H : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxCosetInter hA H)
  -- Show tauAMinus A hA (U_H) = logb 2 (|A| / m_A(H))
  have hminus : tauAMinus A hA (Dist.uniformSubgroup H) =
      Real.logb 2 ((A.card : ℝ) / (maxCosetInter A H : ℝ)) := by
    apply le_antisymm
    · -- Upper bound: take T = U_H.translate (-t*)
      obtain ⟨tStar, htStar⟩ := exists_maxCosetInter A H
      let T : Dist G := (Dist.uniformSubgroup H).translate (-tStar)
      have hconv_val : ∀ h : G, h ∈ H →
          ((Dist.uniform A hA).conv T).p h =
            (maxCosetInter A H : ℝ) / ((A.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ)) := by
        intro h hh
        rw [Dist.conv_p]
        have hterm : ∀ a : G, (Dist.uniform A hA).p a * T.p (h - a) =
            if a ∈ A ∧ a - tStar ∈ H then
              1 / ((A.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ))
            else 0 := by
          intro a
          rw [Dist.uniform_p, Dist.translate_p, Dist.uniformSubgroup_p]
          have hmem : h - a - -tStar ∈ H ↔ a - tStar ∈ H := by
            have heq : h - a - -tStar = h - (a - tStar) := by abel
            rw [heq]
            exact ⟨fun h1 => by simpa using H.sub_mem hh h1, fun h1 => H.sub_mem hh h1⟩
          by_cases ha : a ∈ A
          · by_cases hma : a - tStar ∈ H
            · rw [if_pos ha, if_pos (hmem.mpr hma), if_pos ⟨ha, hma⟩]; ring
            · rw [if_pos ha, if_neg (fun h' => hma (hmem.mp h')), if_neg (fun h' => hma h'.2)]; ring
          · rw [if_neg ha, zero_mul, if_neg (fun h' => ha h'.1)]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun a : G => a ∈ A ∧ a - tStar ∈ H)).card =
            maxCosetInter A H := by
          rw [← htStar]
          unfold cosetInterCard
          congr 1
          ext a
          simp
        rw [hcard]
        ring
      have hac : AbsCont (Dist.uniformSubgroup H) ((Dist.uniform A hA).conv T) := by
        intro h hh
        rw [Dist.uniformSubgroup_p] at hh
        have hhH : h ∈ H := by
          by_contra hn; simp [hn] at hh
        rw [hconv_val h hhH]
        positivity
      have hkl : DKL (Dist.uniformSubgroup H) ((Dist.uniform A hA).conv T) =
          Real.logb 2 ((A.card : ℝ) / (maxCosetInter A H : ℝ)) := by
        unfold DKL
        have hterm : ∀ h : G,
            (Dist.uniformSubgroup H).p h *
              Real.logb 2 ((Dist.uniformSubgroup H).p h / ((Dist.uniform A hA).conv T).p h) =
            if h ∈ H then
              (1 / ((Dist.subgroupFinset H).card : ℝ)) *
                Real.logb 2 ((A.card : ℝ) / (maxCosetInter A H : ℝ))
            else 0 := by
          intro h
          by_cases hh : h ∈ H
          · rw [if_pos hh, Dist.uniformSubgroup_p, if_pos hh, hconv_val h hh]
            have hratio : (1 / ((Dist.subgroupFinset H).card : ℝ)) /
                ((maxCosetInter A H : ℝ) / ((A.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ))) =
                (A.card : ℝ) / (maxCosetInter A H : ℝ) := by
              field_simp [hApos.ne', hHpos.ne', hmpos.ne']
            rw [hratio]
          · rw [if_neg hh, Dist.uniformSubgroup_p, if_neg hh, zero_mul]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard : (Finset.univ.filter (fun h : G => h ∈ H)).card = (Dist.subgroupFinset H).card := rfl
        rw [hcard]
        field_simp [hHpos.ne']
      have ⟨_, hbdd, _⟩ := tauAMinus_set_nonempty_bddBelow A hA (Dist.uniformSubgroup H)
      exact hkl ▸ csInf_le hbdd ⟨T, hac, rfl⟩
    · -- Lower bound: for every T with AbsCont U_H (U_A + T), DKL ≥ logb 2 (|A| / m_A(H))
      have ⟨hne, _, _⟩ := tauAMinus_set_nonempty_bddBelow A hA (Dist.uniformSubgroup H)
      refine le_csInf hne (fun r ⟨T, hTac, hr⟩ => ?_)
      rw [hr]
      let Q : Dist G := (Dist.uniform A hA).conv T
      have hmass_le : ∑ h ∈ Dist.subgroupFinset H, Q.p h ≤
          (maxCosetInter A H : ℝ) / (A.card : ℝ) := by
        have hQ : ∀ h : G, Q.p h = ∑ t : G, T.p t * (Dist.uniform A hA).p (h - t) := by
          intro h; dsimp [Q]; rw [Dist.conv_comm, Dist.conv_p]
        simp_rw [hQ]
        rw [Finset.sum_comm]
        have hinner : ∀ t : G, ∑ h ∈ Dist.subgroupFinset H, T.p t * (Dist.uniform A hA).p (h - t) ≤
            T.p t * ((maxCosetInter A H : ℝ) / (A.card : ℝ)) := by
          intro t
          rw [← Finset.mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (T.nonneg t)
          simp_rw [Dist.uniform_p]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard_le : ((Dist.subgroupFinset H).filter (fun h => h - t ∈ A)).card ≤
              maxCosetInter A H := by
            have heq : ((Dist.subgroupFinset H).filter (fun h => h - t ∈ A)).card =
                cosetInterCard A H (-t) := by
              unfold cosetInterCard
              refine Finset.card_bij (fun h _ => h - t) ?_ ?_ ?_
              · intro h hh
                rcases Finset.mem_filter.mp hh with ⟨hhH, hhtA⟩
                refine Finset.mem_filter.mpr ⟨hhtA, ?_⟩
                rw [sub_neg_eq_add, sub_add_cancel]
                exact Dist.mem_subgroupFinset.mp hhH
              · intro h₁ _ h₂ _ heq; exact sub_left_injective heq
              · intro a ha
                rcases Finset.mem_filter.mp ha with ⟨haA, haH⟩
                refine ⟨a + t, Finset.mem_filter.mpr ⟨Dist.mem_subgroupFinset.mpr ?_, ?_⟩,
                  add_sub_cancel_right a t⟩
                · rwa [sub_neg_eq_add] at haH
                · rwa [add_sub_cancel_right]
            rw [heq]
            exact cosetInterCard_le_max A H (-t)
          have hcast : (((Dist.subgroupFinset H).filter (fun h => h - t ∈ A)).card : ℝ) ≤
              (maxCosetInter A H : ℝ) := Nat.cast_le.mpr hcard_le
          have := mul_le_mul_of_nonneg_right hcast (div_nonneg zero_le_one hApos.le)
          simpa [div_eq_mul_inv] using this
        calc ∑ t : G, ∑ h ∈ Dist.subgroupFinset H, T.p t * (Dist.uniform A hA).p (h - t)
            ≤ ∑ t : G, T.p t * ((maxCosetInter A H : ℝ) / (A.card : ℝ)) :=
              Finset.sum_le_sum (fun t _ => hinner t)
          _ = (maxCosetInter A H : ℝ) / (A.card : ℝ) := by
              rw [← Finset.sum_mul, T.sum_eq_one, one_mul]
      -- Use log(x) ≤ x - 1 (Jensen's inequality) on the ratio Q.p h / (mass / |H|)
      let M : ℝ := ∑ h ∈ Dist.subgroupFinset H, Q.p h
      have hMpos : 0 < M := by
        obtain ⟨h₀, hh₀⟩ := Dist.subgroupFinset_nonempty H
        have hUpos : 0 < (Dist.uniformSubgroup H).p h₀ := by
          rw [Dist.uniformSubgroup_p, if_pos (Dist.mem_subgroupFinset.mp hh₀)]
          positivity
        exact lt_of_lt_of_le (hTac h₀ hUpos)
          (Finset.single_le_sum (fun h _ => Q.nonneg h) hh₀)
      have hlog_step : Real.logb 2 (1 / M) ≤ DKL (Dist.uniformSubgroup H) Q := by
        have hKL_sub : DKL (Dist.uniformSubgroup H) Q - Real.logb 2 (1 / M) =
            (∑ h ∈ Dist.subgroupFinset H,
              (1 / ((Dist.subgroupFinset H).card : ℝ)) *
                Real.log (M / (((Dist.subgroupFinset H).card : ℝ) * Q.p h))) / Real.log 2 := by
          unfold DKL
          have hsum_H : ∑ h : G, (Dist.uniformSubgroup H).p h *
                Real.logb 2 ((Dist.uniformSubgroup H).p h / Q.p h) =
              ∑ h ∈ Dist.subgroupFinset H, (1 / ((Dist.subgroupFinset H).card : ℝ)) *
                Real.logb 2 ((1 / ((Dist.subgroupFinset H).card : ℝ)) / Q.p h) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Dist.subgroupFinset H))]
            · refine Finset.sum_congr rfl (fun h hh => ?_)
              rw [Dist.uniformSubgroup_p, if_pos (Dist.mem_subgroupFinset.mp hh)]
            · intro h _ hh
              rw [Dist.uniformSubgroup_p, if_neg (fun hm => hh (Dist.mem_subgroupFinset.mpr hm)),
                zero_mul]
          rw [hsum_H, Finset.sum_div]
          have hconst : Real.logb 2 (1 / M) = ∑ _h ∈ Dist.subgroupFinset H,
              (1 / ((Dist.subgroupFinset H).card : ℝ)) * Real.logb 2 (1 / M) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            field_simp [hHpos.ne']
          rw [hconst, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun h hh => ?_)
          have hUpos : 0 < (Dist.uniformSubgroup H).p h := by
            rw [Dist.uniformSubgroup_p, if_pos (Dist.mem_subgroupFinset.mp hh)]; positivity
          have hQh : 0 < Q.p h := hTac h hUpos
          have h1 : ((1 / ((Dist.subgroupFinset H).card : ℝ)) / Q.p h) / (1 / M) =
              M / (((Dist.subgroupFinset H).card : ℝ) * Q.p h) := by
            field_simp [hHpos.ne', hQh.ne', hMpos.ne']
          rw [← mul_sub, ← logb2_div (by positivity) (by positivity), h1, Real.logb, mul_div_assoc]
        have hsum_nn : 0 ≤ ∑ h ∈ Dist.subgroupFinset H,
            (1 / ((Dist.subgroupFinset H).card : ℝ)) *
              Real.log (M / (((Dist.subgroupFinset H).card : ℝ) * Q.p h)) := by
          have hterm : ∀ h ∈ Dist.subgroupFinset H,
              (1 / ((Dist.subgroupFinset H).card : ℝ)) - Q.p h / M ≤
                (1 / ((Dist.subgroupFinset H).card : ℝ)) *
                  Real.log (M / (((Dist.subgroupFinset H).card : ℝ) * Q.p h)) := by
            intro h hh
            have hUpos : 0 < (Dist.uniformSubgroup H).p h := by
              rw [Dist.uniformSubgroup_p, if_pos (Dist.mem_subgroupFinset.mp hh)]; positivity
            have hQh : 0 < Q.p h := hTac h hUpos
            have hlog := Real.log_le_sub_one_of_pos
              (div_pos (mul_pos hHpos hQh) hMpos)
            have hinv : Real.log (((Dist.subgroupFinset H).card : ℝ) * Q.p h / M) =
                - Real.log (M / (((Dist.subgroupFinset H).card : ℝ) * Q.p h)) := by
              rw [Real.log_div (by positivity) hMpos.ne', Real.log_div hMpos.ne' (by positivity)]
              ring
            have hmul := mul_le_mul_of_nonneg_left hlog (div_nonneg zero_le_one hHpos.le)
            have hrhs : (1 / ((Dist.subgroupFinset H).card : ℝ)) *
                (((Dist.subgroupFinset H).card : ℝ) * Q.p h / M - 1) =
                Q.p h / M - 1 / ((Dist.subgroupFinset H).card : ℝ) := by
              field_simp [hHpos.ne', hMpos.ne']
            rw [hinv, hrhs] at hmul
            linarith
          calc (0 : ℝ) = ∑ h ∈ Dist.subgroupFinset H,
                (1 / ((Dist.subgroupFinset H).card : ℝ) - Q.p h / M) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
                change 0 = ((Dist.subgroupFinset H).card : ℝ) * (1 / ((Dist.subgroupFinset H).card : ℝ)) - M / M
                field_simp [hHpos.ne', hMpos.ne']
                ring
            _ ≤ _ := Finset.sum_le_sum hterm
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        linarith [div_nonneg hsum_nn hlog2.le]
      have hlog_mono : Real.logb 2 ((A.card : ℝ) / (maxCosetInter A H : ℝ)) ≤ Real.logb 2 (1 / M) := by
        refine logb2_le_logb2 (div_pos hApos hmpos) ?_
        rw [div_le_div_iff₀ hmpos hMpos, one_mul]
        have := mul_le_mul_of_nonneg_left hmass_le hApos.le
        have hsimp : (A.card : ℝ) * ((maxCosetInter A H : ℝ) / (A.card : ℝ)) =
            (maxCosetInter A H : ℝ) := by field_simp [hApos.ne']
        linarith
      linarith
  -- Substitute into 2 * tauA
  unfold tauA
  rw [hminus, H_uniformSubgroup]
  have hrhs : Real.logb 2 ((A.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ) /
        ((maxCosetInter A H : ℝ) ^ 2)) =
      2 * Real.logb 2 ((A.card : ℝ) / (maxCosetInter A H : ℝ)) +
        Real.logb 2 ((Dist.subgroupFinset H).card : ℝ) - Real.logb 2 (A.card : ℝ) := by
    rw [logb2_div (by positivity) (by positivity), logb2_mul hApos.ne' hHpos.ne',
      logb2_pow, logb2_div hApos.ne' hmpos.ne']
    push_cast
    ring
  rw [hrhs]
  ring

/-! ### Subgroup Shrinking and Ruzsa Covering (Proposition 2.6) -/

/-- Largest prime factor of `m` (returns `0` for `m ≤ 1`, and the max prime divisor for `m ≥ 2`). -/
def maxPrimeFactor (m : ℕ) : ℕ :=
  m.primeFactors.sup id

theorem le_maxPrimeFactor {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m) (hm : m ≠ 0) :
    p ≤ maxPrimeFactor m :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩)

theorem maxPrimeFactor_le {m : ℕ} : maxPrimeFactor m ≤ m := by
  refine Finset.sup_le (fun p hp => ?_)
  rcases Nat.mem_primeFactors.mp hp with ⟨_, hpm, hm⟩
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hpm

theorem maxPrimeFactor_prime_pow {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    maxPrimeFactor (p ^ a) = p := by
  unfold maxPrimeFactor
  have ha0 : a ≠ 0 := by omega
  rw [Nat.primeFactors_pow p ha0, hp.primeFactors]
  simp

theorem one_le_maxPrimeFactor {m : ℕ} (hm : 2 ≤ m) : 1 ≤ maxPrimeFactor m := by
  obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  exact le_trans hp.one_lt.le (le_maxPrimeFactor hp hpm (by omega))

/-- Every finite abelian group of order `> 1` and torsion `m` has a subgroup of prime index `p ∣ m`. -/
private theorem exists_prime_index_subgroup_aux :
    ∀ (n : ℕ) {G : Type*} [AddCommGroup G] [Fintype G] {m : ℕ},
      HasTorsion m G → Fintype.card G = n → 1 < n →
      ∃ (K : AddSubgroup G) (p : ℕ),
        p.Prime ∧ p ∣ m ∧ Fintype.card G = p * (Dist.subgroupFinset K).card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ m htor hcard hn
    classical
    obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Fintype.card G ≠ 1)
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q hq_dvd
    let C : AddSubgroup G := AddSubgroup.zmultiples x
    have hC_card : Fintype.card C = q := by
      rw [Fintype.card_zmultiples, hx]
    have hq_m : q ∣ m := by
      rw [← hx]
      exact addOrderOf_dvd_of_nsmul_eq_zero (htor x)
    by_cases hfull : Fintype.card G = q
    · refine ⟨⊥, q, hq, hq_m, ?_⟩
      have hbot : (Dist.subgroupFinset (⊥ : AddSubgroup G)).card = 1 := by
        rw [Dist.subgroupFinset_card]
        exact Fintype.card_unique
      rw [hfull, hbot, mul_one]
    · have hC_le : Fintype.card C ≤ Fintype.card G := by
        rw [hC_card]; exact Nat.le_of_dvd (by omega) hq_dvd
      have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup C
      have hquot_mul : Fintype.card G = Fintype.card (G ⧸ C) * Fintype.card C := by
        simpa [Nat.card_eq_fintype_card] using hlag
      have hquot_gt1 : 1 < Fintype.card (G ⧸ C) := by
        rw [hC_card] at hquot_mul
        have : Fintype.card (G ⧸ C) ≠ 0 := by intro h0; rw [h0, zero_mul] at hquot_mul; omega
        have : Fintype.card (G ⧸ C) ≠ 1 := by intro h1; rw [h1, one_mul] at hquot_mul; exact hfull hquot_mul
        omega
      have hquot_lt : Fintype.card (G ⧸ C) < n := by
        rw [hC_card] at hquot_mul
        have hq2 : 2 ≤ q := hq.two_le
        nlinarith
      obtain ⟨Kbar, p, hp, hpm, hKbar⟩ :=
        ih (Fintype.card (G ⧸ C)) hquot_lt (hasTorsion_quotient htor C) rfl hquot_gt1
      let K : AddSubgroup G := Kbar.comap (QuotientAddGroup.mk' C)
      -- |K| = |Kbar| * |C|
      have hK_card : (Dist.subgroupFinset K).card = (Dist.subgroupFinset Kbar).card * Fintype.card C := by
        have hfib : ∀ c ∈ Dist.subgroupFinset Kbar,
            (Finset.univ.filter (fun g : G => QuotientAddGroup.mk' C g = c)).card = Fintype.card C := by
          intro c _
          induction c using QuotientAddGroup.induction_on with
          | H g₀ =>
            rw [← Dist.subgroupFinset_card C]
            refine Finset.card_bij (fun g _ => g - g₀) ?_ ?_ ?_
            · intro g hg
              rw [Dist.mem_subgroupFinset]
              have hq' := (Finset.mem_filter.mp hg).2
              change (g : G ⧸ C) = (g₀ : G ⧸ C) at hq'
              rw [QuotientAddGroup.eq] at hq'
              simpa [sub_eq_add_neg, add_comm] using C.neg_mem hq'
            · intro g₁ _ g₂ _ h; exact sub_left_injective h
            · intro k hk
              rw [Dist.mem_subgroupFinset] at hk
              refine ⟨k + g₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel_right k g₀⟩
              change ((k + g₀ : G) : G ⧸ C) = (g₀ : G ⧸ C)
              rw [QuotientAddGroup.eq]
              simpa using C.neg_mem hk
        have htot := Finset.card_eq_sum_card_fiberwise
          (s := Dist.subgroupFinset K) (t := Dist.subgroupFinset Kbar) (f := QuotientAddGroup.mk' C)
          (fun g hg => Finset.mem_coe.mpr ((Dist.mem_subgroupFinset (H := Kbar)).mpr
            ((Dist.mem_subgroupFinset (H := K)).mp (Finset.mem_coe.mp hg))))
        rw [htot]
        have hsum : ∀ c ∈ Dist.subgroupFinset Kbar,
            (Finset.filter (fun g => QuotientAddGroup.mk' C g = c) (Dist.subgroupFinset K)).card =
              Fintype.card C := by
          intro c hc
          have hfilt : Finset.filter (fun g => QuotientAddGroup.mk' C g = c) (Dist.subgroupFinset K) =
              Finset.univ.filter (fun g : G => QuotientAddGroup.mk' C g = c) := by
            ext g
            simp only [Finset.mem_filter, Dist.mem_subgroupFinset, Finset.mem_univ, true_and,
              and_iff_right_iff_imp]
            intro hgc
            change QuotientAddGroup.mk' C g ∈ Kbar
            rw [hgc]
            exact Dist.mem_subgroupFinset.mp hc
          rw [hfilt]
          exact hfib c hc
        rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
      refine ⟨K, p, hp, hpm, ?_⟩
      rw [hquot_mul, hKbar, hK_card]
      ring

/-- Subgroup shrinking via composition series: given `H ≤ G` of torsion `m ≥ 2` and `1 ≤ a < |H|`,
there exists `H' ≤ H` with `|H'| ≤ a` and `a < maxPrimeFactor m * |H'|`. -/
theorem exists_shrunk_subgroup {G : Type*} [AddCommGroup G] [Fintype G]
    {m : ℕ} (hm : 2 ≤ m) (htor : HasTorsion m G)
    (H : AddSubgroup G) {a : ℕ} (ha : 1 ≤ a) :
    ∃ H' : AddSubgroup G, H' ≤ H ∧ (Dist.subgroupFinset H').card ≤ a ∧
      ((Dist.subgroupFinset H).card ≤ a → H' = H) ∧
      (a < (Dist.subgroupFinset H).card → a < maxPrimeFactor m * (Dist.subgroupFinset H').card) := by
  classical
  have haux : ∀ (n : ℕ) (H : AddSubgroup G), (Dist.subgroupFinset H).card = n →
      ∃ H' : AddSubgroup G, H' ≤ H ∧ (Dist.subgroupFinset H').card ≤ a ∧
        ((Dist.subgroupFinset H).card ≤ a → H' = H) ∧
        (a < (Dist.subgroupFinset H).card → a < maxPrimeFactor m * (Dist.subgroupFinset H').card) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro H hcard
      by_cases hle : (Dist.subgroupFinset H).card ≤ a
      · exact ⟨H, le_rfl, hle, fun _ => rfl, fun hlt => absurd hle (not_le.mpr hlt)⟩
      · have hgt : a < (Dist.subgroupFinset H).card := not_le.mp hle
        have hn1 : 1 < n := by omega
        have hcardH : Fintype.card H = n := by rw [← Dist.subgroupFinset_card H, hcard]
        obtain ⟨Ksub, p, hp, hpm, hKcard⟩ :=
          exists_prime_index_subgroup_aux n (hasTorsion_subgroup htor H) hcardH hn1
        let K : AddSubgroup G := Ksub.map H.subtype
        have hK_le : K ≤ H := by
          intro x hx
          rcases AddSubgroup.mem_map.mp hx with ⟨⟨y, hy⟩, _, rfl⟩
          exact hy
        have hK_fin : (Dist.subgroupFinset K).card = (Dist.subgroupFinset Ksub).card := by
          refine Finset.card_bij (fun x _ => (⟨x, hK_le (Dist.mem_subgroupFinset.mp ‹_›)⟩ : H)) ?_ ?_ ?_
          · intro x hx
            rw [Dist.mem_subgroupFinset] at hx ⊢
            rcases AddSubgroup.mem_map.mp hx with ⟨⟨y, hy⟩, hyK, rfl⟩
            exact hyK
          · intro x₁ _ x₂ _ h; exact congrArg Subtype.val h
          · intro ⟨y, hy⟩ hyK
            rw [Dist.mem_subgroupFinset] at hyK
            exact ⟨y, Dist.mem_subgroupFinset.mpr (AddSubgroup.mem_map.mpr ⟨⟨y, hy⟩, hyK, rfl⟩), rfl⟩
        have hmul : (Dist.subgroupFinset H).card = p * (Dist.subgroupFinset K).card := by
          rw [Dist.subgroupFinset_card H, hKcard, hK_fin]
        have hp_le : p ≤ maxPrimeFactor m := le_maxPrimeFactor hp hpm (by omega)
        have hK_lt : (Dist.subgroupFinset K).card < n := by
          have hp2 : 2 ≤ p := hp.two_le
          have hKpos : 0 < (Dist.subgroupFinset K).card :=
            Finset.card_pos.mpr (Dist.subgroupFinset_nonempty K)
          nlinarith
        by_cases hKa : (Dist.subgroupFinset K).card ≤ a
        · refine ⟨K, hK_le, hKa, fun h => absurd h hle, fun _ => ?_⟩
          have h1 : a < p * (Dist.subgroupFinset K).card := by linarith
          exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hp_le)
        · obtain ⟨H', hH'le, hH'a, _, hH'gt⟩ := ih (Dist.subgroupFinset K).card hK_lt K rfl
          exact ⟨H', hH'le.trans hK_le, hH'a, fun h => absurd h hle,
            fun _ => hH'gt (not_le.mp hKa)⟩
  exact haux (Dist.subgroupFinset H).card H rfl

/-- Proposition 2.6 (core covering step): from `2 τ_A(U_H) ≤ log₂ R` and additive doubling to
a subgroup `H' ≤ G` with `|H'| ≤ |A|` and a covering set `X` of size `≤ p_max(m) * K * R`. -/
theorem covering_of_tauA_bound {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 2 ≤ m) (htor : HasTorsion m G)
    {A : Finset G} (hA : A.Nonempty) {K R : ℝ} (hK : 0 ≤ K) (hR : 1 ≤ R)
    {H : AddSubgroup G} (hτ : 2 * tauA A hA (Dist.uniformSubgroup H) ≤ Real.logb 2 R)
    (hdoub : ((A + A).card : ℝ) ≤ K * (A.card : ℝ) ∨ ((A - A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H' : AddSubgroup G) (X : Finset G),
      (Dist.subgroupFinset H').card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K * R ∧
      ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H' := by
  classical
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hHpos : (0 : ℝ) < ((Dist.subgroupFinset H).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty H))
  have hmpos : (0 : ℝ) < (maxCosetInter A H : ℝ) :=
    Nat.cast_pos.mpr (one_le_maxCosetInter hA H)
  -- Step 1: Extract |A| * |H| / m_A(H)^2 ≤ R and hence m_A(H) ≥ max(|A|, |H|) / R
  rw [tauA_uniformSubgroup A hA H] at hτ
  have hratio : (A.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ) / ((maxCosetInter A H : ℝ) ^ 2) ≤ R := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Real.logb] at hτ
    have hln : Real.log ((A.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ) / ((maxCosetInter A H : ℝ) ^ 2)) ≤
        Real.log R := (div_le_div_iff_of_pos_right hlog2).mp hτ
    exact (Real.log_le_log_iff (div_pos (mul_pos hApos hHpos) (sq_pos_of_pos hmpos)) (by linarith)).mp hln
  have hm_sq : (A.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ) ≤ R * (maxCosetInter A H : ℝ) ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos hmpos)] at hratio
  have hm_le_A : (maxCosetInter A H : ℝ) ≤ (A.card : ℝ) := Nat.cast_le.mpr (maxCosetInter_le_card_A A H)
  have hm_le_H : (maxCosetInter A H : ℝ) ≤ ((Dist.subgroupFinset H).card : ℝ) :=
    Nat.cast_le.mpr (maxCosetInter_le_card_H A H)
  have hm_ge_A : (A.card : ℝ) ≤ R * (maxCosetInter A H : ℝ) := by
    nlinarith
  have hm_ge_H : ((Dist.subgroupFinset H).card : ℝ) ≤ R * (maxCosetInter A H : ℝ) := by
    nlinarith
  -- Step 2: Ruzsa covering of A by translates of H
  obtain ⟨tStar, htStar⟩ := exists_maxCosetInter A H
  let B : Finset G := A.filter (fun a => a - tStar ∈ H)
  have hBcard : B.card = maxCosetInter A H := htStar
  have hBsub : B ⊆ A := Finset.filter_subset _ _
  have hBdiff : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ - b₂ ∈ H := by
    intro b₁ hb₁ b₂ hb₂
    have h1 := (Finset.mem_filter.mp hb₁).2
    have h2 := (Finset.mem_filter.mp hb₂).2
    have heq : b₁ - b₂ = (b₁ - tStar) - (b₂ - tStar) := by abel
    rw [heq]
    exact H.sub_mem h1 h2
  -- Cover A by X₀ translates of H with |X₀| * |B| ≤ K * |A|
  have hcovH : ∃ X₀ : Finset G,
      (X₀.card : ℝ) * (maxCosetInter A H : ℝ) ≤ K * (A.card : ℝ) ∧
      ∀ a ∈ A, ∃ x ∈ X₀, a - x ∈ H := by
    rcases hdoub with hadd | hsub
    · -- Sumset case: pairwise disjoint translates x + B
      let fam : Finset (Finset G) := A.powerset.filter (fun X =>
        ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → Disjoint (X.filter (· = x₁) + B) (X.filter (· = x₂) + B))
      -- Cleaner pairwise disjoint predicate directly on elements:
      let valid : Finset G → Prop := fun X =>
        X ⊆ A ∧ ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → Disjoint (B.image (x₁ + ·)) (B.image (x₂ + ·))
      let Svalid : Finset (Finset G) := A.powerset.filter valid
      have hSne : Svalid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset A,
        ⟨Finset.empty_subset A, fun _ hx => absurd hx (Finset.notMem_empty _)⟩⟩⟩
      obtain ⟨X₀, hX₀mem, hX₀max⟩ := Finset.exists_max_image Svalid Finset.card hSne
      rcases (Finset.mem_filter.mp hX₀mem).2 with ⟨hX₀A, hX₀disj⟩
      refine ⟨X₀, ?_, ?_⟩
      · -- |X₀| * |B| ≤ |A + A| ≤ K * |A|
        have hcard_union : (X₀.biUnion (fun x => B.image (x + ·))).card = X₀.card * B.card := by
          rw [Finset.card_biUnion (fun x₁ hx₁ x₂ hx₂ hne => hX₀disj x₁ hx₁ x₂ hx₂ hne)]
          have hconst : ∀ x ∈ X₀, (B.image (x + ·)).card = B.card := fun x _ =>
            Finset.card_image_of_injective B (add_right_injective x)
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hsub_sum : X₀.biUnion (fun x => B.image (x + ·)) ⊆ A + A := by
          intro z hz
          rcases Finset.mem_biUnion.mp hz with ⟨x, hxX, hzB⟩
          rcases Finset.mem_image.mp hzB with ⟨b, hbB, rfl⟩
          exact Finset.add_mem_add (hX₀A hxX) (hBsub hbB)
        have hnat : X₀.card * maxCosetInter A H ≤ (A + A).card := by
          rw [← hBcard, ← hcard_union]
          exact Finset.card_le_card hsub_sum
        have hreal : (X₀.card : ℝ) * (maxCosetInter A H : ℝ) ≤ ((A + A).card : ℝ) := by
          exact_mod_cast hnat
        exact hreal.trans hadd
      · intro a haA
        by_contra hnot
        push Not at hnot
        have ha_not_mem : a ∉ X₀ := fun hmem => hnot a hmem (by simp)
        have hdisj_a : ∀ x ∈ X₀, Disjoint (B.image (a + ·)) (B.image (x + ·)) := by
          intro x hxX
          rw [Finset.disjoint_left]
          intro z hza hzx
          rcases Finset.mem_image.mp hza with ⟨b₁, hb₁, rfl⟩
          rcases Finset.mem_image.mp hzx with ⟨b₂, hb₂, heq⟩
          have hax : a - x = b₂ - b₁ := by
            have : x + b₂ = a + b₁ := heq
            exact sub_eq_of_eq_add (by rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]; simpa [add_comm] using this.symm)
          exact hnot x hxX (hax ▸ hBdiff b₂ hb₂ b₁ hb₁)
        have hins_valid : insert a X₀ ∈ Svalid := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset haA hX₀A),
            ⟨Finset.insert_subset haA hX₀A, fun x₁ hx₁ x₂ hx₂ hne => ?_⟩⟩
          rcases Finset.mem_insert.mp hx₁ with rfl | hx₁' <;>
            rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
          · exact absurd rfl hne
          · exact hdisj_a x₂ hx₂'
          · exact (hdisj_a x₁ hx₁').symm
          · exact hX₀disj x₁ hx₁' x₂ hx₂' hne
        have hle := hX₀max (insert a X₀) hins_valid
        rw [Finset.card_insert_of_notMem ha_not_mem] at hle
        omega
    · -- Difference set case: pairwise disjoint translates x - B
      let valid : Finset G → Prop := fun X =>
        X ⊆ A ∧ ∀ x₁ ∈ X, ∀ x₂ ∈ X, x₁ ≠ x₂ → Disjoint (B.image (fun b => x₁ - b)) (B.image (fun b => x₂ - b))
      let Svalid : Finset (Finset G) := A.powerset.filter valid
      have hSne : Svalid.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset A,
        ⟨Finset.empty_subset A, fun _ hx => absurd hx (Finset.notMem_empty _)⟩⟩⟩
      obtain ⟨X₀, hX₀mem, hX₀max⟩ := Finset.exists_max_image Svalid Finset.card hSne
      rcases (Finset.mem_filter.mp hX₀mem).2 with ⟨hX₀A, hX₀disj⟩
      refine ⟨X₀, ?_, ?_⟩
      · have hcard_union : (X₀.biUnion (fun x => B.image (fun b => x - b))).card = X₀.card * B.card := by
          rw [Finset.card_biUnion (fun x₁ hx₁ x₂ hx₂ hne => hX₀disj x₁ hx₁ x₂ hx₂ hne)]
          have hconst : ∀ x ∈ X₀, (B.image (fun b => x - b)).card = B.card := fun x _ =>
            Finset.card_image_of_injective B (fun b₁ b₂ h => sub_right_injective h)
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        have hsub_diff : X₀.biUnion (fun x => B.image (fun b => x - b)) ⊆ A - A := by
          intro z hz
          rcases Finset.mem_biUnion.mp hz with ⟨x, hxX, hzB⟩
          rcases Finset.mem_image.mp hzB with ⟨b, hbB, rfl⟩
          exact Finset.sub_mem_sub (hX₀A hxX) (hBsub hbB)
        have hnat : X₀.card * maxCosetInter A H ≤ (A - A).card := by
          rw [← hBcard, ← hcard_union]
          exact Finset.card_le_card hsub_diff
        have hreal : (X₀.card : ℝ) * (maxCosetInter A H : ℝ) ≤ ((A - A).card : ℝ) := by
          exact_mod_cast hnat
        exact hreal.trans hsub
      · intro a haA
        by_contra hnot
        push Not at hnot
        have ha_not_mem : a ∉ X₀ := fun hmem => hnot a hmem (by simp)
        have hdisj_a : ∀ x ∈ X₀, Disjoint (B.image (fun b => a - b)) (B.image (fun b => x - b)) := by
          intro x hxX
          rw [Finset.disjoint_left]
          intro z hza hzx
          rcases Finset.mem_image.mp hza with ⟨b₁, hb₁, rfl⟩
          rcases Finset.mem_image.mp hzx with ⟨b₂, hb₂, heq⟩
          have hax : a - x = b₁ - b₂ := by
            have h1 : x - b₂ = a - b₁ := heq
            exact sub_eq_of_eq_add (by
              have h2 : a = x - b₂ + b₁ := eq_add_of_sub_eq h1.symm
              rw [h2]; abel)
          exact hnot x hxX (hax ▸ hBdiff b₁ hb₁ b₂ hb₂)
        have hins_valid : insert a X₀ ∈ Svalid := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset haA hX₀A),
            ⟨Finset.insert_subset haA hX₀A, fun x₁ hx₁ x₂ hx₂ hne => ?_⟩⟩
          rcases Finset.mem_insert.mp hx₁ with rfl | hx₁' <;>
            rcases Finset.mem_insert.mp hx₂ with rfl | hx₂'
          · exact absurd rfl hne
          · exact hdisj_a x₂ hx₂'
          · exact (hdisj_a x₁ hx₁').symm
          · exact hX₀disj x₁ hx₁' x₂ hx₂' hne
        have hle := hX₀max (insert a X₀) hins_valid
        rw [Finset.card_insert_of_notMem ha_not_mem] at hle
        omega
  obtain ⟨X₀, hX₀card, hX₀cov⟩ := hcovH
  -- Step 3: Shrink H to H' ≤ H with |H'| ≤ |A|
  obtain ⟨H', hH'le, hH'cardA, hH'eq, hH'gt⟩ :=
    exists_shrunk_subgroup hm htor H (Finset.card_pos.mpr hA)
  by_cases hHleA : (Dist.subgroupFinset H).card ≤ A.card
  · -- No shrinking needed; H' = H
    have hpmax1 : (1 : ℝ) ≤ (maxPrimeFactor m : ℝ) :=
      Nat.one_le_cast.mpr (one_le_maxPrimeFactor hm)
    refine ⟨H', X₀, hH'cardA, ?_, fun a ha => by rw [hH'eq hHleA]; exact hX₀cov a ha⟩
    have hX₀le : (X₀.card : ℝ) ≤ K * R := by
      have h1 : (X₀.card : ℝ) * (A.card : ℝ) ≤ K * R * (A.card : ℝ) := by
        nlinarith [hX₀card, hm_ge_A]
      nlinarith
    nlinarith
  · -- Shrink H into cosets of H'
    have hHgtA : A.card < (Dist.subgroupFinset H).card := not_le.mp hHleA
    have hA_lt_pH' : (A.card : ℝ) < (maxPrimeFactor m : ℝ) * ((Dist.subgroupFinset H').card : ℝ) := by
      exact_mod_cast hH'gt hHgtA
    -- Pick one representative in H for each coset of H' in H
    let q := QuotientAddGroup.mk' H'
    let Qset : Finset (G ⧸ H') := (Dist.subgroupFinset H).image q
    have hchoose : ∀ c ∈ Qset, ∃ y ∈ Dist.subgroupFinset H, q y = c := fun c hc =>
      Finset.mem_image.mp hc
    let reps : Finset G := Qset.attach.image (fun c => (hchoose c.1 c.2).choose)
    have hreps_card : reps.card * (Dist.subgroupFinset H').card ≤ (Dist.subgroupFinset H).card := by
      have hreps_le_Q : reps.card ≤ Qset.card :=
        (Finset.card_image_le).trans (by rw [Finset.card_attach])
      have hQ_mul : Qset.card * (Dist.subgroupFinset H').card = (Dist.subgroupFinset H).card := by
        have htot := Finset.card_eq_sum_card_fiberwise
          (s := Dist.subgroupFinset H) (t := Qset) (f := q)
          (fun h hh => Finset.mem_image_of_mem q hh)
        rw [htot]
        have hfib : ∀ c ∈ Qset, (Finset.filter (fun h => q h = c) (Dist.subgroupFinset H)).card =
            (Dist.subgroupFinset H').card := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨h₀, hh₀, rfl⟩
          have hh₀H : h₀ ∈ H := Dist.mem_subgroupFinset.mp hh₀
          refine Finset.card_bij (fun h _ => h - h₀) ?_ ?_ ?_
          · intro h hh
            rw [Dist.mem_subgroupFinset]
            have hqeq := (Finset.mem_filter.mp hh).2
            change (h : G ⧸ H') = (h₀ : G ⧸ H') at hqeq
            rw [QuotientAddGroup.eq] at hqeq
            simpa [sub_eq_add_neg, add_comm] using H'.neg_mem hqeq
          · intro h₁ _ h₂ _ heq; exact sub_left_injective heq
          · intro k hk
            rw [Dist.mem_subgroupFinset] at hk
            refine ⟨k + h₀, Finset.mem_filter.mpr
              ⟨Dist.mem_subgroupFinset.mpr (H.add_mem (hH'le hk) hh₀H), ?_⟩,
              add_sub_cancel_right k h₀⟩
            change ((k + h₀ : G) : G ⧸ H') = (h₀ : G ⧸ H')
            rw [QuotientAddGroup.eq]
            simpa using H'.neg_mem hk
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
      calc reps.card * (Dist.subgroupFinset H').card
          ≤ Qset.card * (Dist.subgroupFinset H').card := Nat.mul_le_mul_right _ hreps_le_Q
        _ = (Dist.subgroupFinset H).card := hQ_mul
    let X : Finset G := X₀ + reps
    refine ⟨H', X, hH'cardA, ?_, ?_⟩
    · have hX_le : (X.card : ℝ) ≤ (X₀.card : ℝ) * (reps.card : ℝ) := by
        exact_mod_cast Finset.card_add_le
      have hH'pos : (0 : ℝ) < ((Dist.subgroupFinset H').card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty H'))
      have hreps_R : (reps.card : ℝ) * ((Dist.subgroupFinset H').card : ℝ) ≤
          ((Dist.subgroupFinset H).card : ℝ) := by exact_mod_cast hreps_card
      have hX₀_le : (X₀.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ) ≤ K * R * (A.card : ℝ) := by
        nlinarith [hX₀card, hm_ge_H]
      have hprod_le : (X₀.card : ℝ) * (reps.card : ℝ) * ((Dist.subgroupFinset H').card : ℝ) ≤
          K * R * (A.card : ℝ) := by
        have h1 : (X₀.card : ℝ) * ((reps.card : ℝ) * ((Dist.subgroupFinset H').card : ℝ)) ≤
            (X₀.card : ℝ) * ((Dist.subgroupFinset H).card : ℝ) :=
          mul_le_mul_of_nonneg_left hreps_R (Nat.cast_nonneg _)
        linarith
      have hKR_nn : 0 ≤ K * R := mul_nonneg hK (by linarith)
      have h2 : K * R * (A.card : ℝ) ≤
          (maxPrimeFactor m : ℝ) * K * R * ((Dist.subgroupFinset H').card : ℝ) := by
        nlinarith
      have h3 : (X.card : ℝ) * ((Dist.subgroupFinset H').card : ℝ) ≤
          (maxPrimeFactor m : ℝ) * K * R * ((Dist.subgroupFinset H').card : ℝ) := by
        nlinarith
      exact le_of_mul_le_mul_right h3 hH'pos
    · intro a ha
      obtain ⟨x, hxX₀, haxH⟩ := hX₀cov a ha
      have hmemQ : q (a - x) ∈ Qset := Finset.mem_image_of_mem q (Dist.mem_subgroupFinset.mpr haxH)
      let y : G := (hchoose (q (a - x)) hmemQ).choose
      have hy_rep : y ∈ reps :=
        Finset.mem_image.mpr ⟨⟨q (a - x), hmemQ⟩, Finset.mem_attach _ _, rfl⟩
      have hyq : q y = q (a - x) := (hchoose (q (a - x)) hmemQ).choose_spec.2
      refine ⟨x + y, Finset.add_mem_add hxX₀ hy_rep, ?_⟩
      change (y : G ⧸ H') = ((a - x : G) : G ⧸ H') at hyq
      rw [QuotientAddGroup.eq] at hyq
      simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hyq

/-! ### Valid Penalty Bounds (Definition 1.2) and Chain-Power Ensemble Lemma (Lemma 3.1) -/

/-- A real number `B ≥ 0` is a valid diagonal PFR penalty constant for torsion `m`
(matching Definition 1.2, eq. (1.1)). -/
def ValidDiagBound.{u} (m : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (G : Type u) [AddCommGroup G] [Fintype G], HasTorsion m G →
    ∀ (τ : Dist G → ℝ), TwoSidedAdmissible τ → ∀ (X : Dist G),
      ∃ H : AddSubgroup G, 2 * τ (Dist.uniformSubgroup H) ≤ 2 * τ X + B * ruzsaDist X X

/-- A real number `B_+ ≥ 0` is a valid sum-doubling PFR penalty constant for torsion `m`. -/
def ValidSumBound.{u} (m : ℕ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ (G : Type u) [AddCommGroup G] [Fintype G], HasTorsion m G →
    ∀ (τ : Dist G → ℝ), TwoSidedAdmissible τ → ∀ (X : Dist G),
      ∃ H : AddSubgroup G, 2 * τ (Dist.uniformSubgroup H) ≤ 2 * τ X + B * ruzsaDist X X.neg

/-- Covering corollary of `ValidDiagBound` and `ValidSumBound` (Proposition 2.6). -/
theorem covering_of_validDiagBound_diff {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 2 ≤ m) (htor : HasTorsion m G)
    {B : ℝ} (hB : ValidDiagBound.{0} m B)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hdoub : ((A - A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H' : AddSubgroup G) (X : Finset G),
      (Dist.subgroupFinset H').card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1 + B) ∧
      ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H' := by
  classical
  obtain ⟨H, hH⟩ := hB.2 G htor (tauA A hA) (tauA_twoSidedAdmissible A hA) (Dist.uniform A hA)
  rw [tauA_uniform_eq_zero, mul_zero, zero_add] at hH
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hKpos : 0 < K := by linarith
  have hdiff_ne : (A - A).Nonempty := by
    obtain ⟨a, ha⟩ := hA; exact ⟨0, by simpa using Finset.sub_mem_sub ha ha⟩
  have hdist : ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA) ≤ Real.logb 2 K := by
    rw [ruzsaDist_self_eq, H_uniform A hA]
    have hsupp : ∀ z : G, 0 < ((Dist.uniform A hA).sub (Dist.uniform A hA)).p z → z ∈ A - A := by
      intro z hz
      rw [Dist.sub_eq_conv_neg, Dist.conv_p] at hz
      by_contra hnot
      have h0 : ∑ x : G, (Dist.uniform A hA).p x * (Dist.uniform A hA).neg.p (z - x) = 0 := by
        refine Finset.sum_eq_zero (fun x _ => ?_)
        rw [Dist.uniform_p, Dist.neg_p, Dist.uniform_p]
        split_ifs with hx hzx
        · exfalso
          apply hnot
          have heq : z = x - (-(z - x)) := by abel
          rw [heq]
          exact Finset.sub_mem_sub hx hzx
        · ring
        · ring
        · ring
      linarith
    have hHle := H_le_log_supp ((Dist.uniform A hA).sub (Dist.uniform A hA)) hdiff_ne hsupp
    have hlogK : Real.logb 2 ((A - A).card : ℝ) - Real.logb 2 (A.card : ℝ) ≤ Real.logb 2 K := by
      have hAApos : (0 : ℝ) < ((A - A).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hdiff_ne)
      rw [← logb2_div hAApos.ne' hApos.ne']
      refine logb2_le_logb2 (div_pos hAApos hApos) ?_
      rwa [div_le_iff₀ hApos]
    linarith
  have hτ_le : 2 * tauA A hA (Dist.uniformSubgroup H) ≤ Real.logb 2 (K ^ B) := by
    have hlog_pow : Real.logb 2 (K ^ B) = B * Real.logb 2 K := by
      simp [Real.logb, Real.log_rpow hKpos, mul_div_assoc]
    rw [hlog_pow]
    exact hH.trans (mul_le_mul_of_nonneg_left hdist hB.1)
  have hKB_ge1 : 1 ≤ K ^ B := Real.one_le_rpow hK hB.1
  obtain ⟨H', X, hH'A, hXcard, hXcov⟩ :=
    covering_of_tauA_bound hm htor hA (by linarith) hKB_ge1 hτ_le (Or.inr hdoub)
  refine ⟨H', X, hH'A, ?_, hXcov⟩
  have hrpow : K * K ^ B = K ^ (1 + B) := by
    rw [Real.rpow_add hKpos, Real.rpow_one]
  calc (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K * K ^ B := hXcard
    _ = (maxPrimeFactor m : ℝ) * (K * K ^ B) := by ring
    _ = (maxPrimeFactor m : ℝ) * K ^ (1 + B) := by rw [hrpow]

theorem covering_of_validSumBound_add {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 2 ≤ m) (htor : HasTorsion m G)
    {B : ℝ} (hB : ValidSumBound.{0} m B)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hdoub : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H' : AddSubgroup G) (X : Finset G),
      (Dist.subgroupFinset H').card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1 + B) ∧
      ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H' := by
  classical
  obtain ⟨H, hH⟩ := hB.2 G htor (tauA A hA) (tauA_twoSidedAdmissible A hA) (Dist.uniform A hA)
  rw [tauA_uniform_eq_zero, mul_zero, zero_add] at hH
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
  have hKpos : 0 < K := by linarith
  have hsum_ne : (A + A).Nonempty := by
    obtain ⟨a, ha⟩ := hA; exact ⟨a + a, Finset.add_mem_add ha ha⟩
  have hdist : ruzsaDist (Dist.uniform A hA) (Dist.uniform A hA).neg ≤ Real.logb 2 K := by
    rw [ruzsaDist_self_neg_eq, H_uniform A hA]
    have hsupp : ∀ z : G, 0 < ((Dist.uniform A hA).conv (Dist.uniform A hA)).p z → z ∈ A + A := by
      intro z hz
      rw [Dist.conv_p] at hz
      by_contra hnot
      have h0 : ∑ x : G, (Dist.uniform A hA).p x * (Dist.uniform A hA).p (z - x) = 0 := by
        refine Finset.sum_eq_zero (fun x _ => ?_)
        rw [Dist.uniform_p, Dist.uniform_p]
        split_ifs with hx hzx
        · exfalso
          apply hnot
          have heq : z = x + (z - x) := by abel
          rw [heq]
          exact Finset.add_mem_add hx hzx
        · ring
        · ring
        · ring
      linarith
    have hHle := H_le_log_supp ((Dist.uniform A hA).conv (Dist.uniform A hA)) hsum_ne hsupp
    have hlogK : Real.logb 2 ((A + A).card : ℝ) - Real.logb 2 (A.card : ℝ) ≤ Real.logb 2 K := by
      have hAApos : (0 : ℝ) < ((A + A).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hsum_ne)
      rw [← logb2_div hAApos.ne' hApos.ne']
      refine logb2_le_logb2 (div_pos hAApos hApos) ?_
      rwa [div_le_iff₀ hApos]
    linarith
  have hτ_le : 2 * tauA A hA (Dist.uniformSubgroup H) ≤ Real.logb 2 (K ^ B) := by
    have hlog_pow : Real.logb 2 (K ^ B) = B * Real.logb 2 K := by
      simp [Real.logb, Real.log_rpow hKpos, mul_div_assoc]
    rw [hlog_pow]
    exact hH.trans (mul_le_mul_of_nonneg_left hdist hB.1)
  have hKB_ge1 : 1 ≤ K ^ B := Real.one_le_rpow hK hB.1
  obtain ⟨H', X, hH'A, hXcard, hXcov⟩ :=
    covering_of_tauA_bound hm htor hA (by linarith) hKB_ge1 hτ_le (Or.inl hdoub)
  refine ⟨H', X, hH'A, ?_, hXcov⟩
  have hrpow : K * K ^ B = K ^ (1 + B) := by
    rw [Real.rpow_add hKpos, Real.rpow_one]
  calc (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K * K ^ B := hXcard
    _ = (maxPrimeFactor m : ℝ) * (K * K ^ B) := by ring
    _ = (maxPrimeFactor m : ℝ) * K ^ (1 + B) := by rw [hrpow]

theorem validDiagBound_to_validSumBound.{u} {m : ℕ} {B : ℝ} (hB : ValidDiagBound.{u} m B) :
    ValidSumBound.{u} m (2 * B) := by
  refine ⟨by linarith [hB.1], fun G _ _ htor τ hτ X => ?_⟩
  obtain ⟨H, hH⟩ := hB.2 G htor τ hτ X
  refine ⟨H, ?_⟩
  have htri := ruzsaDist_self_le_two_self_neg X
  nlinarith [hB.1]

theorem covering_of_validDiagBound_add {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {m : ℕ} (hm : 2 ≤ m) (htor : HasTorsion m G)
    {B : ℝ} (hB : ValidDiagBound.{0} m B)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hdoub : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H' : AddSubgroup G) (X : Finset G),
      (Dist.subgroupFinset H').card ≤ A.card ∧
      (X.card : ℝ) ≤ (maxPrimeFactor m : ℝ) * K ^ (1 + 2 * B) ∧
      ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H' :=
  covering_of_validSumBound_add hm htor (validDiagBound_to_validSumBound hB) hA hK hdoub

/-! ### Chain-Power Penalty and Ensemble Lemma (Lemma 3.1) -/

/-- Recursive chain-power penalty `τ^[N](Z) = ∑_{k=1}^N τ(Z_k | Z_{<k})` on `Fin N → G`. -/
noncomputable def tauChain {G : Type*} [AddCommGroup G] [Fintype G]
    (τ : Dist G → ℝ) : ∀ (N : ℕ), Dist (Fin N → G) → ℝ
  | 0, _ => 0
  | n + 1, Z =>
    tauChain τ n (Z.map Fin.init) +
      condPenalty τ (Z.map (fun f => (f (Fin.last n), Fin.init f)))

/-- Non-dependent `Fin.snoc` specialized to constant codomain `G`. -/
private def snocG {n : ℕ} {G : Type*} (u : Fin n → G) (v : G) : Fin (n + 1) → G :=
  Fin.snoc (α := fun _ => G) u v

private theorem snocG_last {n : ℕ} {G : Type*} (u : Fin n → G) (v : G) :
    snocG u v (Fin.last n) = v :=
  Fin.snoc_last (α := fun _ => G) v u

private theorem snocG_castSucc {n : ℕ} {G : Type*} (u : Fin n → G) (v : G) (j : Fin n) :
    snocG u v j.castSucc = u j :=
  Fin.snoc_castSucc (α := fun _ => G) v u j

private theorem init_snocG {n : ℕ} {G : Type*} (u : Fin n → G) (v : G) :
    Fin.init (snocG u v) = u :=
  Fin.init_snoc (α := fun _ => G) v u

private theorem snocG_init_self {n : ℕ} {G : Type*} (f : Fin (n + 1) → G) :
    snocG (Fin.init f) (f (Fin.last n)) = f :=
  Fin.snoc_init_self (α := fun _ => G) f

/-- Helper equivalence `(Fin (n + 1) → G) ≃ (Fin n → G) × G`. -/
private def finSuccSplitEquiv (n : ℕ) (G : Type*) : (Fin (n + 1) → G) ≃ (Fin n → G) × G where
  toFun := fun f => (Fin.init f, f (Fin.last n))
  invFun := fun p => snocG p.1 p.2
  left_inv := fun f => snocG_init_self f
  right_inv := fun ⟨u, v⟩ => Prod.ext (init_snocG u v) (snocG_last u v)

/-- Helper equivalence `(Fin (n + 1) → G) ≃ G × (Fin n → G)` putting `Fin.last n` first. -/
private def finSuccSplitSwapEquiv (n : ℕ) (G : Type*) : (Fin (n + 1) → G) ≃ G × (Fin n → G) where
  toFun := fun f => (f (Fin.last n), Fin.init f)
  invFun := fun p => snocG p.2 p.1
  left_inv := fun f => snocG_init_self f
  right_inv := fun ⟨v, u⟩ => Prod.ext (snocG_last u v) (init_snocG u v)

/-- Property (1) of Lemma 3.1: `tauChain τ N` is two-sided admissible. -/
theorem tauChain_twoSidedAdmissible {G : Type*} [AddCommGroup G] [Fintype G]
    {τ : Dist G → ℝ} (hτ : TwoSidedAdmissible τ) :
    ∀ N : ℕ, TwoSidedAdmissible (tauChain τ N)
  | 0 =>
    { trans_inv := fun _ _ => rfl
      cond_bound := fun μ => by
        have hcp : condPenalty (tauChain τ 0) μ = 0 := by
          unfold condPenalty tauChain; simp
        rw [hcp]
        change |0 - 0| ≤ (1 / 2) * I_mut μ
        rw [sub_self, abs_zero]
        exact mul_nonneg (by norm_num) (I_mut_nonneg μ) }
  | n + 1 =>
    have ih := tauChain_twoSidedAdmissible hτ n
    { trans_inv := fun Z g => by
        dsimp only [tauChain]
        have hinit : (Z.translate g).map Fin.init = (Z.map Fin.init).translate (Fin.init g) := by
          unfold Dist.translate
          rw [Dist.map_comp, Dist.map_comp]
          rfl
        rw [hinit, ih.trans_inv]
        congr 1
        let μ₀ : Dist (G × (Fin n → G)) :=
          Z.map (fun f => (f (Fin.last n), Fin.init f))
        have hrel : (Z.translate g).map (fun f => (f (Fin.last n), Fin.init f)) =
            (μ₀.map (fun p => (p.1 + g (Fin.last n), p.2))).map
              (fun p => (p.1, p.2 + Fin.init g)) := by
          dsimp [μ₀, Dist.translate]
          rw [Dist.map_comp, Dist.map_comp, Dist.map_comp]
          rfl
        rw [hrel]
        have h1 := condPenalty_map_equiv_right τ
          (μ₀.map (fun p => (p.1 + g (Fin.last n), p.2))) (Equiv.addRight (Fin.init g))
        change condPenalty τ ((μ₀.map (fun p => (p.1 + g (Fin.last n), p.2))).map
          (fun p => (p.1, Equiv.addRight (Fin.init g) p.2))) = _
        rw [h1]
        unfold condPenalty
        have hsnd : (μ₀.map (fun p => (p.1 + g (Fin.last n), p.2))).snd = μ₀.snd := by
          rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ₀
        rw [hsnd]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Dist.condFst_map_left μ₀ (· + g (Fin.last n)) u]
        exact congrArg (μ₀.snd.p u * ·) (hτ.trans_inv (μ₀.condFst u) (g (Fin.last n)))
      cond_bound := fun {ι} _ μ => by
        -- Split μ : Dist ((Fin (n+1) → G) × ι) into ((Z_init, Z_last), D)
        let ν : Dist (((Fin n → G) × G) × ι) :=
          μ.map (fun p => ((Fin.init p.1, p.1 (Fin.last n)), p.2))
        have hI_split : I_mut μ =
            I_mut (ν.map (fun q => (q.1.1, q.2))) +
              I_cmut (ν.map (fun q => ((q.1.2, q.2), q.1.1))) := by
          have hI_eq : I_mut ν = I_mut μ := by
            change I_mut (μ.map (fun p => ((finSuccSplitEquiv n G) p.1, (Equiv.refl ι) p.2))) = I_mut μ
            exact I_mut_map_equiv μ (finSuccSplitEquiv n G) (Equiv.refl ι)
          rw [← hI_eq]
          exact I_mut_chain_rule ν
        -- First term: |tauChain n (Z_init | D) - tauChain n Z_init| ≤ (1/2) I(Z_init : D)
        have hterm1 : |∑ d : ι, μ.snd.p d * tauChain τ n ((μ.condFst d).map Fin.init) -
              tauChain τ n (μ.fst.map Fin.init)| ≤
            (1 / 2) * I_mut (ν.map (fun q => (q.1.1, q.2))) := by
          let μ_init : Dist ((Fin n → G) × ι) := μ.map (fun p => (Fin.init p.1, p.2))
          have hμ_eq : μ_init = ν.map (fun q => (q.1.1, q.2)) := by
            dsimp [μ_init, ν]; rw [Dist.map_comp]; rfl
          have hfst : μ_init.fst = μ.fst.map Fin.init := by
            rw [← Dist.map_fst_eq_fst, Dist.map_comp, ← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
          have hsnd : μ_init.snd = μ.snd := by
            rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ
          have hcp : condPenalty (tauChain τ n) μ_init =
              ∑ d : ι, μ.snd.p d * tauChain τ n ((μ.condFst d).map Fin.init) := by
            unfold condPenalty
            rw [hsnd]
            refine Finset.sum_congr rfl (fun d _ => ?_)
            rw [Dist.condFst_map_left μ Fin.init d]
          rw [← hcp, ← hfst, ← hμ_eq]
          exact ih.cond_bound μ_init
        -- Second term: |∑_d P(d) τ(Z_last | Z_init, D=d) - τ(Z_last | Z_init)| ≤ (1/2) I(Z_last : D | Z_init)
        have hterm2 : |∑ d : ι, μ.snd.p d *
                condPenalty τ ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))) -
              condPenalty τ (μ.fst.map (fun f => (f (Fin.last n), Fin.init f)))| ≤
            (1 / 2) * I_cmut (ν.map (fun q => ((q.1.2, q.2), q.1.1))) := by
          let ξ : Dist ((G × ι) × (Fin n → G)) := ν.map (fun q => ((q.1.2, q.2), q.1.1))
          have hξ_snd : ξ.snd = μ.fst.map Fin.init := by
            rw [← Dist.map_snd_eq_snd, Dist.map_comp, Dist.map_comp,
              ← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
          have hξ_p : ∀ (v : G) (d : ι) (u : Fin n → G),
              ξ.p ((v, d), u) = μ.p (snocG u v, d) := by
            intro v d u
            let eqv : (Fin (n + 1) → G) × ι ≃ (G × ι) × (Fin n → G) :=
              { toFun := fun p => ((p.1 (Fin.last n), p.2), Fin.init p.1)
                invFun := fun q => (snocG q.2 q.1.1, q.1.2)
                left_inv := fun ⟨f, d⟩ => Prod.ext (snocG_init_self f) rfl
                right_inv := fun ⟨⟨v, d⟩, u⟩ => Prod.ext (Prod.ext (snocG_last u v) rfl) (init_snocG u v) }
            have hξ_eq : ξ = μ.map eqv := by dsimp [ξ, ν]; rw [Dist.map_comp]; rfl
            rw [hξ_eq]
            exact Dist.map_p_equiv μ eqv ((v, d), u)
          have hpair_p : ∀ (X : Dist (Fin (n + 1) → G)) (v : G) (u : Fin n → G),
              (X.map (fun f => (f (Fin.last n), Fin.init f))).p (v, u) = X.p (snocG u v) := by
            intro X v u
            exact Dist.map_p_equiv X (finSuccSplitSwapEquiv n G) (v, u)
          -- Rewrite LHS as ∑ u, ξ.snd.p u * (condPenalty τ (ξ.condFst u) - τ (ξ.condFst u).fst)
          have hLHS : ∑ d : ι, μ.snd.p d *
                condPenalty τ ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))) =
              ∑ u : Fin n → G, ξ.snd.p u * condPenalty τ (ξ.condFst u) := by
            unfold condPenalty
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun d _ => ?_))
            -- Check weights: μ.snd.p d * ((μ.condFst d).map ...).snd.p u = ξ.snd.p u * (ξ.condFst u).snd.p d
            have hw : μ.snd.p d * ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))).snd.p u =
                ξ.snd.p u * (ξ.condFst u).snd.p d := by
              have hL : μ.snd.p d * ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))).snd.p u =
                  ∑ v : G, μ.snd.p d * ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))).p (v, u) := by
                rw [Dist.snd_p ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))) u, Finset.mul_sum]
              have hR : ξ.snd.p u * (ξ.condFst u).snd.p d =
                  ∑ v : G, ξ.snd.p u * (ξ.condFst u).p (v, d) := by
                rw [Dist.snd_p (ξ.condFst u) d, Finset.mul_sum]
              rw [hL, hR]
              refine Finset.sum_congr rfl (fun v _ => ?_)
              rw [hpair_p, μ.mul_condFst_p, ← hξ_p, ξ.mul_condFst_p]
            by_cases hpos : 0 < ξ.snd.p u * (ξ.condFst u).snd.p d
            · have hu : 0 < ξ.snd.p u := by
                by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (ξ.snd.nonneg u); simp [h0] at hpos
              have hd_u : 0 < (ξ.condFst u).snd.p d := by
                by_contra hle; have h0 := le_antisymm (not_lt.mp hle) ((ξ.condFst u).snd.nonneg d); simp [h0] at hpos
              have hpos' : 0 < μ.snd.p d * ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))).snd.p u := by
                rwa [hw]
              have hd : 0 < μ.snd.p d := by
                by_contra hle; have h0 := le_antisymm (not_lt.mp hle) (μ.snd.nonneg d); simp [h0] at hpos'
              have hu_d : 0 < ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))).snd.p u := by
                by_contra hle
                have h0 := le_antisymm (not_lt.mp hle) (((μ.condFst d).map _).snd.nonneg u)
                simp [h0] at hpos'
              have hlaw : ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))).condFst u =
                  (ξ.condFst u).condFst d := by
                ext v
                rw [Dist.condFst_p_of_pos hu_d, Dist.condFst_p_of_pos hd_u, hpair_p,
                  Dist.condFst_p_of_pos hd, Dist.condFst_p_of_pos hu, hξ_p]
                rw [div_div, div_div, hw]
              rw [← mul_assoc, ← mul_assoc, hw, hlaw]
            · have h0 : ξ.snd.p u * (ξ.condFst u).snd.p d = 0 :=
                le_antisymm (not_lt.mp hpos) (mul_nonneg (ξ.snd.nonneg u) ((ξ.condFst u).snd.nonneg d))
              have h0' : μ.snd.p d * ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))).snd.p u = 0 :=
                hw.trans h0
              rw [← mul_assoc, ← mul_assoc, h0', h0, zero_mul, zero_mul]
          have hRHS : condPenalty τ (μ.fst.map (fun f => (f (Fin.last n), Fin.init f))) =
              ∑ u : Fin n → G, ξ.snd.p u * τ (ξ.condFst u).fst := by
            unfold condPenalty
            have hsnd' : (μ.fst.map (fun f => (f (Fin.last n), Fin.init f))).snd = ξ.snd := by
              rw [hξ_snd, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
            rw [hsnd']
            refine Finset.sum_congr rfl (fun u _ => ?_)
            by_cases hu : 0 < ξ.snd.p u
            · congr 2
              have hu' : 0 < (μ.fst.map (fun f => (f (Fin.last n), Fin.init f))).snd.p u := by rwa [hsnd']
              ext v
              rw [Dist.condFst_p_of_pos hu', hsnd', hpair_p, Dist.fst_p, Dist.fst_p]
              simp_rw [Dist.condFst_p_of_pos hu, hξ_p]
              rw [← Finset.sum_div]
            · have hu0 : ξ.snd.p u = 0 := le_antisymm (not_lt.mp hu) (ξ.snd.nonneg u)
              simp [hu0]
          rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
          unfold I_cmut
          rw [Finset.mul_sum]
          calc |∑ u : Fin n → G, (ξ.snd.p u * condPenalty τ (ξ.condFst u) - ξ.snd.p u * τ (ξ.condFst u).fst)|
              ≤ ∑ u : Fin n → G, |ξ.snd.p u * (condPenalty τ (ξ.condFst u) - τ (ξ.condFst u).fst)| := by
                simp_rw [← mul_sub]; exact Finset.abs_sum_le_sum_abs _ _
            _ = ∑ u : Fin n → G, ξ.snd.p u * |condPenalty τ (ξ.condFst u) - τ (ξ.condFst u).fst| := by
                refine Finset.sum_congr rfl (fun u _ => by rw [abs_mul, abs_of_nonneg (ξ.snd.nonneg u)])
            _ ≤ ∑ u : Fin n → G, (1 / 2) * (ξ.snd.p u * I_mut (ξ.condFst u)) := by
                refine Finset.sum_le_sum (fun u _ => ?_)
                have h := hτ.cond_bound (ξ.condFst u)
                nlinarith [ξ.snd.nonneg u]
        -- Combine first and second terms via triangle inequality
        have hcp_split : condPenalty (tauChain τ (n + 1)) μ - tauChain τ (n + 1) μ.fst =
            (∑ d : ι, μ.snd.p d * tauChain τ n ((μ.condFst d).map Fin.init) -
              tauChain τ n (μ.fst.map Fin.init)) +
            (∑ d : ι, μ.snd.p d *
                condPenalty τ ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))) -
              condPenalty τ (μ.fst.map (fun f => (f (Fin.last n), Fin.init f)))) := by
          change (∑ d : ι, μ.snd.p d * (tauChain τ n ((μ.condFst d).map Fin.init) +
              condPenalty τ ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))))) -
            (tauChain τ n (μ.fst.map Fin.init) +
              condPenalty τ (μ.fst.map (fun f => (f (Fin.last n), Fin.init f)))) = _
          simp_rw [mul_add, Finset.sum_add_distrib]
          ring
        rw [hcp_split, hI_split]
        linarith [abs_add_le
          (∑ d : ι, μ.snd.p d * tauChain τ n ((μ.condFst d).map Fin.init) -
            tauChain τ n (μ.fst.map Fin.init))
          (∑ d : ι, μ.snd.p d *
              condPenalty τ ((μ.condFst d).map (fun f => (f (Fin.last n), Fin.init f))) -
            condPenalty τ (μ.fst.map (fun f => (f (Fin.last n), Fin.init f))))] }

/-- Property (2) of Lemma 3.1: `2 * tauChain τ N (U_H) ≥ N * M` whenever `M ≤ 2 τ(U_V)` for all `V ≤ G`. -/
theorem tauChain_uniformSubgroup_ge {G : Type*} [AddCommGroup G] [Fintype G]
    {τ : Dist G → ℝ} (hτ : TwoSidedAdmissible τ) {M : ℝ}
    (hM : ∀ V : AddSubgroup G, M ≤ 2 * τ (Dist.uniformSubgroup V)) :
    ∀ (N : ℕ) (H : AddSubgroup (Fin N → G)),
      (N : ℝ) * M ≤ 2 * tauChain τ N (Dist.uniformSubgroup H)
  | 0, _ => by simp [tauChain]
  | n + 1, H => by
    classical
    dsimp only [tauChain]
    let initHom : (Fin (n + 1) → G) →+ (Fin n → G) :=
      { toFun := Fin.init
        map_zero' := by funext i; rfl
        map_add' := fun _ _ => by funext i; rfl }
    have hmap_init : (Dist.uniformSubgroup H).map Fin.init = Dist.uniformSubgroup (H.map initHom) :=
      Dist.uniformSubgroup_map_hom initHom H
    have hih := tauChain_uniformSubgroup_ge hτ hM n (H.map initHom)
    rw [← hmap_init] at hih
    -- Fibre subgroup V = { v : G | snocG 0 v ∈ H } ≤ G
    let V : AddSubgroup G :=
      { carrier := { v : G | snocG (0 : Fin n → G) v ∈ H }
        zero_mem' := by
          have h0 : snocG (0 : Fin n → G) (0 : G) = 0 := by
            funext i; refine Fin.lastCases ?_ ?_ i
            · exact snocG_last 0 0
            · intro j; exact snocG_castSucc 0 0 j
          change snocG (0 : Fin n → G) (0 : G) ∈ H
          rw [h0]; exact H.zero_mem
        add_mem' := fun {a b} ha hb => by
          have heq : snocG (0 : Fin n → G) (a + b) =
              snocG (0 : Fin n → G) a + snocG (0 : Fin n → G) b := by
            funext i; refine Fin.lastCases ?_ ?_ i
            · simp [snocG_last]
            · intro j; simp [snocG_castSucc]
          change snocG (0 : Fin n → G) (a + b) ∈ H
          rw [heq]; exact H.add_mem ha hb
        neg_mem' := fun {a} ha => by
          have heq : snocG (0 : Fin n → G) (-a) = - snocG (0 : Fin n → G) a := by
            funext i; refine Fin.lastCases ?_ ?_ i
            · simp [snocG_last]
            · intro j; simp [snocG_castSucc]
          change snocG (0 : Fin n → G) (-a) ∈ H
          rw [heq]; exact H.neg_mem ha }
    -- Show condPenalty τ ((U_H).map (last, init)) = τ (U_V)
    let μ : Dist (G × (Fin n → G)) :=
      (Dist.uniformSubgroup H).map (fun f => (f (Fin.last n), Fin.init f))
    have hμ_snd : μ.snd = Dist.uniformSubgroup (H.map initHom) := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]
      exact hmap_init
    have hμ_p : ∀ (v : G) (u : Fin n → G), μ.p (v, u) = (Dist.uniformSubgroup H).p (snocG u v) := by
      intro v u
      exact Dist.map_p_equiv (Dist.uniformSubgroup H) (finSuccSplitSwapEquiv n G) (v, u)
    have hfib_card : ∀ u ∈ H.map initHom,
        (Dist.subgroupFinset H).card =
          (Dist.subgroupFinset (H.map initHom)).card * (Dist.subgroupFinset V).card := by
      intro u _
      have htot := Finset.card_eq_sum_card_fiberwise
        (s := Dist.subgroupFinset H) (t := Dist.subgroupFinset (H.map initHom)) (f := initHom)
        (fun f hf => Dist.mem_subgroupFinset.mpr
          (AddSubgroup.mem_map.mpr ⟨f, Dist.mem_subgroupFinset.mp hf, rfl⟩))
      rw [htot]
      have hconst : ∀ u' ∈ Dist.subgroupFinset (H.map initHom),
          (Finset.filter (fun f => initHom f = u') (Dist.subgroupFinset H)).card =
            (Dist.subgroupFinset V).card := by
        intro u' hu'
        rcases AddSubgroup.mem_map.mp (Dist.mem_subgroupFinset.mp hu') with ⟨f₀, hf₀H, rfl⟩
        refine Finset.card_bij (fun f _ => f (Fin.last n) - f₀ (Fin.last n)) ?_ ?_ ?_
        · intro f hf
          rcases Finset.mem_filter.mp hf with ⟨hfH, hinit⟩
          rw [Dist.mem_subgroupFinset]
          have heq : snocG (0 : Fin n → G) (f (Fin.last n) - f₀ (Fin.last n)) = f - f₀ := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp [snocG_last]
            · intro j
              have hj := congrFun hinit j
              simp only [snocG_castSucc, Pi.zero_apply, Pi.sub_apply]
              simp only [initHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.init] at hj
              exact (sub_eq_zero.mpr hj).symm
          change snocG (0 : Fin n → G) (f (Fin.last n) - f₀ (Fin.last n)) ∈ H
          rw [heq]
          exact H.sub_mem (Dist.mem_subgroupFinset.mp hfH) hf₀H
        · intro f₁ hf₁ f₂ hf₂ heq
          have h1 := (Finset.mem_filter.mp hf₁).2
          have h2 := (Finset.mem_filter.mp hf₂).2
          funext i
          refine Fin.lastCases ?_ ?_ i
          · exact sub_left_injective heq
          · intro j
            exact (congrFun h1 j).trans (congrFun h2 j).symm
        · intro v hv
          rw [Dist.mem_subgroupFinset] at hv
          let f : Fin (n + 1) → G := snocG (0 : Fin n → G) v + f₀
          refine ⟨f, Finset.mem_filter.mpr ⟨Dist.mem_subgroupFinset.mpr (H.add_mem hv hf₀H), ?_⟩, ?_⟩
          · funext j; simp [f, initHom, Fin.init, snocG_castSucc]
          · simp [f, snocG_last]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    have hcp_eq : condPenalty τ μ = τ (Dist.uniformSubgroup V) := by
      unfold condPenalty
      have hterm : ∀ u : Fin n → G, μ.snd.p u * τ (μ.condFst u) = μ.snd.p u * τ (Dist.uniformSubgroup V) := by
        intro u
        by_cases hu : 0 < μ.snd.p u
        · have hu_mem : u ∈ H.map initHom := by
            rw [hμ_snd, Dist.uniformSubgroup_p] at hu
            by_contra hnot; simp [hnot] at hu
          rcases AddSubgroup.mem_map.mp hu_mem with ⟨f₀, hf₀H, rfl⟩
          have hlaw : μ.condFst (initHom f₀) = (Dist.uniformSubgroup V).translate (f₀ (Fin.last n)) := by
            have hHpos : (0 : ℝ) < ((Dist.subgroupFinset H).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty H))
            have hVpos : (0 : ℝ) < ((Dist.subgroupFinset V).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty V))
            have hIpos : (0 : ℝ) < ((Dist.subgroupFinset (H.map initHom)).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr (Dist.subgroupFinset_nonempty _))
            have hcardR : ((Dist.subgroupFinset H).card : ℝ) =
                ((Dist.subgroupFinset (H.map initHom)).card : ℝ) * ((Dist.subgroupFinset V).card : ℝ) := by
              exact_mod_cast hfib_card (initHom f₀) hu_mem
            ext v
            rw [Dist.condFst_p_of_pos hu, hμ_p, hμ_snd, Dist.uniformSubgroup_p,
              Dist.uniformSubgroup_p, if_pos hu_mem, Dist.translate_p, Dist.uniformSubgroup_p]
            have hmem_iff : snocG (initHom f₀) v ∈ H ↔ v - f₀ (Fin.last n) ∈ V := by
              have heq : snocG (0 : Fin n → G) (v - f₀ (Fin.last n)) = snocG (initHom f₀) v - f₀ := by
                funext i
                refine Fin.lastCases ?_ ?_ i
                · simp [snocG_last]
                · intro j; simp [initHom, Fin.init, snocG_castSucc]
              change snocG (initHom f₀) v ∈ H ↔ snocG (0 : Fin n → G) (v - f₀ (Fin.last n)) ∈ H
              rw [heq]
              exact ⟨fun h1 => H.sub_mem h1 hf₀H, fun h1 => by simpa using H.add_mem h1 hf₀H⟩
            by_cases hv : v - f₀ (Fin.last n) ∈ V
            · rw [if_pos (hmem_iff.mpr hv), if_pos hv, hcardR]
              field_simp [hVpos.ne', hIpos.ne']
            · rw [if_neg (fun h' => hv (hmem_iff.mp h')), if_neg hv, zero_div]
          rw [hlaw, hτ.trans_inv]
        · have hu0 : μ.snd.p u = 0 := le_antisymm (not_lt.mp hu) (μ.snd.nonneg u)
          simp [hu0]
      simp_rw [hterm, ← Finset.sum_mul, μ.snd.sum_eq_one, one_mul]
    rw [hcp_eq]
    have hV := hM V
    push_cast
    linarith

/-- Property (3a): On a product distribution `P^⊗N`, `tauChain τ N (P^⊗N) = N * τ P`. -/
theorem tauChain_pi_const {G : Type*} [AddCommGroup G] [Fintype G]
    (τ : Dist G → ℝ) (P : Dist G) :
    ∀ N : ℕ, tauChain τ N (Dist.pi (fun _ : Fin N => P)) = (N : ℝ) * τ P
  | 0 => by simp [tauChain]
  | n + 1 => by
    dsimp only [tauChain]
    have hsplit : (Dist.pi (fun _ : Fin (n + 1) => P)).map (fun f => (f (Fin.last n), Fin.init f)) =
        P.prod (Dist.pi (fun _ : Fin n => P)) := by
      ext ⟨v, u⟩
      change ((Dist.pi (fun _ : Fin (n + 1) => P)).map (finSuccSplitSwapEquiv n G)).p (v, u) = _
      rw [Dist.map_p_equiv (Dist.pi (fun _ : Fin (n + 1) => P)) (finSuccSplitSwapEquiv n G) (v, u)]
      rw [Dist.pi_p, Dist.prod_p, Dist.pi_p, Fin.prod_univ_castSucc]
      simp [finSuccSplitSwapEquiv, snocG_last, snocG_castSucc, mul_comm]
    have hinit : (Dist.pi (fun _ : Fin (n + 1) => P)).map Fin.init =
        Dist.pi (fun _ : Fin n => P) := by
      have : (Dist.pi (fun _ : Fin (n + 1) => P)).map Fin.init =
          ((Dist.pi (fun _ : Fin (n + 1) => P)).map (fun f => (f (Fin.last n), Fin.init f))).snd := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      rw [this, hsplit, Dist.prod_snd]
    have hcp : condPenalty τ (P.prod (Dist.pi (fun _ : Fin n => P))) = τ P := by
      unfold condPenalty
      simp_rw [Dist.condFst_prod, ← Finset.sum_mul, (P.prod _).snd.sum_eq_one, one_mul]
    rw [hinit, hsplit, hcp, tauChain_pi_const τ P n]
    push_cast
    ring

/-- Lemma 3.1: Chain-Power Ensemble Lemma on any finite abelian group of torsion `r`. -/
theorem chain_power_ensemble.{u} {G : Type u} [AddCommGroup G] [Fintype G]
    {r : ℕ} (htor : HasTorsion r G)
    {τ : Dist G → ℝ} (hτ : TwoSidedAdmissible τ)
    {B : ℝ} (hB : ValidDiagBound.{u} r B)
    {ι : Type*} [Fintype ι] (w : Dist ι) (P : ι → Dist G) :
    ∃ H : AddSubgroup G,
      2 * τ (Dist.uniformSubgroup H) ≤
        2 * (∑ i : ι, w.p i * τ (P i)) +
          B * (∑ i : ι, ∑ j : ι, w.p i * w.p j * ruzsaDist (P i) (P j)) := by
  classical
  -- Pick H_* minimizing 2 τ(U_H) over all finitely many subgroups of G
  have : Finite (AddSubgroup G) :=
    Finite.of_injective (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  let : Fintype (AddSubgroup G) := Fintype.ofFinite (AddSubgroup G)
  let allSub : Finset (AddSubgroup G) := Finset.univ
  obtain ⟨Hstar, _, hHstar_min⟩ :=
    Finset.exists_min_image allSub (fun H => 2 * τ (Dist.uniformSubgroup H)) ⟨⊥, Finset.mem_univ ⊥⟩
  let M : ℝ := 2 * τ (Dist.uniformSubgroup Hstar)
  have hM : ∀ V : AddSubgroup G, M ≤ 2 * τ (Dist.uniformSubgroup V) := fun V =>
    hHstar_min V (Finset.mem_univ V)
  refine ⟨Hstar, ?_⟩
  -- For every N ≥ 1, prove N * M ≤ N * (2 ∑ w_i τ(P_i) + B ∑ w_i w_j d[P_i; P_j]) + (1 + 2 B) H(w)
  have hN_bound : ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * M ≤
        (N : ℝ) * (2 * (∑ i : ι, w.p i * τ (P i)) +
          B * (∑ i : ι, ∑ j : ι, w.p i * w.p j * ruzsaDist (P i) (P j))) +
        (1 + 2 * B) * H w := by
    intro N _
    let PN : ι → Dist (Fin N → G) := fun i => Dist.pi (fun _ : Fin N => P i)
    let μI : Dist ((Fin N → G) × ι) := Dist.jointOfCond w PN
    let ZN : Dist (Fin N → G) := μI.fst
    -- (a) Penalty bound via two-sided admissibility of tauChain
    have hτ_ZN : 2 * tauChain τ N ZN ≤ 2 * (N : ℝ) * (∑ i : ι, w.p i * τ (P i)) + H w := by
      have hcb := (tauChain_twoSidedAdmissible hτ N).cond_bound_any μI
      have hlo := (abs_le.mp hcb).1
      have hI_le : I_mut μI ≤ H w := by
        have := I_mut_le_H_snd μI
        rwa [Dist.jointOfCond_snd] at this
      have hcp : condPenalty (tauChain τ N) μI = (N : ℝ) * ∑ i : ι, w.p i * τ (P i) := by
        unfold condPenalty
        rw [Dist.jointOfCond_snd, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hi : 0 < w.p i
        · rw [Dist.jointOfCond_condFst_of_pos w PN hi, tauChain_pi_const]; ring
        · have hi0 : w.p i = 0 := le_antisymm (not_lt.mp hi) (w.nonneg i)
          simp [hi0]
      linarith
    -- (b) Entropy lower bound: H(ZN) ≥ N * ∑ w_i H(P_i)
    have hH_ZN : (N : ℝ) * ∑ i : ι, w.p i * H (P i) ≤ H ZN := by
      have hmix := H_mix_ge w PN
      have hsum : ∑ i : ι, w.p i * H (PN i) = (N : ℝ) * ∑ i : ι, w.p i * H (P i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [H_pi]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      dsimp [ZN, μI]
      rwa [Dist.jointOfCond_fst, ← hsum]
    -- (c) Difference entropy upper bound: H(ZN - ZN') ≤ 2 H(w) + N ∑ w_i w_j H(P_i - P_j)
    have hH_diff : H (ZN.sub ZN) ≤
        2 * H w + (N : ℝ) * ∑ i : ι, ∑ j : ι, w.p i * w.p j * H ((P i).sub (P j)) := by
      let Ω : Dist ((Fin N → G) × (ι × ι)) :=
        (μI.prod μI).map (fun p => (p.1.1 - p.2.1, (p.1.2, p.2.2)))
      have hfst : Ω.fst = ZN.sub ZN := by
        rw [← Dist.map_fst_eq_fst, Dist.map_comp]
        calc (μI.prod μI).map (fun p => p.1.1 - p.2.1)
            = ((μI.prod μI).map (fun p => (Prod.fst p.1, Prod.fst p.2))).map (fun q => q.1 - q.2) := by
              rw [Dist.map_comp]; rfl
          _ = ((μI.map Prod.fst).prod (μI.map Prod.fst)).map (fun q => q.1 - q.2) := by
              rw [Dist.prod_map]
          _ = ZN.sub ZN := by rw [Dist.map_fst_eq_fst]; rfl
      have hsnd : Ω.snd = w.prod w := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]
        calc (μI.prod μI).map (fun p => (Prod.snd p.1, Prod.snd p.2))
            = (μI.map Prod.snd).prod (μI.map Prod.snd) := Dist.prod_map _ _ _ _
          _ = w.prod w := by rw [Dist.map_snd_eq_snd, Dist.jointOfCond_snd]
      have hle : H (ZN.sub ZN) ≤ H (w.prod w) + H_cond Ω := by
        have h1 := H_fst_le Ω
        rw [H_chain_rule Ω, hfst, hsnd] at h1
        exact h1
      have hcond : H_cond Ω =
          (N : ℝ) * ∑ i : ι, ∑ j : ι, w.p i * w.p j * H ((P i).sub (P j)) := by
        unfold H_cond
        rw [hsnd, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Dist.prod_p]
        by_cases hi : 0 < w.p i
        · by_cases hj : 0 < w.p j
          · have hij : 0 < Ω.snd.p (i, j) := by rw [hsnd, Dist.prod_p]; exact mul_pos hi hj
            have hcf : Ω.condFst (i, j) = Dist.pi (fun _ : Fin N => (P i).sub (P j)) := by
              have h1 : Ω.condFst (i, j) = (PN i).sub (PN j) := by
                ext z
                rw [Dist.condFst_p_of_pos hij, hsnd, Dist.prod_p]
                have hΩp : Ω.p (z, (i, j)) = w.p i * w.p j * ((PN i).sub (PN j)).p z := by
                  simp only [Ω, Dist.sub, Dist.map_p, Dist.prod_p, μI, Dist.jointOfCond,
                    Finset.sum_filter, Fintype.sum_prod_type]
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl (fun f₁ _ => ?_)
                  rw [Finset.sum_eq_single i]
                  · rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun f₂ _ => ?_)
                    rw [Finset.sum_eq_single j]
                    · by_cases hf : f₁ - f₂ = z
                      · simp [hf]; ring
                      · simp [hf]
                    · intro j' _ hj'
                      simp [hj']
                    · intro h; exact absurd (Finset.mem_univ j) h
                  · intro i' _ hi'
                    exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hi']))
                  · intro h; exact absurd (Finset.mem_univ i) h
                rw [hΩp]
                exact mul_div_cancel_left₀ _ (mul_pos hi hj).ne'
              rw [h1]
              ext z
              -- (PN i).sub (PN j) = Dist.pi (fun _ => (P i).sub (P j))
              rw [Dist.sub_eq_conv_neg, Dist.conv_p, Dist.pi_p]
              have hneg : (PN j).neg = Dist.pi (fun _ : Fin N => (P j).neg) := by
                ext f
                rw [Dist.neg_p, Dist.pi_p, Dist.pi_p]
                exact Finset.prod_congr rfl (fun k _ => (Dist.neg_p (P j) (f k)).symm)
              rw [hneg]
              have hprod_mul : ∀ f : Fin N → G,
                  (PN i).p f * (Dist.pi (fun _ : Fin N => (P j).neg)).p (z - f) =
                    ∏ k : Fin N, ((P i).p (f k) * (P j).neg.p (z k - f k)) := fun f => by
                rw [Dist.pi_p, Dist.pi_p, ← Finset.prod_mul_distrib]
                rfl
              simp_rw [hprod_mul]
              rw [← Fintype.prod_sum (fun k : Fin N => fun x : G => (P i).p x * (P j).neg.p (z k - x))]
              refine Finset.prod_congr rfl (fun k _ => ?_)
              rw [Dist.sub_eq_conv_neg, Dist.conv_p]
            rw [hcf, H_pi]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
          · have hj0 : w.p j = 0 := le_antisymm (not_lt.mp hj) (w.nonneg j)
            simp [hj0]
        · have hi0 : w.p i = 0 := le_antisymm (not_lt.mp hi) (w.nonneg i)
          simp [hi0]
      rw [H_prod, hcond] at hle
      linarith
    -- (d) Combine into d[ZN; ZN] ≤ N ∑ w_i w_j d[P_i; P_j] + 2 H(w)
    have hdist_ZN : ruzsaDist ZN ZN ≤
        (N : ℝ) * (∑ i : ι, ∑ j : ι, w.p i * w.p j * ruzsaDist (P i) (P j)) + 2 * H w := by
      have havg : ∑ i : ι, ∑ j : ι, w.p i * w.p j * ruzsaDist (P i) (P j) =
          (∑ i : ι, ∑ j : ι, w.p i * w.p j * H ((P i).sub (P j))) - ∑ i : ι, w.p i * H (P i) := by
        unfold ruzsaDist
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ i : ι, ∑ j : ι, w.p i * w.p j * ((1 / 2) * H (P i)) =
            (1 / 2) * ∑ i : ι, w.p i * H (P i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          have hrew : ∀ j : ι, w.p i * w.p j * ((1 / 2) * H (P i)) =
              w.p j * ((1 / 2) * (w.p i * H (P i))) := fun j => by ring
          simp_rw [hrew, ← Finset.sum_mul, w.sum_eq_one, one_mul]
        have h2 : ∑ i : ι, ∑ j : ι, w.p i * w.p j * ((1 / 2) * H (P j)) =
            (1 / 2) * ∑ j : ι, w.p j * H (P j) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          have hrew : ∀ i : ι, w.p i * w.p j * ((1 / 2) * H (P j)) =
              w.p i * ((1 / 2) * (w.p j * H (P j))) := fun i => by ring
          simp_rw [hrew, ← Finset.sum_mul, w.sum_eq_one, one_mul]
        rw [h1, h2]
        ring
      rw [ruzsaDist_self_eq, havg]
      nlinarith
    -- (e) Apply ValidDiagBound r B to (Fin N → G, tauChain τ N, ZN)
    obtain ⟨HN, hHN⟩ := hB.2 (Fin N → G) (hasTorsion_pi htor)
      (tauChain τ N) (tauChain_twoSidedAdmissible hτ N) ZN
    have hHN_lo := tauChain_uniformSubgroup_ge hτ hM N HN
    nlinarith [hB.1]
  -- Pass to N → ∞ by the Archimedean property!
  set C : ℝ := 2 * (∑ i : ι, w.p i * τ (P i)) +
    B * (∑ i : ι, ∑ j : ι, w.p i * w.p j * ruzsaDist (P i) (P j))
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < M - C := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (((1 + 2 * B) * H w) / (M - C))
  have hN1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have hbd := hN_bound (N + 1) hN1
  have hgt : ((1 + 2 * B) * H w) / (M - C) < ((N + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hmul : (1 + 2 * B) * H w < ((N + 1 : ℕ) : ℝ) * (M - C) :=
    (div_lt_iff₀ hdiff).mp hgt
  linarith

end PFRTorsion
