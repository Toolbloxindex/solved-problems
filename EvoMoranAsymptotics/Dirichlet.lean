module

public import EvoMoranAsymptotics.Kernel

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

lemma extremum {α : Type} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) (k : α → ℕ) :
    ∃ a ∈ s, (∀ b ∈ s, f b ≤ f a) ∧ (∀ b ∈ s, k b < k a → f b < f a) := by
  obtain ⟨x,hx,h⟩ := s.exists_max_image f hs
  obtain ⟨a,ha,hm⟩ := (s.filter fun y => f y = f x).exists_min_image k
    ⟨x, mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  refine ⟨a,h₁,?_,?_⟩ <;> rw [h₂]
  · exact h
  · intro b hb hba
    exact (h b hb).lt_of_ne fun e => hba.not_ge (hm b (mem_filter.mpr ⟨hb,e⟩))

lemma gen_sub (G : Graph n) (r : ℝ) (S : State n) (f g : State n → ℝ) :
    gen G r S (f - g) = gen G r S f - gen G r S g := by
  unfold gen
  simp only [← sum_sub_distrib, Pi.sub_apply]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  ring

lemma maximum (h : Valid G) (hr : 0 < r) {f : State n → ℝ}
    (h₀ : f ∅ ≤ 0) (h₁ : f univ ≤ 0)
    (hi : ∀ S, Interior S → 0 < f S → 0 ≤ gen G r S f) (T : State n) : f T ≤ 0 := by
  obtain ⟨S,_,hm,hk⟩ := extremum univ univ_nonempty f card
  by_contra! hT
  have hp := hT.trans_le (hm T (mem_univ _))
  have hs : Interior S :=
    ⟨fun e => hp.not_ge (e.symm ▸ h₀), fun e => hp.not_ge (e.symm ▸ h₁)⟩
  obtain ⟨v,hv,u,hu,e⟩ := h.cross hs
  have hn (a b : Fin n) : arrow G a b * (fit r S a * (f (copySite S a b) - f S)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (arrow_nonneg _ _ _)
      (mul_nonpos_of_nonneg_of_nonpos (fit_pos hr _ _).le (sub_nonpos.mpr (hm _ (mem_univ _))))
  apply (hi S hs hp).not_gt
  refine sum_neg' (fun a _ => sum_nonpos fun b _ => hn a b) ⟨u,mem_univ _,?_⟩
  refine sum_neg' (fun b _ => hn u b) ⟨v,mem_univ _,?_⟩
  apply mul_neg_of_pos_of_neg (h.arrow_pos e.symm)
  apply mul_neg_of_pos_of_neg (fit_pos hr _ _)
  rw [copySite, ite_eq_right hu]
  exact sub_neg.mpr (hk _ (mem_univ _) (card_erase_lt_of_mem hv))

lemma compare (h : Valid G) (hr : 0 < r) {f g : State n → ℝ}
    (h₀ : f ∅ ≤ g ∅) (h₁ : f univ ≤ g univ)
    (hi : ∀ S, Interior S → g S < f S → gen G r S g ≤ gen G r S f) : f ≤ g := by
  intro T
  apply sub_nonpos.mp
  apply maximum h hr (f := f - g) (sub_nonpos.mpr h₀) (sub_nonpos.mpr h₁) _ T
  intro S hs hp
  rw [gen_sub]
  exact sub_nonneg.mpr (hi S hs (sub_pos.mp hp))

/-- The boundary rows are the identity. Interior rows represent minus the generator. -/
def boundaryOp (G : Graph n) (r : ℝ) (f : State n → ℝ) (S : State n) : ℝ :=
  if Interior S then -gen G r S f else f S

/-- Linearity of the boundary operator lets us deduce existence from uniqueness. -/
def system (G : Graph n) (r : ℝ) : (State n → ℝ) →ₗ[ℝ] (State n → ℝ) where
  toFun := boundaryOp G r
  map_add' f g := by
    funext S
    simp only [boundaryOp, Pi.add_apply]
    split
    · simp [gen, add_sub_add_comm, mul_add, sum_add_distrib]
      exact add_comm _ _
    · rfl
  map_smul' c f := by
    funext S
    simp only [boundaryOp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split
    · simp only [gen, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_sum, mul_neg]
      congr 1
      refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
      ring
    · rfl

lemma system_inj (h : Valid G) (hr : 0 < r) : Function.Injective (system G r) := by
  suffices ant : ∀ f g, system G r f = system G r g → f ≤ g from
    fun f g e => le_antisymm (ant f g e) (ant g f e.symm)
  intro f g e
  apply compare h hr
  · exact le_of_eq (by simpa [system, boundaryOp, Interior] using congrFun e ∅)
  · exact le_of_eq (by simpa [system, boundaryOp, Interior] using congrFun e univ)
  · intro S hs _
    exact le_of_eq (by simpa [system, boundaryOp, hs] using congrFun e.symm S)

def solve (G : Graph n) (r : ℝ) (b : State n → ℝ) : State n → ℝ :=
  if e : ∃ f, boundaryOp G r f = b then e.choose else 0

lemma solve_spec (h : Valid G) (hr : 0 < r) (b : State n → ℝ) :
    system G r (solve G r b) = b := by
  have e : ∃ f, boundaryOp G r f = b := (LinearMap.injective_iff_surjective.mp (system_inj h hr)) b
  rw [solve, dite_eq_left e]
  exact e.choose_spec

end EvoMoranAsymptotics
