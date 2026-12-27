module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Discrete Probability Laws and Base-2 Shannon Information Theory

This module builds finite discrete probability laws (`FinLaw`), positive-mass
subprobabilities (`SubLaw`), base-2 Shannon entropy, conditional entropy,
mutual information, conditional mutual information, KL divergence, and all
fundamental Shannon inequalities from first principles:

- Nonnegativity and cardinality upper bound for Shannon entropy.
- Gibbs inequality (`klDiv >= 0`) and equality characterization.
- Log-sum inequality (convexity of KL divergence).
- Chain rule, nonnegativity of mutual and conditional mutual information.
- Data processing inequalities (deterministic maps and group homomorphisms).
- Common-function submodularity.
- Submodularity of convolution for independent variables in abelian groups.
- Ruzsa triangle inequality for `(A, B)` independent of `E`.
- Exact characterization of zero entropic Ruzsa sum distance (uniform on
  cosets of a common subgroup).
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators

section LogHelpers

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma logb_two_eq (x : ℝ) : Real.logb 2 x = Real.log x / Real.log 2 := rfl

lemma logb_two_zero : Real.logb 2 0 = 0 := by
  simp [Real.logb]

lemma logb_two_one : Real.logb 2 1 = 0 := by
  simp [Real.logb]

lemma logb_two_two : Real.logb 2 2 = 1 :=
  Real.logb_self_eq_one (by norm_num)

lemma logb_two_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y :=
  Real.logb_mul hx hy

lemma logb_two_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x / y) = Real.logb 2 x - Real.logb 2 y :=
  Real.logb_div hx hy

lemma logb_two_inv (x : ℝ) : Real.logb 2 x⁻¹ = -Real.logb 2 x :=
  Real.logb_inv 2 x

lemma logb_two_pow (x : ℝ) (n : ℕ) : Real.logb 2 (x ^ n) = (n : ℝ) * Real.logb 2 x := by
  rw [logb_two_eq, logb_two_eq, Real.log_pow, mul_div_assoc]

lemma logb_two_le_logb_two {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  Real.logb_le_logb_of_le (by norm_num) hx hxy

lemma logb_two_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ Real.logb 2 x :=
  Real.logb_nonneg (by norm_num) hx

lemma logb_two_nonpos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Real.logb 2 x ≤ 0 := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · simp [Real.logb]
  · exact Real.logb_nonpos (by norm_num) (le_of_lt hpos) hx1

/-- The base-2 Shannon entropy atom `eta x = - x * log_2 x`. -/
noncomputable def eta (x : ℝ) : ℝ := -x * Real.logb 2 x

lemma eta_zero : eta 0 = 0 := by simp [eta]

lemma eta_one : eta 1 = 0 := by simp [eta]

lemma eta_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ eta x := by
  unfold eta
  have hlog : Real.logb 2 x ≤ 0 := logb_two_nonpos hx0 hx1
  nlinarith

/-- Binary entropy function `h_2(q) = - q log_2 q - (1 - q) log_2 (1 - q)`. -/
noncomputable def binEntropy (q : ℝ) : ℝ := eta q + eta (1 - q)

lemma binEntropy_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ binEntropy q := by
  unfold binEntropy
  exact add_nonneg (eta_nonneg h0 h1) (eta_nonneg (by linarith) (by linarith))

lemma binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy, eta_zero, eta_one]

lemma binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy, eta_zero, eta_one]

lemma binEntropy_symm (q : ℝ) : binEntropy (1 - q) = binEntropy q := by
  unfold binEntropy
  ring_nf

end LogHelpers

/-! ## Finite Probability Laws and Subprobabilities -/

/-- A discrete probability distribution on a finite type `α`. -/
@[ext]
structure FinLaw (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  sum_eq_one : ∑ a, p a = 1

/-- A positive-mass subprobability distribution on a finite type `α`. -/
@[ext]
structure SubLaw (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  mass_pos : 0 < ∑ a, p a
  mass_le_one : ∑ a, p a ≤ 1

/-- Canonical finite set of elements of an additive subgroup of a finite group. -/
noncomputable def subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : Finset G :=
  @Finset.filter G (fun g => g ∈ H) (Classical.decPred _) Finset.univ

lemma mem_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) (g : G) : g ∈ subgroupFinset H ↔ g ∈ H := by
  unfold subgroupFinset
  simp

lemma subgroupFinset_nonempty {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : (subgroupFinset H).Nonempty :=
  ⟨0, (mem_subgroupFinset H 0).mpr H.zero_mem⟩

lemma card_subgroupFinset {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : (subgroupFinset H).card = Nat.card H := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold subgroupFinset
  congr 1

namespace FinLaw

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma le_one (X : FinLaw α) (a : α) : X.p a ≤ 1 := by
  have h1 : X.p a ≤ ∑ x, X.p x :=
    Finset.single_le_sum (fun x _ => X.nonneg x) (Finset.mem_univ a)
  linarith [X.sum_eq_one]

lemma exists_pos (X : FinLaw α) : ∃ a : α, 0 < X.p a := by
  by_contra h
  push Not at h
  have hzero : ∀ a, X.p a = 0 := fun a => le_antisymm (h a) (X.nonneg a)
  have hsum : ∑ a, X.p a = 0 := Finset.sum_eq_zero (fun a _ => hzero a)
  linarith [X.sum_eq_one]

lemma nonempty (X : FinLaw α) : Nonempty α :=
  let ⟨a, _⟩ := X.exists_pos
  ⟨a⟩

lemma card_pos (X : FinLaw α) : 0 < Fintype.card α :=
  @Fintype.card_pos α _ X.nonempty

/-- Convert a probability law to a subprobability law of mass `1`. -/
def toSubLaw (X : FinLaw α) : SubLaw α where
  p := X.p
  nonneg := X.nonneg
  mass_pos := by rw [X.sum_eq_one]; norm_num
  mass_le_one := by rw [X.sum_eq_one]

/-- Pushforward of a probability law along any map `f : α → β`. -/
noncomputable def map (X : FinLaw α) (f : α → β) : FinLaw β := by
  classical
  refine
    { p := fun b => ∑ a ∈ Finset.univ.filter (fun a => f a = b), X.p a
      nonneg := fun b => Finset.sum_nonneg (fun a _ => X.nonneg a)
      sum_eq_one := ?_ }
  rw [Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
    (fun _ _ => Finset.mem_univ _)]
  exact X.sum_eq_one

lemma map_p (X : FinLaw α) (f : α → β) [DecidableEq β] (b : β) :
    (X.map f).p b = ∑ a ∈ Finset.univ.filter (fun a => f a = b), X.p a := by
  unfold map
  simp only
  congr 1
  ext a
  simp

lemma map_id (X : FinLaw α) : X.map id = X := by
  classical
  ext a
  rw [map_p]
  have hf : Finset.univ.filter (fun x : α => id x = a) = {a} := by ext x; simp
  rw [hf, Finset.sum_singleton]

lemma map_comp (X : FinLaw α) (f : α → β) (g : β → γ) :
    (X.map f).map g = X.map (g ∘ f) := by
  classical
  ext c
  rw [map_p, map_p]
  simp_rw [map_p]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext a
    simp
  · intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    exact hne (ha₁.symm.trans ha₂)

lemma map_p_of_equiv (X : FinLaw α) (e : α ≃ β) (b : β) :
    (X.map e).p b = X.p (e.symm b) := by
  classical
  rw [map_p]
  have hfilt : Finset.univ.filter (fun a => e a = b) = {e.symm b} := by
    ext a
    simp [Equiv.eq_symm_apply]
  rw [hfilt, Finset.sum_singleton]

lemma sum_map_mul (X : FinLaw α) (f : α → β) (g : β → ℝ) :
    ∑ b, (X.map f).p b * g b = ∑ a, X.p a * g (f a) := by
  classical
  simp_rw [map_p, Finset.sum_mul]
  calc
    ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), X.p a * g b
        = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), X.p a * g (f a) := by
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun a ha => ?_))
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          rw [ha]
    _ = ∑ a, X.p a * g (f a) :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
            (f := fun a => X.p a * g (f a)) (fun _ _ => Finset.mem_univ _)

/-- Independent product of two probability laws. -/
def prod (X : FinLaw α) (Y : FinLaw β) : FinLaw (α × β) where
  p := fun ab => X.p ab.1 * Y.p ab.2
  nonneg := fun ab => mul_nonneg (X.nonneg ab.1) (Y.nonneg ab.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Y.sum_eq_one, mul_one, X.sum_eq_one]

lemma map_prod_map (X : FinLaw α) (Y : FinLaw β) (f : α → γ) (g : β → δ) :
    (X.prod Y).map (Prod.map f g) = (X.map f).prod (Y.map g) := by
  classical
  ext ⟨c, d⟩
  rw [map_p]
  simp only [prod, map_p, Finset.sum_mul_sum]
  have hfilt : Finset.univ.filter (fun p : α × β => Prod.map f g p = (c, d)) =
      (Finset.univ.filter (fun a : α => f a = c)) ×ˢ
        (Finset.univ.filter (fun b : β => g b = d)) := by
    ext ⟨a, b⟩
    simp [Prod.map]
  rw [hfilt, Finset.sum_product]

/-- Independent product of a finite family of probability laws. -/
def pi {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]
    (X : ∀ i, FinLaw (τ i)) : FinLaw (∀ i, τ i) where
  p := fun x => ∏ i, (X i).p (x i)
  nonneg := fun x => Finset.prod_nonneg (fun i _ => (X i).nonneg (x i))
  sum_eq_one := by
    rw [← Fintype.prod_sum]
    simp [fun i => (X i).sum_eq_one]

/-- Independent `n`-fold power of a probability law. -/
def pow (X : FinLaw α) (n : ℕ) : FinLaw (Fin n → α) :=
  FinLaw.pi (fun _ : Fin n => X)

/-- Point mass at `a`. -/
noncomputable def dirac (a : α) : FinLaw α := by
  classical
  exact
    { p := fun x => if x = a then 1 else 0
      nonneg := fun x => by split_ifs <;> norm_num
      sum_eq_one := by simp }

/-- Uniform distribution on a nonempty `Finset`. -/
noncomputable def uniform (S : Finset α) (hS : S.Nonempty) : FinLaw α := by
  classical
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  exact
    { p := fun x => if x ∈ S then (S.card : ℝ)⁻¹ else 0
      nonneg := fun x => by split_ifs <;> positivity
      sum_eq_one := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact mul_inv_cancel₀ (ne_of_gt hcard) }

lemma uniform_p (S : Finset α) (hS : S.Nonempty) [DecidablePred (· ∈ S)] (x : α) :
    (uniform S hS).p x = if x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  unfold uniform
  simp only
  split_ifs <;> rfl

/-- Uniform distribution on a subgroup `H ≤ G`. -/
noncomputable def uniformSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) : FinLaw G :=
  uniform (subgroupFinset H) (subgroupFinset_nonempty H)

/-- Dependent joint law from a marginal `X` and Markov kernel `K`. -/
def bind (X : FinLaw α) (K : α → FinLaw β) : FinLaw (α × β) where
  p := fun ab => X.p ab.1 * (K ab.1).p ab.2
  nonneg := fun ab => mul_nonneg (X.nonneg ab.1) ((K ab.1).nonneg ab.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, fun a => (K a).sum_eq_one, mul_one, X.sum_eq_one]

/-- Marginal mixture of a kernel `K` under weights `X`. -/
noncomputable def mix (X : FinLaw α) (K : α → FinLaw β) : FinLaw β :=
  (X.bind K).map Prod.snd

lemma mix_p (X : FinLaw α) (K : α → FinLaw β) (b : β) :
    (X.mix K).p b = ∑ a, X.p a * (K a).p b := by
  classical
  unfold mix
  rw [map_p]
  have h : Finset.univ.filter (fun p : α × β => p.2 = b) =
      Finset.univ.image (fun a : α => (a, b)) := by
    ext ⟨a, b'⟩
    simp [eq_comm]
  rw [h, Finset.sum_image]
  · rfl
  · intro a₁ _ a₂ _ h'
    exact (Prod.mk.inj h').1

/-- First marginal of a joint law. -/
noncomputable def fst (J : FinLaw (α × β)) : FinLaw α := J.map Prod.fst

/-- Second marginal of a joint law. -/
noncomputable def snd (J : FinLaw (α × β)) : FinLaw β := J.map Prod.snd

/-- Swap coordinates of a joint law. -/
noncomputable def swap (J : FinLaw (α × β)) : FinLaw (β × α) := J.map Prod.swap

lemma fst_p (J : FinLaw (α × β)) (a : α) : J.fst.p a = ∑ b, J.p (a, b) := by
  classical
  unfold fst
  rw [map_p]
  have h : Finset.univ.filter (fun p : α × β => p.1 = a) =
      Finset.univ.image (fun b : β => (a, b)) := by
    ext ⟨a', b⟩
    simp [eq_comm]
  rw [h, Finset.sum_image (fun b₁ _ b₂ _ h' => (Prod.mk.inj h').2)]

lemma snd_p (J : FinLaw (α × β)) (b : β) : J.snd.p b = ∑ a, J.p (a, b) := by
  classical
  unfold snd
  rw [map_p]
  have h : Finset.univ.filter (fun p : α × β => p.2 = b) =
      Finset.univ.image (fun a : α => (a, b)) := by
    ext ⟨a, b'⟩
    simp [eq_comm]
  rw [h, Finset.sum_image (fun a₁ _ a₂ _ h' => (Prod.mk.inj h').1)]

lemma prod_fst (X : FinLaw α) (Y : FinLaw β) : (X.prod Y).fst = X := by
  ext a
  rw [fst_p]
  simp [prod, ← Finset.mul_sum, Y.sum_eq_one]

lemma prod_snd (X : FinLaw α) (Y : FinLaw β) : (X.prod Y).snd = Y := by
  ext b
  rw [snd_p]
  simp [prod, ← Finset.sum_mul, X.sum_eq_one]

lemma bind_fst (X : FinLaw α) (K : α → FinLaw β) : (X.bind K).fst = X := by
  ext a
  rw [fst_p]
  simp [bind, ← Finset.mul_sum, (K a).sum_eq_one]

lemma swap_p (J : FinLaw (α × β)) (ba : β × α) : J.swap.p ba = J.p (ba.2, ba.1) := by
  unfold swap
  exact map_p_of_equiv J (Equiv.prodComm α β) ba

lemma swap_fst (J : FinLaw (α × β)) : J.swap.fst = J.snd := by
  ext b
  rw [fst_p, snd_p]
  simp [swap_p]

lemma swap_snd (J : FinLaw (α × β)) : J.swap.snd = J.fst := by
  ext a
  rw [snd_p, fst_p]
  simp [swap_p]

lemma p_le_fst (J : FinLaw (α × β)) (a : α) (b : β) : J.p (a, b) ≤ J.fst.p a := by
  rw [fst_p]
  exact Finset.single_le_sum (fun b' _ => J.nonneg (a, b')) (Finset.mem_univ b)

lemma p_le_snd (J : FinLaw (α × β)) (a : α) (b : β) : J.p (a, b) ≤ J.snd.p b := by
  rw [snd_p]
  exact Finset.single_le_sum (fun a' _ => J.nonneg (a', b)) (Finset.mem_univ a)

lemma eq_zero_of_fst_eq_zero (J : FinLaw (α × β)) {a : α} (ha : J.fst.p a = 0) (b : β) :
    J.p (a, b) = 0 :=
  le_antisymm (ha ▸ J.p_le_fst a b) (J.nonneg (a, b))

lemma eq_zero_of_snd_eq_zero (J : FinLaw (α × β)) {b : β} (hb : J.snd.p b = 0) (a : α) :
    J.p (a, b) = 0 :=
  le_antisymm (hb ▸ J.p_le_snd a b) (J.nonneg (a, b))

/-- Conditional distribution of the first coordinate given the second equals `b`. -/
noncomputable def condSnd (J : FinLaw (α × β)) (b : β) : FinLaw α := by
  classical
  by_cases hb : 0 < J.snd.p b
  · exact
      { p := fun a => J.p (a, b) / J.snd.p b
        nonneg := fun a => div_nonneg (J.nonneg (a, b)) (le_of_lt hb)
        sum_eq_one := by
          rw [← Finset.sum_div, ← snd_p]
          exact div_self (ne_of_gt hb) }
  · exact J.fst

/-- Conditional distribution of the second coordinate given the first equals `a`. -/
noncomputable def condFst (J : FinLaw (α × β)) (a : α) : FinLaw β :=
  J.swap.condSnd a

lemma condSnd_p_of_pos (J : FinLaw (α × β)) {b : β} (hb : 0 < J.snd.p b) (a : α) :
    (J.condSnd b).p a = J.p (a, b) / J.snd.p b := by
  unfold condSnd
  simp [hb]

lemma snd_mul_condSnd_p (J : FinLaw (α × β)) (a : α) (b : β) :
    J.snd.p b * (J.condSnd b).p a = J.p (a, b) := by
  rcases eq_or_lt_of_le (J.snd.nonneg b) with hb | hb
  · rw [← hb, zero_mul]
    exact (J.eq_zero_of_snd_eq_zero hb.symm a).symm
  · rw [condSnd_p_of_pos J hb, mul_div_cancel₀ _ (ne_of_gt hb)]

lemma condFst_p_of_pos (J : FinLaw (α × β)) {a : α} (ha : 0 < J.fst.p a) (b : β) :
    (J.condFst a).p b = J.p (a, b) / J.fst.p a := by
  unfold condFst
  have ha' : 0 < J.swap.snd.p a := by rwa [swap_snd]
  rw [condSnd_p_of_pos J.swap ha', swap_p, swap_snd]

lemma fst_mul_condFst_p (J : FinLaw (α × β)) (a : α) (b : β) :
    J.fst.p a * (J.condFst a).p b = J.p (a, b) := by
  have := J.swap.snd_mul_condSnd_p b a
  rwa [swap_snd, swap_p] at this

/-- Conditional coupling: given a joint law `J` of `(U, V)`, draw `(U, V₁, V₂)` with
    `V₁, V₂` conditionally i.i.d. given `U`. -/
noncomputable def condCouple (J : FinLaw (α × β)) : FinLaw (α × β × β) :=
  J.fst.bind (fun a => (J.condFst a).prod (J.condFst a))

lemma condCouple_p (J : FinLaw (α × β)) (a : α) (b₁ b₂ : β) :
    J.condCouple.p (a, b₁, b₂) = J.fst.p a * (J.condFst a).p b₁ * (J.condFst a).p b₂ := by
  simp [condCouple, bind, prod, mul_assoc]

lemma condCouple_map_12 (J : FinLaw (α × β)) :
    J.condCouple.map (fun t => (t.1, t.2.1)) = J := by
  classical
  ext ⟨a, b₁⟩
  rw [map_p]
  have h : Finset.univ.filter (fun t : α × β × β => (t.1, t.2.1) = (a, b₁)) =
      Finset.univ.image (fun b₂ : β => (a, b₁, b₂)) := by
    ext ⟨a', b₁', b₂'⟩
    simp [and_comm, eq_comm]
  rw [h, Finset.sum_image (fun _ _ _ _ h' => (Prod.mk.inj (Prod.mk.inj h').2).2)]
  simp_rw [condCouple_p, ← Finset.mul_sum, (J.condFst a).sum_eq_one, mul_one,
    fst_mul_condFst_p]

lemma condCouple_map_13 (J : FinLaw (α × β)) :
    J.condCouple.map (fun t => (t.1, t.2.2)) = J := by
  classical
  ext ⟨a, b₂⟩
  rw [map_p]
  have h : Finset.univ.filter (fun t : α × β × β => (t.1, t.2.2) = (a, b₂)) =
      Finset.univ.image (fun b₁ : β => (a, b₁, b₂)) := by
    ext ⟨a', b₁', b₂'⟩
    simp [and_comm, eq_comm]
  rw [h, Finset.sum_image (fun _ _ _ _ h' => (Prod.mk.inj (Prod.mk.inj h').2).1)]
  simp_rw [condCouple_p]
  have hcomm : ∀ b₁ : β, J.fst.p a * (J.condFst a).p b₁ * (J.condFst a).p b₂ =
      (J.fst.p a * (J.condFst a).p b₂) * (J.condFst a).p b₁ := fun _ => by ring
  simp_rw [hcomm, ← Finset.mul_sum, (J.condFst a).sum_eq_one, mul_one, fst_mul_condFst_p]

section GroupOps

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Translation of a law on `G` by `a : G`. -/
noncomputable def translate (X : FinLaw G) (a : G) : FinLaw G :=
  X.map (fun x => x + a)

/-- Negation of a law on `G`. -/
noncomputable def neg (X : FinLaw G) : FinLaw G :=
  X.map (fun x => -x)

/-- Independent sum convolution `X + Y`. -/
noncomputable def convAdd (X Y : FinLaw G) : FinLaw G :=
  (X.prod Y).map (fun p => p.1 + p.2)

/-- Independent difference convolution `X - Y`. -/
noncomputable def convSub (X Y : FinLaw G) : FinLaw G :=
  (X.prod Y).map (fun p => p.1 - p.2)

lemma translate_p (X : FinLaw G) (a x : G) :
    (X.translate a).p x = X.p (x - a) := by
  unfold translate
  have h := map_p_of_equiv X (Equiv.addRight a) x
  simpa [sub_eq_add_neg] using h

lemma neg_p (X : FinLaw G) (x : G) : X.neg.p x = X.p (-x) := by
  unfold neg
  exact map_p_of_equiv X (Equiv.neg G) x

lemma neg_neg (X : FinLaw G) : X.neg.neg = X := by
  ext x
  simp [neg_p]

lemma convAdd_comm (X Y : FinLaw G) : X.convAdd Y = Y.convAdd X := by
  classical
  ext z
  unfold convAdd
  rw [map_p, map_p]
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [add_comm, hp]
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
  · intro p hp
    refine ⟨(p.2, p.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [add_comm, hp]
  · intro p _
    simp [prod, mul_comm]

lemma convAdd_p (X Y : FinLaw G) (z : G) :
    (X.convAdd Y).p z = ∑ y, X.p (z - y) * Y.p y := by
  classical
  unfold convAdd
  rw [map_p]
  refine Finset.sum_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Prod.ext (by rw [← add_sub_cancel_right p₁.1 p₁.2, hp₁, h, ← hp₂, add_sub_cancel_right]) h
  · intro y _
    exact ⟨(z - y, y), by simp, rfl⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [prod, ← hp]

lemma convSub_eq_convAdd_neg (X Y : FinLaw G) :
    X.convSub Y = X.convAdd Y.neg := by
  ext z
  classical
  unfold convSub
  rw [map_p, convAdd_p]
  refine Finset.sum_bij (fun p _ => -p.2) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ h
    have h2 : p₁.2 = p₂.2 := neg_inj.mp h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact Prod.ext (by rw [← sub_add_cancel p₁.1 p₁.2, hp₁, h2, ← hp₂, sub_add_cancel]) h2
  · intro y _
    exact ⟨(z - y, -y), by simp [sub_eq_add_neg], by simp⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [prod, neg_p, ← hp, sub_eq_add_neg]

end GroupOps

end FinLaw

namespace SubLaw

variable {α : Type*} [Fintype α]

/-- Total mass of a subprobability law. -/
def mass (P : SubLaw α) : ℝ := ∑ a, P.p a

lemma mass_pos' (P : SubLaw α) : 0 < P.mass := P.mass_pos

lemma mass_le_one' (P : SubLaw α) : P.mass ≤ 1 := P.mass_le_one

/-- Normalize a positive-mass subprobability law to a probability law. -/
noncomputable def normalize (P : SubLaw α) : FinLaw α where
  p := fun a => P.p a / P.mass
  nonneg := fun a => div_nonneg (P.nonneg a) (le_of_lt P.mass_pos)
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt P.mass_pos)

/-- Convolution of a subprobability law with a probability law on an abelian group. -/
def conv {G : Type*} [AddCommGroup G] [Fintype G] (P : SubLaw G) (T : FinLaw G) : SubLaw G where
  p := fun x => ∑ y, P.p (x - y) * T.p y
  nonneg := fun x => Finset.sum_nonneg (fun y _ => mul_nonneg (P.nonneg _) (T.nonneg _))
  mass_pos := by
    have hsum : ∑ x, ∑ y, P.p (x - y) * T.p y = P.mass := by
      rw [Finset.sum_comm]
      trans ∑ y : G, (∑ x : G, P.p (x - y)) * T.p y
      · refine Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
      · have hshift : ∀ y : G, ∑ x : G, P.p (x - y) = P.mass := fun y =>
          Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
        simp_rw [hshift, ← Finset.mul_sum, T.sum_eq_one, mul_one]
    rw [hsum]
    exact P.mass_pos
  mass_le_one := by
    have hsum : ∑ x, ∑ y, P.p (x - y) * T.p y = P.mass := by
      rw [Finset.sum_comm]
      trans ∑ y : G, (∑ x : G, P.p (x - y)) * T.p y
      · refine Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
      · have hshift : ∀ y : G, ∑ x : G, P.p (x - y) = P.mass := fun y =>
          Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
        simp_rw [hshift, ← Finset.mul_sum, T.sum_eq_one, mul_one]
    rw [hsum]
    exact P.mass_le_one

lemma conv_mass {G : Type*} [AddCommGroup G] [Fintype G] (P : SubLaw G) (T : FinLaw G) :
    (P.conv T).mass = P.mass := by
  change ∑ x, ∑ y, P.p (x - y) * T.p y = P.mass
  rw [Finset.sum_comm]
  trans ∑ y : G, (∑ x : G, P.p (x - y)) * T.p y
  · refine Finset.sum_congr rfl (fun y _ => (Finset.sum_mul _ _ _).symm)
  · have hshift : ∀ y : G, ∑ x : G, P.p (x - y) = P.mass := fun y =>
      Fintype.sum_equiv (Equiv.subRight y) _ _ (fun _ => rfl)
    simp_rw [hshift, ← Finset.mul_sum, T.sum_eq_one, mul_one]

end SubLaw

/-! ## Shannon Entropy, KL Divergence, Conditional Entropy, and Mutual Information -/

section InfoTheory

variable {α β γ δ ω : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ω]

/-- Base-2 Shannon entropy `H(X) = - ∑_a p(a) log_2 p(a)`. -/
noncomputable def shannonH (X : FinLaw α) : ℝ :=
  ∑ a, eta (X.p a)

/-- Base-2 KL divergence `D_KL(P || Q) = ∑_a P(a) log_2 (P(a) / Q(a))`. -/
noncomputable def klDiv (P Q : α → ℝ) : ℝ :=
  ∑ a, P a * Real.logb 2 (P a / Q a)

/-- Conditional entropy `H(X | Y)` of a joint law `J` on `α × β`. -/
noncomputable def condH (J : FinLaw (α × β)) : ℝ :=
  ∑ b, J.snd.p b * shannonH (J.condSnd b)

/-- Mutual information `I(X : Y)` of a joint law `J` on `α × β`. -/
noncomputable def mutInfo (J : FinLaw (α × β)) : ℝ :=
  shannonH J.fst + shannonH J.snd - shannonH J

/-- Conditional mutual information `I(X : Y | Z)` of a joint law `J` on `(α × β) × γ`. -/
noncomputable def condMutInfo (J : FinLaw ((α × β) × γ)) : ℝ :=
  shannonH (J.map (fun t => (t.1.1, t.2))) + shannonH (J.map (fun t => (t.1.2, t.2))) -
    shannonH J - shannonH (J.map Prod.snd)

/-- Basic nonnegativity of Shannon entropy. -/
lemma shannonH_nonneg (X : FinLaw α) : 0 ≤ shannonH X :=
  Finset.sum_nonneg (fun a _ => eta_nonneg (X.nonneg a) (X.le_one a))

/-- Entropy is invariant under bijections. -/
lemma shannonH_map_equiv (X : FinLaw α) (e : α ≃ β) :
    shannonH (X.map e) = shannonH X := by
  unfold shannonH
  refine Fintype.sum_equiv e.symm _ _ (fun b => ?_)
  rw [FinLaw.map_p_of_equiv]

/-- Entropy of a point mass is zero. -/
lemma shannonH_dirac (a : α) : shannonH (FinLaw.dirac a) = 0 := by
  classical
  unfold shannonH FinLaw.dirac
  refine Finset.sum_eq_zero (fun x _ => ?_)
  dsimp only
  split_ifs
  · exact eta_one
  · exact eta_zero

/-- Entropy of a uniform distribution on a nonempty finite set `S` is `log_2 |S|`. -/
lemma shannonH_uniform (S : Finset α) (hS : S.Nonempty) :
    shannonH (FinLaw.uniform S hS) = Real.logb 2 (S.card : ℝ) := by
  classical
  unfold shannonH
  simp_rw [FinLaw.uniform_p]
  have hcard : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  calc
    ∑ x : α, eta (if x ∈ S then (S.card : ℝ)⁻¹ else 0)
        = ∑ x : α, if x ∈ S then eta (S.card : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          split_ifs
          · rfl
          · exact eta_zero
    _ = ∑ x ∈ S, eta (S.card : ℝ)⁻¹ := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = (S.card : ℝ) * (-(S.card : ℝ)⁻¹ * Real.logb 2 (S.card : ℝ)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]; rfl
    _ = Real.logb 2 (S.card : ℝ) := by
          rw [logb_two_inv]
          field_simp [ne_of_gt hcard]

/-- Entropy of a uniform subgroup distribution is `log_2 |H|`. -/
lemma shannonH_uniformSubgroup {G : Type*} [AddCommGroup G] [Fintype G] (H : AddSubgroup G) :
    shannonH (FinLaw.uniformSubgroup H) = Real.logb 2 (Nat.card H : ℝ) := by
  unfold FinLaw.uniformSubgroup
  rw [shannonH_uniform, card_subgroupFinset]

/-- Translation invariance of Shannon entropy. -/
lemma shannonH_translate {G : Type*} [AddCommGroup G] [Fintype G] (X : FinLaw G) (a : G) :
    shannonH (X.translate a) = shannonH X :=
  shannonH_map_equiv X (Equiv.addRight a)

/-- Negation invariance of Shannon entropy. -/
lemma shannonH_neg {G : Type*} [AddCommGroup G] [Fintype G] (X : FinLaw G) :
    shannonH X.neg = shannonH X :=
  shannonH_map_equiv X (Equiv.neg G)

/-- Swap invariance of joint Shannon entropy. -/
lemma shannonH_swap (J : FinLaw (α × β)) : shannonH J.swap = shannonH J :=
  shannonH_map_equiv J (Equiv.prodComm α β)

/-- Entropy of an independent product is the sum of entropies. -/
lemma shannonH_prod (X : FinLaw α) (Y : FinLaw β) :
    shannonH (X.prod Y) = shannonH X + shannonH Y := by
  unfold shannonH FinLaw.prod
  simp only
  rw [Fintype.sum_prod_type]
  have hterm : ∀ a b, eta (X.p a * Y.p b) = eta (X.p a) * Y.p b + X.p a * eta (Y.p b) := by
    intro a b
    unfold eta
    rcases eq_or_lt_of_le (X.nonneg a) with ha | ha
    · simp [← ha]
    · rcases eq_or_lt_of_le (Y.nonneg b) with hb | hb
      · simp [← hb]
      · rw [logb_two_mul (ne_of_gt ha) (ne_of_gt hb)]
        ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Y.sum_eq_one, mul_one]
  rw [← Finset.sum_mul, X.sum_eq_one, one_mul]

/-- Entropy of an independent product over a finite family is the sum of entropies. -/
lemma shannonH_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {τ : ι → Type*} [∀ i, Fintype (τ i)]
    (X : ∀ i, FinLaw (τ i)) :
    shannonH (FinLaw.pi X) = ∑ i, shannonH (X i) := by
  have key : ∀ (s : Finset ι),
      shannonH (FinLaw.pi (fun i : s => X i.1)) = ∑ i ∈ s, shannonH (X i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hsub : ∀ f : (i : (∅ : Finset ι)) → τ i.1,
          (FinLaw.pi (fun i : (∅ : Finset ι) => X i.1)).p f = 1 := by
        intro f; simp [FinLaw.pi]
      simp [shannonH, hsub, eta_one]
    | @insert a s ha ih =>
      let e : ((i : ↥(insert a s)) → τ i.1) ≃ τ a × ((i : ↥s) → τ i.1) :=
        { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩,
            fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i =>
            if h : i.1 = a then h.symm ▸ p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := by
            intro f; funext ⟨i, hi⟩
            by_cases h : i = a
            · subst h; simp
            · simp [h]
          right_inv := by
            rintro ⟨x, g⟩
            apply Prod.ext
            · simp
            · funext i
              have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
              simp [hne] }
      have hmap : (FinLaw.pi (fun i : ↥(insert a s) => X i.1)).map e =
          (X a).prod (FinLaw.pi (fun i : ↥s => X i.1)) := by
        ext ⟨x, g⟩
        rw [FinLaw.map_p_of_equiv]
        simp only [FinLaw.pi, FinLaw.prod]
        let e' : Option ↥s ≃ ↥(insert a s) :=
          { toFun := fun o => match o with
              | none => ⟨a, Finset.mem_insert_self a s⟩
              | some i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩
            invFun := fun i =>
              if h : i.1 = a then none
              else some ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
            left_inv := fun o => by
              cases o with
              | none => simp
              | some i =>
                have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
                simp [hne]
            right_inv := fun i => by
              by_cases h : i.1 = a
              · simp [h]; ext; exact h.symm
              · simp [h] }
        rw [← Fintype.prod_equiv e' (fun o => (X (e' o).1).p (e.symm (x, g) (e' o)))
          (fun i : ↥(insert a s) => (X i.1).p (e.symm (x, g) i)) (fun _ => rfl)]
        rw [Fintype.prod_option]
        congr 1
        · simp [e, e']
        · refine Finset.prod_congr rfl (fun i _ => ?_)
          have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
          simp [e, e', hne]
      rw [← shannonH_map_equiv _ e, hmap, shannonH_prod, ih, Finset.sum_insert ha]
  let eAll : (∀ i : ι, τ i) ≃ (∀ i : (Finset.univ : Finset ι), τ i.1) :=
    { toFun := fun f i => f i.1
      invFun := fun g i => g ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmap : (FinLaw.pi X).map eAll = FinLaw.pi (fun i : (Finset.univ : Finset ι) => X i.1) := by
    ext g
    rw [FinLaw.map_p_of_equiv]
    simp only [FinLaw.pi]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _))
      (fun i : (Finset.univ : Finset ι) => (X i.1).p (g i))
      (fun i : ι => (X i).p (g ⟨i, Finset.mem_univ i⟩)) (fun _ => rfl)).symm
  rw [← shannonH_map_equiv _ eAll, hmap, key]

lemma shannonH_pow (X : FinLaw α) (n : ℕ) :
    shannonH (X.pow n) = n * shannonH X := by
  unfold FinLaw.pow
  rw [shannonH_pi]
  simp

/-! ## Gibbs Inequality and Log-Sum Inequality -/

/-- Elementary natural-log inequality `a * ln(a / b) ≥ a - b` for `a ≥ 0, b > 0`. -/
lemma mul_log_div_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * Real.log (a / b) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb hpos)
    have hlog : Real.log (b / a) = -Real.log (a / b) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt hpos)
    have hsimp : a * (b / a - 1) = b - a := by field_simp [ne_of_gt hpos]
    linarith

/-- Strict inequality in `a * ln(a / b) ≥ a - b` when `a ≠ b`. -/
lemma mul_log_div_gt_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hne : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp; exact hb
  · have hne' : b / a ≠ 1 := by
      intro h
      exact hne ((div_eq_one_iff_eq (ne_of_gt hpos)).mp h).symm
    have h := Real.log_lt_sub_one_of_pos (div_pos hb hpos) hne'
    have hlog : Real.log (b / a) = -Real.log (a / b) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog] at h
    have hmul := mul_lt_mul_of_pos_left h hpos
    have hsimp : a * (b / a - 1) = b - a := by field_simp [ne_of_gt hpos]
    linarith

/-- Log-sum inequality in base 2: for `a_i ≥ 0, b_i ≥ 0` with `b_i = 0 → a_i = 0`,
    `∑_i a_i log_2(a_i / b_i) ≥ (∑_i a_i) log_2 ((∑_i a_i) / (∑_i b_i))`. -/
lemma log_sum_ineq {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hab : ∀ i ∈ s, b i = 0 → a i = 0) :
    (∑ i ∈ s, a i) * Real.logb 2 ((∑ i ∈ s, a i) / (∑ i ∈ s, b i)) ≤
      ∑ i ∈ s, a i * Real.logb 2 (a i / b i) := by
  set A := ∑ i ∈ s, a i
  set B := ∑ i ∈ s, b i
  have hA : 0 ≤ A := Finset.sum_nonneg ha
  have hB : 0 ≤ B := Finset.sum_nonneg hb
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have ha0 : ∀ i ∈ s, a i = 0 := fun i hi =>
      le_antisymm (by
        have := Finset.single_le_sum ha hi
        linarith [hA0.symm]) (ha i hi)
    have hrhs : ∑ i ∈ s, a i * Real.logb 2 (a i / b i) = 0 :=
      Finset.sum_eq_zero (fun i hi => by rw [ha0 i hi, zero_mul])
    rw [← hA0, zero_mul, hrhs]
  · have hBpos : 0 < B := by
      by_contra hle
      push Not at hle
      have hB0 : B = 0 := le_antisymm hle hB
      have hb0 : ∀ i ∈ s, b i = 0 := fun i hi =>
        le_antisymm (by
          have := Finset.single_le_sum hb hi
          linarith [hB0]) (hb i hi)
      have hA0 : A = 0 := Finset.sum_eq_zero (fun i hi => hab i hi (hb0 i hi))
      linarith
    have hln2 : 0 < Real.log 2 := log2_pos
    rw [logb_two_eq]
    simp_rw [logb_two_eq, ← mul_div_assoc]
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hln2)
    have hterm : ∀ i ∈ s,
        a i * Real.log (A / B) + (a i - (A / B) * b i) ≤ a i * Real.log (a i / b i) := by
      intro i hi
      rcases eq_or_lt_of_le (ha i hi) with hai0 | haipos
      · rw [← hai0, zero_mul, zero_mul, zero_add, zero_sub]
        have hnonneg : 0 ≤ A / B * b i := mul_nonneg (div_nonneg hA (le_of_lt hBpos)) (hb i hi)
        linarith
      · have hbipos : 0 < b i := by
          rcases eq_or_lt_of_le (hb i hi) with hbi0 | hbi
          · exfalso; linarith [hab i hi hbi0.symm]
          · exact hbi
        have h1 := mul_log_div_ge_sub (ha i hi) (mul_pos (div_pos hApos hBpos) hbipos)
        have hdiv : a i / ((A / B) * b i) = (a i / b i) / (A / B) := by
          field_simp [ne_of_gt hApos, ne_of_gt hBpos, ne_of_gt hbipos]
        rw [hdiv, Real.log_div (ne_of_gt (div_pos haipos hbipos)) (ne_of_gt (div_pos hApos hBpos))] at h1
        linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hcancel : A - A / B * B = 0 := by field_simp [ne_of_gt hBpos]; ring
    linarith

/-- Gibbs inequality: `D_KL(P || Q) ≥ 0` whenever `P ≪ Q` and `∑ Q ≤ ∑ P` (in particular for
    probability `P` and subprobability `Q`). -/
lemma klDiv_nonneg_of_sum_le (P Q : α → ℝ) (hP : ∀ a, 0 ≤ P a) (hQ : ∀ a, 0 ≤ Q a)
    (habs : ∀ a, Q a = 0 → P a = 0) (hsum : ∑ a, Q a ≤ ∑ a, P a) :
    0 ≤ klDiv P Q := by
  unfold klDiv
  have hls := log_sum_ineq Finset.univ P Q (fun a _ => hP a) (fun a _ => hQ a)
    (fun a _ => habs a)
  set A := ∑ a, P a
  set B := ∑ a, Q a
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun a _ => hP a)) with hA0 | hApos
  · have hP0 : ∀ a, P a = 0 := fun a =>
      le_antisymm (by have := Finset.single_le_sum (fun x _ => hP x) (Finset.mem_univ a); linarith) (hP a)
    have hzero : ∑ a, P a * Real.logb 2 (P a / Q a) = 0 :=
      Finset.sum_eq_zero (fun a _ => by rw [hP0 a, zero_mul])
    linarith
  · have hBpos : 0 < B := by
      by_contra hle
      push Not at hle
      have hB0 : B = 0 := le_antisymm hle (Finset.sum_nonneg (fun a _ => hQ a))
      have hQ0 : ∀ a, Q a = 0 := fun a =>
        le_antisymm (by have := Finset.single_le_sum (fun x _ => hQ x) (Finset.mem_univ a); linarith) (hQ a)
      have hA0 : A = 0 := Finset.sum_eq_zero (fun a _ => habs a (hQ0 a))
      linarith
    have hge1 : 1 ≤ A / B := (one_le_div hBpos).mpr hsum
    have hnonneg : 0 ≤ A * Real.logb 2 (A / B) :=
      mul_nonneg (le_of_lt hApos) (logb_two_nonneg hge1)
    linarith

/-- Gibbs inequality for probability laws: `D_KL(P || Q) ≥ 0` when `P ≪ Q`. -/
lemma klDiv_nonneg (P Q : FinLaw α) (habs : ∀ a, Q.p a = 0 → P.p a = 0) :
    0 ≤ klDiv P.p Q.p :=
  klDiv_nonneg_of_sum_le P.p Q.p P.nonneg Q.nonneg habs (by rw [P.sum_eq_one, Q.sum_eq_one])

/-- Equality in Gibbs inequality holds iff `P = Q`. -/
lemma klDiv_eq_zero_iff (P Q : FinLaw α) (habs : ∀ a, Q.p a = 0 → P.p a = 0) :
    klDiv P.p Q.p = 0 ↔ P = Q := by
  constructor
  · intro hzero
    ext a
    by_contra hne
    have hln2 : 0 < Real.log 2 := log2_pos
    have hsum_ln : ∑ x, P.p x * Real.log (P.p x / Q.p x) = 0 := by
      have h1 : klDiv P.p Q.p = (∑ x, P.p x * Real.log (P.p x / Q.p x)) / Real.log 2 := by
        unfold klDiv
        simp_rw [logb_two_eq, ← mul_div_assoc]
        rw [← Finset.sum_div]
      rw [h1, div_eq_zero_iff] at hzero
      exact hzero.resolve_right (ne_of_gt hln2)
    have hterm_ge : ∀ x, P.p x - Q.p x ≤ P.p x * Real.log (P.p x / Q.p x) := by
      intro x
      rcases eq_or_lt_of_le (Q.nonneg x) with hqx0 | hqxpos
      · have hpx0 : P.p x = 0 := habs x hqx0.symm
        rw [hpx0, ← hqx0, sub_self, zero_mul]
      · exact mul_log_div_ge_sub (P.nonneg x) hqxpos
    have hstrict : P.p a - Q.p a < P.p a * Real.log (P.p a / Q.p a) := by
      rcases eq_or_lt_of_le (Q.nonneg a) with hqa0 | hqapos
      · exfalso; exact hne ((habs a hqa0.symm).trans hqa0)
      · exact mul_log_div_gt_sub (P.nonneg a) hqapos hne
    have hlt : ∑ x, (P.p x - Q.p x) < ∑ x, P.p x * Real.log (P.p x / Q.p x) :=
      Finset.sum_lt_sum (fun x _ => hterm_ge x) ⟨a, Finset.mem_univ a, hstrict⟩
    rw [Finset.sum_sub_distrib, P.sum_eq_one, Q.sum_eq_one, sub_self, hsum_ln] at hlt
    exact lt_irrefl 0 hlt
  · rintro rfl
    unfold klDiv
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rcases eq_or_lt_of_le (P.nonneg a) with ha | ha
    · simp [← ha]
    · rw [div_self (ne_of_gt ha), logb_two_one, mul_zero]

/-- Upper bound `H(X) ≤ log_2 |α|`. -/
lemma shannonH_le_log_card (X : FinLaw α) :
    shannonH X ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  have hne : (Finset.univ : Finset α).Nonempty := by
    obtain ⟨a, _⟩ := X.exists_pos
    exact ⟨a, Finset.mem_univ a⟩
  let U := FinLaw.uniform (Finset.univ : Finset α) hne
  have hU_p : ∀ a, U.p a = (Fintype.card α : ℝ)⁻¹ := by
    intro a
    classical
    unfold U
    rw [FinLaw.uniform_p]
    simp
  have hU_pos : ∀ a, 0 < U.p a := by
    intro a
    rw [hU_p]
    exact inv_pos.mpr (Nat.cast_pos.mpr X.card_pos)
  have hkl : 0 ≤ klDiv X.p U.p :=
    klDiv_nonneg X U (fun a ha => absurd ha (ne_of_gt (hU_pos a)))
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr X.card_pos
  have heq : klDiv X.p U.p = Real.logb 2 (Fintype.card α : ℝ) - shannonH X := by
    unfold klDiv shannonH eta
    have hterm : ∀ a, X.p a * Real.logb 2 (X.p a / U.p a) =
        X.p a * Real.logb 2 (Fintype.card α : ℝ) + X.p a * Real.logb 2 (X.p a) := by
      intro a
      rcases eq_or_lt_of_le (X.nonneg a) with ha | ha
      · simp [← ha]
      · rw [hU_p a, div_inv_eq_mul, logb_two_mul (ne_of_gt ha) (ne_of_gt hcard_pos)]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, X.sum_eq_one, one_mul]
    simp_rw [neg_mul, Finset.sum_neg_distrib]
    ring
  linarith

/-! ## Chain Rule, Mutual Information, and Strong Subadditivity -/

/-- Chain rule: `H(X, Y) = H(Y) + H(X | Y)`. -/
theorem chain_rule (J : FinLaw (α × β)) :
    shannonH J = shannonH J.snd + condH J := by
  unfold shannonH condH
  rw [Fintype.sum_prod_type_right]
  have hterm : ∀ b, ∑ a, eta (J.p (a, b)) =
      eta (J.snd.p b) + J.snd.p b * ∑ a, eta ((J.condSnd b).p a) := by
    intro b
    rcases eq_or_lt_of_le (J.snd.nonneg b) with hb0 | hbpos
    · rw [← hb0, eta_zero, zero_mul, add_zero]
      exact Finset.sum_eq_zero (fun a _ => by rw [J.eq_zero_of_snd_eq_zero hb0.symm a, eta_zero])
    · rw [Finset.mul_sum]
      have h1 : eta (J.snd.p b) = ∑ a, -(J.p (a, b)) * Real.logb 2 (J.snd.p b) := by
        unfold eta
        rw [FinLaw.snd_p, ← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
      rw [h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [J.condSnd_p_of_pos hbpos a]
      unfold eta
      rcases eq_or_lt_of_le (J.nonneg (a, b)) with hab0 | habpos
      · simp [← hab0]
      · rw [logb_two_div (ne_of_gt habpos) (ne_of_gt hbpos)]
        field_simp [ne_of_gt hbpos]
        ring
  simp_rw [hterm, Finset.sum_add_distrib]
  rfl

lemma condH_eq_sub (J : FinLaw (α × β)) :
    condH J = shannonH J - shannonH J.snd := by
  linarith [chain_rule J]

lemma condH_nonneg (J : FinLaw (α × β)) : 0 ≤ condH J :=
  Finset.sum_nonneg (fun b _ => mul_nonneg (J.snd.nonneg b) (shannonH_nonneg _))

lemma shannonH_snd_le (J : FinLaw (α × β)) : shannonH J.snd ≤ shannonH J := by
  linarith [chain_rule J, condH_nonneg J]

lemma shannonH_fst_le (J : FinLaw (α × β)) : shannonH J.fst ≤ shannonH J := by
  have h := shannonH_snd_le J.swap
  rwa [FinLaw.swap_snd, shannonH_swap] at h

/-- Mutual information equals KL divergence from the product of marginals. -/
theorem mutInfo_eq_klDiv (J : FinLaw (α × β)) :
    mutInfo J = klDiv J.p (J.fst.prod J.snd).p := by
  unfold mutInfo klDiv shannonH eta FinLaw.prod
  simp only
  have hterm : ∀ p : α × β,
      J.p p * Real.logb 2 (J.p p / (J.fst.p p.1 * J.snd.p p.2)) =
        J.p p * Real.logb 2 (J.p p) - J.p p * Real.logb 2 (J.fst.p p.1) -
          J.p p * Real.logb 2 (J.snd.p p.2) := by
    rintro ⟨a, b⟩
    rcases eq_or_lt_of_le (J.nonneg (a, b)) with h0 | hpos
    · simp [← h0]
    · have ha : 0 < J.fst.p a := lt_of_lt_of_le hpos (J.p_le_fst a b)
      have hb : 0 < J.snd.p b := lt_of_lt_of_le hpos (J.p_le_snd a b)
      rw [logb_two_div (ne_of_gt hpos) (ne_of_gt (mul_pos ha hb)),
        logb_two_mul (ne_of_gt ha) (ne_of_gt hb)]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hfst : ∑ p : α × β, J.p p * Real.logb 2 (J.fst.p p.1) =
      ∑ a : α, J.fst.p a * Real.logb 2 (J.fst.p a) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only
    rw [← Finset.sum_mul, ← FinLaw.fst_p]
  have hsnd : ∑ p : α × β, J.p p * Real.logb 2 (J.snd.p p.2) =
      ∑ b : β, J.snd.p b * Real.logb 2 (J.snd.p b) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only
    rw [← Finset.sum_mul, ← FinLaw.snd_p]
  rw [hfst, hsnd]
  simp_rw [neg_mul, Finset.sum_neg_distrib]
  ring

/-- Nonnegativity of mutual information (`I(X : Y) ≥ 0`). -/
theorem mutInfo_nonneg (J : FinLaw (α × β)) : 0 ≤ mutInfo J := by
  rw [mutInfo_eq_klDiv]
  refine klDiv_nonneg J (J.fst.prod J.snd) (fun ⟨a, b⟩ h => ?_)
  simp only [FinLaw.prod] at h
  rcases mul_eq_zero.mp h with ha | hb
  · exact J.eq_zero_of_fst_eq_zero ha b
  · exact J.eq_zero_of_snd_eq_zero hb a

/-- Mutual information is zero iff the joint law is the product of its marginals. -/
theorem mutInfo_eq_zero_iff (J : FinLaw (α × β)) :
    mutInfo J = 0 ↔ J = J.fst.prod J.snd := by
  rw [mutInfo_eq_klDiv]
  refine klDiv_eq_zero_iff J (J.fst.prod J.snd) (fun ⟨a, b⟩ h => ?_)
  simp only [FinLaw.prod] at h
  rcases mul_eq_zero.mp h with ha | hb
  · exact J.eq_zero_of_fst_eq_zero ha b
  · exact J.eq_zero_of_snd_eq_zero hb a

lemma mutInfo_symm (J : FinLaw (α × β)) : mutInfo J.swap = mutInfo J := by
  unfold mutInfo
  rw [FinLaw.swap_fst, FinLaw.swap_snd, shannonH_swap]
  ring

lemma mutInfo_le_fst (J : FinLaw (α × β)) : mutInfo J ≤ shannonH J.fst := by
  unfold mutInfo
  linarith [shannonH_snd_le J]

lemma mutInfo_le_snd (J : FinLaw (α × β)) : mutInfo J ≤ shannonH J.snd := by
  unfold mutInfo
  linarith [shannonH_fst_le J]

lemma shannonH_le_add_marginals (J : FinLaw (α × β)) :
    shannonH J ≤ shannonH J.fst + shannonH J.snd := by
  have := mutInfo_nonneg J
  unfold mutInfo at this
  linarith

/-- Conditional mutual information equals the average mutual information over the conditioning variable. -/
theorem condMutInfo_eq_sum (J : FinLaw ((α × β) × γ)) :
    condMutInfo J = ∑ c, J.snd.p c * mutInfo (J.condSnd c) := by
  unfold condMutInfo
  let J1 : FinLaw (α × γ) := J.map (fun t => (t.1.1, t.2))
  let J2 : FinLaw (β × γ) := J.map (fun t => (t.1.2, t.2))
  have h1snd : J1.snd = J.snd := by
    unfold J1 FinLaw.snd
    rw [FinLaw.map_comp]
    rfl
  have h2snd : J2.snd = J.snd := by
    unfold J2 FinLaw.snd
    rw [FinLaw.map_comp]
    rfl
  have h1cond : ∀ c, 0 < J.snd.p c → J1.condSnd c = (J.condSnd c).fst := by
    intro c hc
    have hc1 : 0 < J1.snd.p c := by rwa [h1snd]
    ext a
    rw [J1.condSnd_p_of_pos hc1, FinLaw.fst_p, h1snd]
    simp_rw [FinLaw.condSnd_p_of_pos J hc]
    rw [← Finset.sum_div]
    congr 1
    classical
    unfold J1
    rw [FinLaw.map_p]
    have hfilt : Finset.univ.filter (fun t : (α × β) × γ => (t.1.1, t.2) = (a, c)) =
        Finset.univ.image (fun b : β => ((a, b), c)) := by
      ext ⟨⟨a', b'⟩, c'⟩
      simp [and_comm, eq_comm]
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2)]
  have h2cond : ∀ c, 0 < J.snd.p c → J2.condSnd c = (J.condSnd c).snd := by
    intro c hc
    have hc2 : 0 < J2.snd.p c := by rwa [h2snd]
    ext b
    rw [J2.condSnd_p_of_pos hc2, h2snd, FinLaw.snd_p (J.condSnd c)]
    have hterm : ∀ a : α, (J.condSnd c).p (a, b) = J.p ((a, b), c) / J.snd.p c :=
      fun a => FinLaw.condSnd_p_of_pos J hc (a, b)
    simp_rw [hterm]
    rw [← Finset.sum_div]
    congr 1
    classical
    unfold J2
    rw [FinLaw.map_p]
    have hfilt : Finset.univ.filter (fun t : (α × β) × γ => (t.1.2, t.2) = (b, c)) =
        Finset.univ.image (fun a : α => ((a, b), c)) := by
      ext ⟨⟨a', b'⟩, c'⟩
      simp [eq_comm]
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).1)]
  have hchainJ : shannonH J = shannonH J.snd + condH J := chain_rule J
  have hchain1 : shannonH J1 = shannonH J.snd + condH J1 := by
    have := chain_rule J1; rwa [h1snd] at this
  have hchain2 : shannonH J2 = shannonH J.snd + condH J2 := by
    have := chain_rule J2; rwa [h2snd] at this
  have hJ1 : J.map (fun t => (t.1.1, t.2)) = J1 := rfl
  have hJ2 : J.map (fun t => (t.1.2, t.2)) = J2 := rfl
  have hJsnd : J.map Prod.snd = J.snd := rfl
  rw [hJ1, hJ2, hJsnd, hchain1, hchain2, hchainJ]
  have hlin : shannonH J.snd + condH J1 + (shannonH J.snd + condH J2) -
      (shannonH J.snd + condH J) - shannonH J.snd = condH J1 + condH J2 - condH J := by ring
  rw [hlin]
  unfold condH mutInfo
  rw [h1snd, h2snd, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rcases eq_or_lt_of_le (J.snd.nonneg c) with hc0 | hcpos
  · simp [← hc0]
  · rw [h1cond c hcpos, h2cond c hcpos]
    ring

/-- Strong subadditivity / nonnegativity of conditional mutual information (`I(X : Y | Z) ≥ 0`). -/
theorem condMutInfo_nonneg (J : FinLaw ((α × β) × γ)) : 0 ≤ condMutInfo J := by
  rw [condMutInfo_eq_sum]
  exact Finset.sum_nonneg (fun c _ => mul_nonneg (J.snd.nonneg c) (mutInfo_nonneg _))

/-! ## Random-Variable Ergonomic API on an Ambient Law `Ω` -/

/-- Entropy of a deterministic function does not exceed the entropy of the input. -/
lemma shannonH_map_le (X : FinLaw α) (f : α → β) :
    shannonH (X.map f) ≤ shannonH X := by
  let J : FinLaw (α × β) := X.map (fun a => (a, f a))
  have hJ_eq : shannonH J = shannonH X := by
    classical
    unfold shannonH J
    have hsupp : ∀ p : α × β,
        (X.map (fun a => (a, f a))).p p = if p.2 = f p.1 then X.p p.1 else 0 := by
      rintro ⟨a, b⟩
      rw [FinLaw.map_p]
      by_cases h : b = f a
      · subst h
        have hf : Finset.univ.filter (fun x : α => (x, f x) = (a, f a)) = {a} := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq, and_iff_left_iff_imp]
          intro hx
          exact congrArg f hx
        rw [hf, Finset.sum_singleton]
        simp
      · have hf : Finset.univ.filter (fun x : α => (x, f x) = (a, b)) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          intro heq
          have h1 := (Prod.mk.inj heq).1
          have h2 := (Prod.mk.inj heq).2
          exact h (h2.symm.trans (congrArg f h1))
        rw [hf, Finset.sum_empty]
        simp [h]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp_rw [hsupp]
    rw [Finset.sum_eq_single (f a)]
    · simp
    · intro b _ hb; simp [hb, eta_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJsnd : J.snd = X.map f := by
    unfold J FinLaw.snd
    rw [FinLaw.map_comp]
    rfl
  have := shannonH_snd_le J
  rw [hJsnd, hJ_eq] at this
  exact this

/-- Adding a deterministic function of `X` does not change entropy: `H(X, f(X)) = H(X)`. -/
lemma shannonH_pair_self_map (Ω : FinLaw ω) (X : ω → α) (f : α → β) :
    shannonH (Ω.map (fun w => (X w, f (X w)))) = shannonH (Ω.map X) := by
  have h1 : Ω.map (fun w => (X w, f (X w))) = (Ω.map X).map (fun a => (a, f a)) :=
    (FinLaw.map_comp Ω X (fun a => (a, f a))).symm
  rw [h1]
  have hle1 : shannonH ((Ω.map X).map (fun a => (a, f a))) ≤ shannonH (Ω.map X) :=
    shannonH_map_le (Ω.map X) (fun a => (a, f a))
  have hle2 : shannonH (Ω.map X) ≤ shannonH ((Ω.map X).map (fun a => (a, f a))) := by
    have hback : ((Ω.map X).map (fun a => (a, f a))).map Prod.fst = Ω.map X := by
      rw [FinLaw.map_comp]; exact FinLaw.map_id _
    simpa [hback] using shannonH_map_le ((Ω.map X).map (fun a => (a, f a))) Prod.fst
  exact le_antisymm hle1 hle2

/-- If `X` and `Y` determine each other on `Ω`, they have equal entropy. -/
lemma shannonH_map_eq_of_bij (Ω : FinLaw ω) (X : ω → α) (Y : ω → β)
    (f : α → β) (g : β → α) (hfg : ∀ w, f (X w) = Y w) (hgf : ∀ w, g (Y w) = X w) :
    shannonH (Ω.map X) = shannonH (Ω.map Y) := by
  have h1 : Ω.map Y = (Ω.map X).map f := by
    rw [FinLaw.map_comp]
    congr 1; funext w; exact (hfg w).symm
  have h2 : Ω.map X = (Ω.map Y).map g := by
    rw [FinLaw.map_comp]
    congr 1; funext w; exact (hgf w).symm
  exact le_antisymm (h2 ▸ shannonH_map_le _ g) (h1 ▸ shannonH_map_le _ f)

/-- Special case where `Y = id`: if `X` is invertible on `Ω`, then `H(X) = H(Ω)`. -/
lemma shannonH_map_eq_self_of_bij (Ω : FinLaw ω) (X : ω → α)
    (f : α → ω) (hf : ∀ w, f (X w) = w) :
    shannonH (Ω.map X) = shannonH Ω := by
  have h := shannonH_map_eq_of_bij Ω X id f X hf (fun _ => rfl)
  rwa [FinLaw.map_id] at h

/-- If `X` determines `Y` (i.e. `Y = f ∘ X`), then `H(Y) ≤ H(X)`. -/
lemma shannonH_map_le_of_comp (Ω : FinLaw ω) (X : ω → α) (Y : ω → β)
    (f : α → β) (hf : ∀ w, f (X w) = Y w) :
    shannonH (Ω.map Y) ≤ shannonH (Ω.map X) := by
  have h : Ω.map Y = (Ω.map X).map f := by
    rw [FinLaw.map_comp]
    congr 1; funext w; exact (hf w).symm
  rw [h]
  exact shannonH_map_le (Ω.map X) f

/-- Submodularity for any three variables `X, Y, Z` on `Ω`:
    `H(X, Y, Z) + H(Z) ≤ H(X, Z) + H(Y, Z)`. -/
lemma shannonH_submod (Ω : FinLaw ω) (X : ω → α) (Y : ω → β) (Z : ω → γ) :
    shannonH (Ω.map (fun w => ((X w, Y w), Z w))) + shannonH (Ω.map Z) ≤
      shannonH (Ω.map (fun w => (X w, Z w))) + shannonH (Ω.map (fun w => (Y w, Z w))) := by
  let J : FinLaw ((α × β) × γ) := Ω.map (fun w => ((X w, Y w), Z w))
  have h := condMutInfo_nonneg J
  unfold condMutInfo at h
  have h1 : J.map (fun t => (t.1.1, t.2)) = Ω.map (fun w => (X w, Z w)) := by
    unfold J; rw [FinLaw.map_comp]; rfl
  have h2 : J.map (fun t => (t.1.2, t.2)) = Ω.map (fun w => (Y w, Z w)) := by
    unfold J; rw [FinLaw.map_comp]; rfl
  have h3 : J.map Prod.snd = Ω.map Z := by
    unfold J; rw [FinLaw.map_comp]; rfl
  rw [h1, h2, h3] at h
  linarith

/-- Common-function submodularity: if `W` is determined by both `S` and `T`, then
    `H(S, T) + H(W) ≤ H(S) + H(T)`. -/
theorem common_function_submod (Ω : FinLaw ω) (S : ω → α) (T : ω → β) (W : ω → γ)
    (f : α → γ) (g : β → γ) (hf : ∀ w, f (S w) = W w) (hg : ∀ w, g (T w) = W w) :
    shannonH (Ω.map (fun w => (S w, T w))) + shannonH (Ω.map W) ≤
      shannonH (Ω.map S) + shannonH (Ω.map T) := by
  have hsub := shannonH_submod Ω S T W
  have hSW : shannonH (Ω.map (fun w => (S w, W w))) = shannonH (Ω.map S) := by
    refine shannonH_map_eq_of_bij Ω _ _ Prod.fst (fun s => (s, f s)) (fun _ => rfl) ?_
    intro w; exact Prod.ext rfl (hf w)
  have hTW : shannonH (Ω.map (fun w => (T w, W w))) = shannonH (Ω.map T) := by
    refine shannonH_map_eq_of_bij Ω _ _ Prod.fst (fun t => (t, g t)) (fun _ => rfl) ?_
    intro w; exact Prod.ext rfl (hg w)
  have hSTW : shannonH (Ω.map (fun w => ((S w, T w), W w))) =
      shannonH (Ω.map (fun w => (S w, T w))) := by
    refine shannonH_map_eq_of_bij Ω _ _ Prod.fst (fun st => (st, f st.1)) (fun _ => rfl) ?_
    intro w; exact Prod.ext rfl (hf w)
  linarith

/-- Conditioning reduces entropy: `H(X | Y, Z) ≤ H(X | Z)`, expressed as
    `H(X, Y, Z) - H(Y, Z) ≤ H(X, Z) - H(Z)`. -/
lemma condH_le_of_more_cond (Ω : FinLaw ω) (X : ω → α) (Y : ω → β) (Z : ω → γ) :
    shannonH (Ω.map (fun w => ((X w, Y w), Z w))) - shannonH (Ω.map (fun w => (Y w, Z w))) ≤
      shannonH (Ω.map (fun w => (X w, Z w))) - shannonH (Ω.map Z) := by
  linarith [shannonH_submod Ω X Y Z]

/-- Data processing for mutual information: `I(f(X) : Y) ≤ I(X : Y)`. -/
lemma mutInfo_map_fst_le (J : FinLaw (α × β)) (f : α → γ) :
    mutInfo (J.map (fun p => (f p.1, p.2))) ≤ mutInfo J := by
  unfold mutInfo
  have h1 : (J.map (fun p => (f p.1, p.2))).fst = J.map (fun p => f p.1) := by
    unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
  have h2 : (J.map (fun p => (f p.1, p.2))).snd = J.snd := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  rw [h1, h2]
  have hsub := shannonH_submod J Prod.fst Prod.snd (fun p => f p.1)
  have hXZ : shannonH (J.map (fun p => (p.1, f p.1))) = shannonH J.fst :=
    shannonH_pair_self_map J Prod.fst f
  have hXYZ : shannonH (J.map (fun p => ((p.1, p.2), f p.1))) = shannonH J := by
    have := shannonH_pair_self_map J id (fun p : α × β => f p.1)
    simpa [FinLaw.map_id] using this
  have hYZ : shannonH (J.map (fun p => (p.2, f p.1))) =
      shannonH (J.map (fun p => (f p.1, p.2))) :=
    shannonH_map_eq_of_bij J _ _ Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
  linarith

/-- Data processing for conditional mutual information: `I(f(X) : Y | Z) ≤ I(X : Y | Z)`. -/
lemma condMutInfo_map_fst_le (Ω : FinLaw ω) (X : ω → α) (Y : ω → β) (Z : ω → γ) (f : α → δ) :
    condMutInfo (Ω.map (fun w => ((f (X w), Y w), Z w))) ≤
      condMutInfo (Ω.map (fun w => ((X w, Y w), Z w))) := by
  let J1 : FinLaw ((δ × β) × γ) := Ω.map (fun w => ((f (X w), Y w), Z w))
  let J2 : FinLaw ((α × β) × γ) := Ω.map (fun w => ((X w, Y w), Z w))
  have hsnd : J1.snd = J2.snd := by
    unfold J1 J2 FinLaw.snd
    rw [FinLaw.map_comp, FinLaw.map_comp]
    rfl
  rw [condMutInfo_eq_sum J1, condMutInfo_eq_sum J2, hsnd]
  refine Finset.sum_le_sum (fun c _ => ?_)
  rcases eq_or_lt_of_le (J2.snd.nonneg c) with hc0 | hcpos
  · simp [← hc0]
  · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hcpos)
    have hcond : J1.condSnd c = (J2.condSnd c).map (fun p => (f p.1, p.2)) := by
      have hc1 : 0 < J1.snd.p c := by rwa [hsnd]
      ext ⟨d, b⟩
      rw [J1.condSnd_p_of_pos hc1, hsnd]
      classical
      rw [FinLaw.map_p (J2.condSnd c)]
      have hterm : ∀ x ∈ Finset.univ.filter (fun p : α × β => (f p.1, p.2) = (d, b)),
          (J2.condSnd c).p x = J2.p (x, c) / J2.snd.p c := fun x _ =>
        J2.condSnd_p_of_pos hcpos x
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
      congr 1
      unfold J1 J2
      rw [FinLaw.map_p]
      simp_rw [FinLaw.map_p]
      rw [← Finset.sum_biUnion]
      · congr 1
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        constructor
        · intro h
          refine ⟨(X w, b), ?_, ?_⟩
          · exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 rfl
          · exact Prod.ext (Prod.ext rfl (Prod.mk.inj (Prod.mk.inj h).1).2) (Prod.mk.inj h).2
        · rintro ⟨⟨a, b'⟩, h1, h2⟩
          have h2' := Prod.mk.inj h2
          have h2a := Prod.mk.inj h2'.1
          have h1' := Prod.mk.inj h1
          exact Prod.ext (Prod.ext ((congrArg f h2a.1).trans h1'.1) (h2a.2.trans h1'.2)) h2'.2
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
        have h1 := (Prod.mk.inj hw₁).1
        have h2 := (Prod.mk.inj hw₂).1
        exact hne (h1.symm.trans h2)
    rw [hcond]
    exact mutInfo_map_fst_le (J2.condSnd c) f

/-! ## Group-Valued Entropy Inequalities: Convolution Submodularity, Ruzsa Triangle, Data Processing -/

section GroupEntropy

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

/-- Adding an independent random variable cannot decrease entropy: `H(X) ≤ H(X + Y)`. -/
lemma shannonH_le_convAdd_left (X Y : FinLaw G) :
    shannonH X ≤ shannonH (X.convAdd Y) := by
  let Ω := X.prod Y
  have h1 : shannonH (Ω.map (fun p => (p.1 + p.2, p.2))) = shannonH X + shannonH Y := by
    have hbij : shannonH (Ω.map (fun p => (p.1 + p.2, p.2))) = shannonH Ω :=
      shannonH_map_eq_self_of_bij Ω _ (fun p => (p.1 - p.2, p.2)) (fun p => by simp)
    rw [hbij, shannonH_prod]
  have h2 : shannonH (Ω.map (fun p => (p.1 + p.2, p.2))) ≤
      shannonH (Ω.map (fun p => p.1 + p.2)) + shannonH (Ω.map Prod.snd) := by
    have h := shannonH_le_add_marginals (Ω.map (fun p => (p.1 + p.2, p.2)))
    have hf : (Ω.map (fun p => (p.1 + p.2, p.2))).fst = Ω.map (fun p => p.1 + p.2) := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    have hs : (Ω.map (fun p => (p.1 + p.2, p.2))).snd = Ω.map Prod.snd := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rwa [hf, hs] at h
  have hY : Ω.map Prod.snd = Y := FinLaw.prod_snd X Y
  have hXY : Ω.map (fun p => p.1 + p.2) = X.convAdd Y := rfl
  rw [hY, hXY] at h2
  linarith

lemma shannonH_le_convAdd_right (X Y : FinLaw G) :
    shannonH Y ≤ shannonH (X.convAdd Y) := by
  rw [FinLaw.convAdd_comm]
  exact shannonH_le_convAdd_left Y X

/-- Homomorphism data processing for convolution: for any group homomorphism `f : G →+ H`
    and independent `X, Y`, `H(f(X + Y)) - H(f(X)) ≤ H(X + Y) - H(X)`. -/
theorem shannonH_map_convAdd_sub_le (f : G →+ H) (X Y : FinLaw G) :
    shannonH ((X.convAdd Y).map f) - shannonH (X.map f) ≤
      shannonH (X.convAdd Y) - shannonH X := by
  let Ω := X.prod Y
  have hsub := condH_le_of_more_cond Ω (fun p => p.1 + p.2) Prod.snd (fun p => f (p.1 + p.2))
  have ht1 : shannonH (Ω.map (fun p => (p.1 + p.2, f (p.1 + p.2)))) = shannonH (X.convAdd Y) :=
    shannonH_pair_self_map Ω (fun p => p.1 + p.2) f
  have ht2 : Ω.map (fun p => f (p.1 + p.2)) = (X.convAdd Y).map f := by
    unfold FinLaw.convAdd; rw [FinLaw.map_comp]; rfl
  have ht3 : shannonH (Ω.map (fun p => ((p.1 + p.2, p.2), f (p.1 + p.2)))) =
      shannonH X + shannonH Y := by
    have hbij : shannonH (Ω.map (fun p => ((p.1 + p.2, p.2), f (p.1 + p.2)))) = shannonH Ω :=
      shannonH_map_eq_self_of_bij Ω _ (fun t => (t.1.1 - t.1.2, t.1.2)) (fun p => by simp)
    rw [hbij, shannonH_prod]
  have ht4 : shannonH (Ω.map (fun p => (p.2, f (p.1 + p.2)))) =
      shannonH (X.map f) + shannonH Y := by
    have hbij : shannonH (Ω.map (fun p => (p.2, f (p.1 + p.2)))) =
        shannonH (Ω.map (Prod.map f id)) :=
      shannonH_map_eq_of_bij Ω _ _ (fun q => (q.2 - f q.1, q.1))
        (fun q => (q.2, q.1 + f q.2))
        (fun p => by simp [Prod.map, map_add]) (fun p => by simp [Prod.map, map_add])
    have hprod : Ω.map (Prod.map f id) = (X.map f).prod Y := by
      rw [FinLaw.map_prod_map, FinLaw.map_id]
    rw [hbij, hprod, shannonH_prod]
  rw [ht1, ht2, ht3, ht4] at hsub
  linarith

/-- Submodularity of convolution: for independent `R, S, T` in an abelian group,
    `H(R + S + T) - H(R + S) ≤ H(R + T) - H(R)`. -/
theorem submodularity_convolution (R S T : FinLaw G) :
    shannonH ((R.convAdd S).convAdd T) - shannonH (R.convAdd S) ≤
      shannonH (R.convAdd T) - shannonH R := by
  let Ω := (R.prod S).prod T
  have hmapRS : Ω.map (fun t => (t.1.1 + t.1.2, t.2)) = (R.convAdd S).prod T := by
    have h := FinLaw.map_prod_map (R.prod S) T (fun p : G × G => p.1 + p.2) id
    rw [FinLaw.map_id] at h
    exact h
  have hsub := shannonH_submod Ω (fun t => t.1.1 + t.1.2) (fun t => t.1.1 + t.2)
    (fun t => t.1.1 + t.1.2 + t.2)
  have h1 : shannonH (Ω.map (fun t => (t.1.1 + t.1.2, t.1.1 + t.1.2 + t.2))) =
      shannonH (R.convAdd S) + shannonH T := by
    have hbij : shannonH (Ω.map (fun t => (t.1.1 + t.1.2, t.1.1 + t.1.2 + t.2))) =
        shannonH (Ω.map (fun t => (t.1.1 + t.1.2, t.2))) :=
      shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, p.2 - p.1))
        (fun p => (p.1, p.1 + p.2)) (fun t => by simp) (fun t => by simp)
    rw [hbij, hmapRS, shannonH_prod]
  have h2 : shannonH (Ω.map (fun t => (t.1.1 + t.2, t.1.1 + t.1.2 + t.2))) =
      shannonH (R.convAdd T) + shannonH S := by
    have hmapRT : Ω.map (fun t => (t.1.1 + t.2, t.1.2)) = (R.convAdd T).prod S := by
      let e : (G × G) × G ≃ (G × G) × G :=
        { toFun := fun t => ((t.1.1, t.2), t.1.2)
          invFun := fun t => ((t.1.1, t.2), t.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have he : Ω.map e = (R.prod T).prod S := by
        ext ⟨⟨r, t⟩, s⟩
        rw [FinLaw.map_p_of_equiv]
        simp only [Ω, FinLaw.prod, e, Equiv.coe_fn_symm_mk]
        ring
      have hcomp : Ω.map (fun t => (t.1.1 + t.2, t.1.2)) =
          (Ω.map e).map (Prod.map (fun p : G × G => p.1 + p.2) id) := by
        rw [FinLaw.map_comp]; rfl
      rw [hcomp, he, FinLaw.map_prod_map, FinLaw.map_id]
      rfl
    have hbij : shannonH (Ω.map (fun t => (t.1.1 + t.2, t.1.1 + t.1.2 + t.2))) =
        shannonH (Ω.map (fun t => (t.1.1 + t.2, t.1.2))) :=
      shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, p.2 - p.1))
        (fun p => (p.1, p.1 + p.2))
        (fun t => Prod.ext rfl (by simp only; abel)) (fun t => Prod.ext rfl (by simp only; abel))
    rw [hbij, hmapRT, shannonH_prod]
  have h3 : shannonH (Ω.map (fun t => ((t.1.1 + t.1.2, t.1.1 + t.2), t.1.1 + t.1.2 + t.2))) =
      shannonH R + shannonH S + shannonH T := by
    have hbij : shannonH (Ω.map (fun t => ((t.1.1 + t.1.2, t.1.1 + t.2), t.1.1 + t.1.2 + t.2))) =
        shannonH Ω :=
      shannonH_map_eq_self_of_bij Ω _
        (fun q => ((q.1.1 + q.1.2 - q.2, q.2 - q.1.2), q.2 - q.1.1))
        (fun t => by ext <;> simp only <;> abel)
    rw [hbij, shannonH_prod, shannonH_prod]
  have h4 : Ω.map (fun t => t.1.1 + t.1.2 + t.2) = (R.convAdd S).convAdd T := by
    change Ω.map ((fun p : G × G => p.1 + p.2) ∘ (fun t => (t.1.1 + t.1.2, t.2))) =
      ((R.convAdd S).prod T).map (fun p => p.1 + p.2)
    rw [← FinLaw.map_comp, hmapRS]
  rw [h1, h2, h3, h4] at hsub
  linarith

/-- Ruzsa triangle inequality: for `(A, B)` (with arbitrary joint law `J`) independent of `E`,
    `H(A - B) + H(E) ≤ H(A - E) + H(B - E)`. -/
theorem ruzsa_triangle (J : FinLaw (G × G)) (E : FinLaw G) :
    shannonH (J.map (fun ab => ab.1 - ab.2)) + shannonH E ≤
      shannonH (J.fst.convSub E) + shannonH (J.snd.convSub E) := by
  let Ω := J.prod E
  have hmap1 : Ω.map (fun t => (t.1.1, t.2)) = J.fst.prod E := by
    have h := FinLaw.map_prod_map J E Prod.fst id
    rw [FinLaw.map_id] at h
    exact h
  have hmap2 : Ω.map (fun t => (t.1.2, t.2)) = J.snd.prod E := by
    have h := FinLaw.map_prod_map J E Prod.snd id
    rw [FinLaw.map_id] at h
    exact h
  have hsubadd : shannonH (Ω.map (fun t => (t.1.1 - t.2, t.1.2 - t.2))) ≤
      shannonH (J.fst.convSub E) + shannonH (J.snd.convSub E) := by
    have h := shannonH_le_add_marginals (Ω.map (fun t => (t.1.1 - t.2, t.1.2 - t.2)))
    have hf : (Ω.map (fun t => (t.1.1 - t.2, t.1.2 - t.2))).fst = J.fst.convSub E := by
      change (Ω.map (fun t => (t.1.1 - t.2, t.1.2 - t.2))).map Prod.fst =
        (J.fst.prod E).map (fun p => p.1 - p.2)
      rw [FinLaw.map_comp]
      change Ω.map ((fun p : G × G => p.1 - p.2) ∘ (fun t => (t.1.1, t.2))) = _
      rw [← FinLaw.map_comp, hmap1]
    have hs : (Ω.map (fun t => (t.1.1 - t.2, t.1.2 - t.2))).snd = J.snd.convSub E := by
      change (Ω.map (fun t => (t.1.1 - t.2, t.1.2 - t.2))).map Prod.snd =
        (J.snd.prod E).map (fun p => p.1 - p.2)
      rw [FinLaw.map_comp]
      change Ω.map ((fun p : G × G => p.1 - p.2) ∘ (fun t => (t.1.2, t.2))) = _
      rw [← FinLaw.map_comp, hmap2]
    rwa [hf, hs] at h
  have hcond := condH_le_of_more_cond Ω (fun t => t.1.1 - t.2) Prod.fst (fun t => t.1.1 - t.1.2)
  have heq1 : shannonH (Ω.map (fun t => (t.1.1 - t.2, t.1.1 - t.1.2))) =
      shannonH (Ω.map (fun t => (t.1.1 - t.2, t.1.2 - t.2))) :=
    shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, p.1 - p.2)) (fun p => (p.1, p.1 - p.2))
      (fun t => Prod.ext rfl (by simp only; abel)) (fun t => Prod.ext rfl (by simp only; abel))
  have heq2 : shannonH (Ω.map (fun t => ((t.1.1 - t.2, t.1), t.1.1 - t.1.2))) =
      shannonH J + shannonH E := by
    have hbij : shannonH (Ω.map (fun t => ((t.1.1 - t.2, t.1), t.1.1 - t.1.2))) = shannonH Ω :=
      shannonH_map_eq_self_of_bij Ω _ (fun q => (q.1.2, q.1.2.1 - q.1.1))
        (fun t => Prod.ext rfl (by simp only; abel))
    rw [hbij, shannonH_prod]
  have heq3 : shannonH (Ω.map (fun t => (t.1, t.1.1 - t.1.2))) = shannonH J := by
    have h := shannonH_pair_self_map Ω Prod.fst (fun ab : G × G => ab.1 - ab.2)
    have hfst : Ω.map Prod.fst = J := FinLaw.prod_fst J E
    rwa [hfst] at h
  have heq4 : Ω.map (fun t => t.1.1 - t.1.2) = J.map (fun ab => ab.1 - ab.2) := by
    have h := FinLaw.map_comp Ω Prod.fst (fun ab : G × G => ab.1 - ab.2)
    have hfst : Ω.map Prod.fst = J := FinLaw.prod_fst J E
    rw [hfst] at h
    exact h.symm
  rw [heq1, heq2, heq3, heq4] at hcond
  linarith

/-- Independent version of Ruzsa triangle inequality:
    `H(A - B) + H(E) ≤ H(A - E) + H(B - E)`. -/
lemma ruzsa_triangle_indep (A B E : FinLaw G) :
    shannonH (A.convSub B) + shannonH E ≤
      shannonH (A.convSub E) + shannonH (B.convSub E) := by
  have h := ruzsa_triangle (A.prod B) E
  rwa [FinLaw.prod_fst, FinLaw.prod_snd] at h

/-- Characterization of zero sum distance `H(X + Y) = (H(X) + H(Y)) / 2`:
    both `X` and `Y` are uniform on cosets of a common subgroup `H ≤ G`. -/
theorem convAdd_entropy_eq_avg_iff (X Y : FinLaw G) :
    shannonH (X.convAdd Y) = (shannonH X + shannonH Y) / 2 ↔
      ∃ (H : AddSubgroup G) (a b : G),
        X = (FinLaw.uniformSubgroup H).translate a ∧
        Y = (FinLaw.uniformSubgroup H).translate b := by
  constructor
  · intro heq
    have hgeX := shannonH_le_convAdd_left X Y
    have hgeY := shannonH_le_convAdd_right X Y
    have hHX : shannonH (X.convAdd Y) = shannonH X := by linarith
    have hHY : shannonH (X.convAdd Y) = shannonH Y := by linarith
    let J1 : FinLaw (G × G) := (X.prod Y).map (fun p => (p.1 + p.2, p.2))
    have hJ1_H : shannonH J1 = shannonH X + shannonH Y := by
      have hbij : shannonH J1 = shannonH (X.prod Y) :=
        shannonH_map_eq_self_of_bij (X.prod Y) _ (fun p => (p.1 - p.2, p.2)) (fun p => by simp)
      rw [hbij, shannonH_prod]
    have hJ1_fst : J1.fst = X.convAdd Y := by
      unfold J1 FinLaw.fst FinLaw.convAdd; rw [FinLaw.map_comp]; rfl
    have hJ1_snd : J1.snd = Y := by
      unfold J1 FinLaw.snd; rw [FinLaw.map_comp]; exact FinLaw.prod_snd X Y
    have hI1 : mutInfo J1 = 0 := by
      unfold mutInfo; rw [hJ1_fst, hJ1_snd, hJ1_H, hHX]; ring
    have hind1 : J1 = (X.convAdd Y).prod Y := by
      have := (mutInfo_eq_zero_iff J1).mp hI1
      rwa [hJ1_fst, hJ1_snd] at this
    have hpt1 : ∀ z y, 0 < Y.p y → (X.convAdd Y).p z = X.p (z - y) := by
      intro z y hy
      have h1 : J1.p (z, y) = X.p (z - y) * Y.p y := by
        unfold J1
        have := FinLaw.map_p_of_equiv (X.prod Y)
          { toFun := fun p : G × G => (p.1 + p.2, p.2)
            invFun := fun p : G × G => (p.1 - p.2, p.2)
            left_inv := fun p => by simp
            right_inv := fun p => by simp } (z, y)
        simpa [FinLaw.prod] using this
      have h2 : J1.p (z, y) = (X.convAdd Y).p z * Y.p y := by
        rw [hind1]; rfl
      exact mul_right_cancel₀ (ne_of_gt hy) (h2.symm.trans h1)
    let J2 : FinLaw (G × G) := (X.prod Y).map (fun p => (p.1 + p.2, p.1))
    have hJ2_H : shannonH J2 = shannonH X + shannonH Y := by
      have hbij : shannonH J2 = shannonH (X.prod Y) :=
        shannonH_map_eq_self_of_bij (X.prod Y) _ (fun p => (p.2, p.1 - p.2)) (fun p => by simp)
      rw [hbij, shannonH_prod]
    have hJ2_fst : J2.fst = X.convAdd Y := by
      unfold J2 FinLaw.fst FinLaw.convAdd; rw [FinLaw.map_comp]; rfl
    have hJ2_snd : J2.snd = X := by
      unfold J2 FinLaw.snd; rw [FinLaw.map_comp]; exact FinLaw.prod_fst X Y
    have hI2 : mutInfo J2 = 0 := by
      unfold mutInfo; rw [hJ2_fst, hJ2_snd, hJ2_H, hHY]; ring
    have hind2 : J2 = (X.convAdd Y).prod X := by
      have := (mutInfo_eq_zero_iff J2).mp hI2
      rwa [hJ2_fst, hJ2_snd] at this
    have hpt2 : ∀ z x, 0 < X.p x → (X.convAdd Y).p z = Y.p (z - x) := by
      intro z x hx
      have h1 : J2.p (z, x) = X.p x * Y.p (z - x) := by
        unfold J2
        have := FinLaw.map_p_of_equiv (X.prod Y)
          { toFun := fun p : G × G => (p.1 + p.2, p.1)
            invFun := fun p : G × G => (p.2, p.1 - p.2)
            left_inv := fun p => by simp
            right_inv := fun p => by simp } (z, x)
        simpa [FinLaw.prod] using this
      have h2 : J2.p (z, x) = (X.convAdd Y).p z * X.p x := by
        rw [hind2]; rfl
      exact mul_right_cancel₀ (ne_of_gt hx) (by linarith)
    let H : AddSubgroup G :=
      { carrier := {h : G | ∀ x : G, X.p (x + h) = X.p x}
        zero_mem' := fun x => by simp
        add_mem' := fun {h₁ h₂} hh₁ hh₂ x => by rw [← add_assoc, hh₂, hh₁]
        neg_mem' := fun {h} hh x => by
          have := hh (x + -h)
          simpa [add_assoc] using this.symm }
    obtain ⟨a, ha⟩ := X.exists_pos
    obtain ⟨b, hb⟩ := Y.exists_pos
    have hY_mem : ∀ y, 0 < Y.p y → y - b ∈ H := by
      intro y hy x
      have h1 := hpt1 (x + y) y hy
      have h2 := hpt1 (x + y) b hb
      have hsub1 : x + y - y = x := by abel
      have hsub2 : x + y - b = x + (y - b) := by abel
      rw [hsub1] at h1
      rw [hsub2] at h2
      exact h2.symm.trans h1
    have hX_const : ∀ x, 0 < X.p x → X.p x = Y.p b ∧ x - a ∈ H := by
      intro x hx
      have h1 : X.p x = (X.convAdd Y).p (x + b) := by
        have := hpt1 (x + b) b hb
        simpa using this.symm
      have h2 : (X.convAdd Y).p (x + b) = Y.p (b + (x - a)) := by
        have := hpt2 (x + b) a ha
        have hsub : x + b - a = b + (x - a) := by abel
        rwa [hsub] at this
      have hYpos : 0 < Y.p (b + (x - a)) := by rw [← h2, ← h1]; exact hx
      have hmem : x - a ∈ H := by
        have := hY_mem (b + (x - a)) hYpos
        simpa [add_sub_cancel_left] using this
      have hXa : X.p a = Y.p b := by
        have ha1 := hpt1 (a + b) b hb
        have ha2 := hpt2 (a + b) a ha
        simp only [add_sub_cancel_right, add_sub_cancel_left] at ha1 ha2
        exact ha1.symm.trans ha2
      have hXx : X.p x = X.p a := by
        have := hmem a
        simpa [add_sub_cancel] using this
      exact ⟨hXx.trans hXa, hmem⟩
    have hH_X : ∀ x, x - a ∈ H ↔ 0 < X.p x := by
      intro x
      constructor
      · intro hx
        have := hx a
        have hsub : a + (x - a) = x := by abel
        rw [hsub] at this
        rw [this]; exact ha
      · intro hx; exact (hX_const x hx).2
    have hH_Y : ∀ y, y - b ∈ H ↔ 0 < Y.p y := by
      intro y
      constructor
      · intro hy
        have hposX : 0 < X.p (a + (y - b)) := by
          rw [← hH_X]; simpa using hy
        have h1 := hpt1 (a + y) b hb
        have h2 := hpt2 (a + y) a ha
        have hsub1 : a + y - b = a + (y - b) := by abel
        have hsub2 : a + y - a = y := by abel
        rw [hsub1] at h1; rw [hsub2] at h2
        rw [← h2, h1]; exact hposX
      · intro hy; exact hY_mem y hy
    classical
    let S : Finset G := subgroupFinset H
    have hYb_eq : Y.p b = (S.card : ℝ)⁻¹ := by
      have hsumX : ∑ x, X.p x = S.card * Y.p b := by
        calc
          ∑ x, X.p x = ∑ x ∈ Finset.univ.filter (fun x => x - a ∈ H), X.p x := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) (fun x _ hx => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rcases eq_or_lt_of_le (X.nonneg x) with h0 | hpos
            · exact h0.symm
            · exact absurd ((hH_X x).mpr hpos) hx
          _ = ∑ x ∈ Finset.univ.filter (fun x => x - a ∈ H), Y.p b := by
            refine Finset.sum_congr rfl (fun x hx => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact (hX_const x ((hH_X x).mp hx)).1
          _ = (Finset.univ.filter (fun x => x - a ∈ H)).card * Y.p b := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ = S.card * Y.p b := by
            congr 1
            have hcard_eq : (Finset.univ.filter (fun x => x - a ∈ H)).card = S.card :=
              Finset.card_bij (fun x _ => x - a)
                (fun x hx => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                  exact (mem_subgroupFinset H (x - a)).mpr hx)
                (fun x₁ _ x₂ _ h => sub_left_inj.mp h)
                (fun h hh => ⟨h + a, by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  simpa using (mem_subgroupFinset H h).mp hh, by abel⟩)
            exact_mod_cast hcard_eq
      rw [X.sum_eq_one] at hsumX
      exact eq_inv_of_mul_eq_one_right hsumX.symm
    refine ⟨H, a, b, ?_, ?_⟩
    · ext x
      rw [FinLaw.translate_p]
      unfold FinLaw.uniformSubgroup
      rw [FinLaw.uniform_p]
      by_cases hx : x - a ∈ H
      · have hxS : x - a ∈ subgroupFinset H := (mem_subgroupFinset H _).mpr hx
        simp only [hxS, ↓reduceIte]
        have hpos := (hH_X x).mp hx
        rw [(hX_const x hpos).1, hYb_eq]
      · have hxS : x - a ∉ subgroupFinset H := fun h => hx ((mem_subgroupFinset H _).mp h)
        simp only [hxS, ↓reduceIte]
        rcases eq_or_lt_of_le (X.nonneg x) with h0 | hpos
        · exact h0.symm
        · exact absurd ((hH_X x).mpr hpos) hx
    · ext y
      rw [FinLaw.translate_p]
      unfold FinLaw.uniformSubgroup
      rw [FinLaw.uniform_p]
      by_cases hy : y - b ∈ H
      · have hyS : y - b ∈ subgroupFinset H := (mem_subgroupFinset H _).mpr hy
        simp only [hyS, ↓reduceIte]
        have h1 := hpt1 (a + y) b hb
        have h2 := hpt2 (a + y) a ha
        have hsub1 : a + y - b = a + (y - b) := by abel
        have hsub2 : a + y - a = y := by abel
        rw [hsub1] at h1; rw [hsub2] at h2
        have hposX : 0 < X.p (a + (y - b)) := by rw [← hH_X]; simpa using hy
        rw [← h2, h1, (hX_const _ hposX).1, hYb_eq]
      · have hyS : y - b ∉ subgroupFinset H := fun h => hy ((mem_subgroupFinset H _).mp h)
        simp only [hyS, ↓reduceIte]
        rcases eq_or_lt_of_le (Y.nonneg y) with h0 | hpos
        · exact h0.symm
        · exact absurd ((hH_Y y).mpr hpos) hy
  · rintro ⟨H, a, b, rfl, rfl⟩
    have hconv : ((FinLaw.uniformSubgroup H).translate a).convAdd
        ((FinLaw.uniformSubgroup H).translate b) =
        (FinLaw.uniformSubgroup H).translate (a + b) := by
      classical
      ext z
      rw [FinLaw.convAdd_p, FinLaw.translate_p]
      simp_rw [FinLaw.translate_p]
      unfold FinLaw.uniformSubgroup
      simp_rw [FinLaw.uniform_p]
      set S := subgroupFinset H
      have hScard : (0 : ℝ) < S.card := Nat.cast_pos.mpr (subgroupFinset_nonempty H).card_pos
      by_cases hz : z - (a + b) ∈ H
      · have hzS : z - (a + b) ∈ S := (mem_subgroupFinset H _).mpr hz
        simp only [hzS, ↓reduceIte]
        have hfilt : ∀ y : G, (if z - y - a ∈ S then (S.card : ℝ)⁻¹ else 0) *
            (if y - b ∈ S then (S.card : ℝ)⁻¹ else 0) =
            if y - b ∈ H then ((S.card : ℝ)⁻¹ * (S.card : ℝ)⁻¹) else 0 := by
          intro y
          by_cases hy : y - b ∈ H
          · have hyS : y - b ∈ S := (mem_subgroupFinset H _).mpr hy
            have h1 : z - y - a ∈ H := by
              have : z - y - a = (z - (a + b)) - (y - b) := by abel
              rw [this]; exact H.sub_mem hz hy
            have h1S : z - y - a ∈ S := (mem_subgroupFinset H _).mpr h1
            simp [hy, hyS, h1S]
          · have hyS : y - b ∉ S := fun h => hy ((mem_subgroupFinset H _).mp h)
            simp [hy, hyS]
        simp_rw [hfilt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hcard_eq : (Finset.univ.filter (fun y : G => y - b ∈ H)).card = S.card :=
          Finset.card_bij (fun y _ => y - b)
            (fun y hy => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              exact (mem_subgroupFinset H _).mpr hy)
            (fun y₁ _ y₂ _ h => sub_left_inj.mp h)
            (fun h hh => ⟨h + b, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simpa using (mem_subgroupFinset H _).mp hh, by abel⟩)
        rw [hcard_eq]
        field_simp [ne_of_gt hScard]
      · have hzS : z - (a + b) ∉ S := fun h => hz ((mem_subgroupFinset H _).mp h)
        simp only [hzS, ↓reduceIte]
        refine Finset.sum_eq_zero (fun y _ => ?_)
        by_cases hy : y - b ∈ H
        · have h1 : z - y - a ∉ H := by
            intro h1
            have : z - (a + b) = (z - y - a) + (y - b) := by abel
            exact hz (this ▸ H.add_mem h1 hy)
          have h1S : z - y - a ∉ S := fun h => h1 ((mem_subgroupFinset H _).mp h)
          simp [h1S]
        · have hyS : y - b ∉ S := fun h => hy ((mem_subgroupFinset H _).mp h)
          simp [hyS]
    rw [hconv, shannonH_translate, shannonH_translate, shannonH_translate]
    ring

end GroupEntropy

end InfoTheory

end PFRShear
