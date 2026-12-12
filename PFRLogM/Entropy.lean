module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PFRLogM

open scoped BigOperators

/-- Discrete probability distribution on a finite type. -/
structure Dist (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ x, 0 ≤ p x
  sum_eq_one : ∑ x : α, p x = 1

namespace Dist

variable {α β γ δ ι : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Fintype ι]

@[ext]
theorem ext {X Y : Dist α} (h : ∀ x, X.p x = Y.p x) : X = Y := by
  cases X
  cases Y
  simp only [mk.injEq]
  funext x
  exact h x

theorem p_le_one (X : Dist α) (x : α) : X.p x ≤ 1 := by
  have h := Finset.single_le_sum (fun y _ => X.nonneg y) (Finset.mem_univ x)
  linarith [X.sum_eq_one]

theorem exists_pos (X : Dist α) : ∃ x : α, 0 < X.p x := by
  by_contra h
  push Not at h
  have h0 : ∑ x : α, X.p x = 0 :=
    Finset.sum_eq_zero (fun x _ => le_antisymm (h x) (X.nonneg x))
  linarith [X.sum_eq_one]

theorem nonempty (X : Dist α) : Nonempty α :=
  let ⟨x, _⟩ := X.exists_pos
  ⟨x⟩

/-- Support of a discrete probability distribution. -/
noncomputable def supp (X : Dist α) : Finset α :=
  open Classical in
  Finset.univ.filter (fun x => 0 < X.p x)

theorem mem_supp_iff {X : Dist α} {x : α} : x ∈ X.supp ↔ 0 < X.p x := by
  unfold supp
  simp

theorem p_eq_zero_of_not_mem_supp {X : Dist α} {x : α} (hx : x ∉ X.supp) : X.p x = 0 := by
  rw [mem_supp_iff] at hx
  exact le_antisymm (not_lt.mp hx) (X.nonneg x)

theorem supp_nonempty (X : Dist α) : X.supp.Nonempty := by
  obtain ⟨x, hx⟩ := X.exists_pos
  exact ⟨x, mem_supp_iff.mpr hx⟩

/-- Point mass (Dirac) distribution at `x`. -/
noncomputable def dirac (x : α) : Dist α :=
  open Classical in
  { p := fun y => if y = x then 1 else 0
    nonneg := fun y => by split_ifs <;> norm_num
    sum_eq_one := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx }

theorem dirac_p (x y : α) :
    (dirac x).p y = (open Classical in if y = x then 1 else 0) := rfl

/-- Uniform distribution on a nonempty finite subset. -/
noncomputable def uniform (S : Finset α) (hS : S.Nonempty) : Dist α :=
  open Classical in
  { p := fun x => if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0
    nonneg := fun x => by
      split_ifs
      · positivity
      · norm_num
    sum_eq_one := by
      have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
      simp [Finset.univ_inter, hcard] }

theorem uniform_p (S : Finset α) (hS : S.Nonempty) (x : α) :
    (uniform S hS).p x = (open Classical in if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) := rfl

/-- Pushforward of a distribution along a function. -/
noncomputable def map (X : Dist α) (f : α → β) : Dist β :=
  open Classical in
  { p := fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), X.p x
    nonneg := fun y => Finset.sum_nonneg (fun x _ => X.nonneg x)
    sum_eq_one := by
      classical
      have h := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset β)) (g := f) (f := X.p)
        (fun _ _ => Finset.mem_univ _)
      exact h.trans X.sum_eq_one }

theorem map_p (X : Dist α) (f : α → β) (y : β) :
    (X.map f).p y = (open Classical in ∑ x ∈ Finset.univ.filter (fun x => f x = y), X.p x) := rfl

theorem sum_map (X : Dist α) (f : α → β) (g : β → ℝ) :
    ∑ y : β, (X.map f).p y * g y = ∑ x : α, X.p x * g (f x) := by
  classical
  simp only [map_p, Finset.sum_mul]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  refine Finset.sum_congr rfl (fun x hx => ?_)
  rw [(Finset.mem_filter.mp hx).2]

theorem map_id (X : Dist α) : X.map id = X := by
  classical
  ext x
  rw [map_p]
  rw [Finset.sum_eq_single x]
  · intro y hy hne
    exact absurd (Finset.mem_filter.mp hy).2 hne
  · intro hmem
    simp at hmem

theorem map_comp (X : Dist α) (f : α → β) (g : β → γ) :
    (X.map f).map g = X.map (g ∘ f) := by
  classical
  ext z
  simp only [map_p]
  have h1 : ∀ y : β, ∑ x ∈ Finset.univ.filter (fun x => f x = y), X.p x =
      ∑ x : α, if f x = y then X.p x else 0 := fun y => by simp [Finset.sum_filter]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x : α, ∑ y ∈ Finset.univ.filter (fun y => g y = z), (if f x = y then X.p x else 0) =
      if g (f x) = z then X.p x else 0 := by
    intro x
    by_cases hgx : g (f x) = z
    · rw [ite_eq_left hgx]
      rw [Finset.sum_eq_single (f x)]
      · simp
      · intro y _ hy
        simp [Ne.symm hy]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩)
    · rw [ite_eq_right hgx]
      refine Finset.sum_eq_zero (fun y hy => ?_)
      have hgy : g y = z := (Finset.mem_filter.mp hy).2
      have hne : f x ≠ y := fun heq => hgx (heq ▸ hgy)
      simp [hne]
  simp_rw [h2]
  simp [Finset.sum_filter]

theorem map_congr_on_supp {X : Dist α} {f g : α → β} (h : ∀ x, 0 < X.p x → f x = g x) :
    X.map f = X.map g := by
  classical
  ext y
  simp only [map_p, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : 0 < X.p x
  · rw [h x hx]
  · have hx0 : X.p x = 0 := le_antisymm (not_lt.mp hx) (X.nonneg x)
    simp [hx0]

theorem map_p_equiv (X : Dist α) (e : α ≃ β) (y : β) :
    (X.map e).p y = X.p (e.symm y) := by
  classical
  simp only [map_p]
  rw [Finset.sum_eq_single (e.symm y)]
  · intro x hx hne
    exfalso
    apply hne
    have hxy : e x = y := (Finset.mem_filter.mp hx).2
    exact e.injective (hxy.trans (e.apply_symm_apply y).symm)
  · intro hmem
    exfalso
    exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.apply_symm_apply y⟩)

theorem map_p_injective (X : Dist α) {f : α → β} (hf : Function.Injective f) (x : α) :
    (X.map f).p (f x) = X.p x := by
  classical
  simp only [map_p]
  rw [Finset.sum_eq_single x]
  · intro x' hx' hne
    exact absurd (hf (Finset.mem_filter.mp hx').2) hne
  · intro hmem
    simp at hmem

theorem map_p_injective_eq_zero (X : Dist α) {f : α → β} {y : β} (hy : ∀ x, f x ≠ y) :
    (X.map f).p y = 0 := by
  classical
  simp only [map_p]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  exact absurd (Finset.mem_filter.mp hx).2 (hy x)

theorem map_dirac (x : α) (f : α → β) : (dirac x).map f = dirac (f x) := by
  classical
  ext y
  simp only [map_p, dirac_p, Finset.sum_filter]
  by_cases hy : y = f x
  · subst hy
    rw [ite_eq_left rfl, Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [hz]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero (fun z _ => ?_)
    split_ifs with h1 h2
    · subst h2; exact absurd h1.symm hy
    · rfl
    · rfl

/-- Independent product of two distributions. -/
def prod (X : Dist α) (Y : Dist β) : Dist (α × β) where
  p := fun ab => X.p ab.1 * Y.p ab.2
  nonneg := fun ab => mul_nonneg (X.nonneg ab.1) (Y.nonneg ab.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Y.sum_eq_one, mul_one]
    exact X.sum_eq_one

theorem prod_p (X : Dist α) (Y : Dist β) (a : α) (b : β) :
    (X.prod Y).p (a, b) = X.p a * Y.p b := rfl

theorem prod_map (X : Dist α) (Y : Dist β) (f : α → γ) (g : β → δ) :
    (X.prod Y).map (fun p => (f p.1, g p.2)) = (X.map f).prod (Y.map g) := by
  classical
  ext ⟨c, d⟩
  simp only [map_p, prod_p, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases ha : f a = c <;> by_cases hb : g b = d <;> simp [ha, hb]

/-- Independent product of an indexed family of distributions. -/
def pi {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → Type*} [∀ i, Fintype (F i)]
    (X : ∀ i, Dist (F i)) : Dist (∀ i, F i) where
  p := fun f => ∏ i : κ, (X i).p (f i)
  nonneg := fun f => Finset.prod_nonneg (fun i _ => (X i).nonneg (f i))
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i x => (X i).p x)]
    exact Finset.prod_eq_one (fun i _ => (X i).sum_eq_one)

theorem pi_p {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → Type*} [∀ i, Fintype (F i)]
    (X : ∀ i, Dist (F i)) (f : ∀ i, F i) :
    (Dist.pi X).p f = ∏ i : κ, (X i).p (f i) := rfl

theorem pi_map_eval {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → Type*} [∀ i, Fintype (F i)]
    (X : ∀ i, Dist (F i)) (i₀ : κ) :
    (Dist.pi X).map (fun f => f i₀) = X i₀ := by
  classical
  ext a
  simp only [map_p, pi_p, Finset.sum_filter]
  let g : ∀ i, F i → ℝ := fun i x =>
    if h : i = i₀ then (if x = h ▸ a then (X i).p x else 0) else (X i).p x
  have hrew : ∀ f : ∀ i, F i, (if f i₀ = a then ∏ i : κ, (X i).p (f i) else 0) =
      ∏ i : κ, g i (f i) := by
    intro f
    by_cases hfa : f i₀ = a
    · rw [ite_eq_left hfa]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hi : i = i₀
      · subst hi; simp [g, hfa]
      · simp [g, hi]
    · rw [ite_eq_right hfa]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      simp [g, hfa]
  simp_rw [hrew]
  rw [← Fintype.prod_sum g]
  rw [Finset.prod_eq_single i₀]
  · simp [g]
  · intro i _ hi
    simp only [g, dite_eq_right hi]
    exact (X i).sum_eq_one
  · intro hi
    exact absurd (Finset.mem_univ i₀) hi

theorem pi_map_equiv {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (e : κ₂ ≃ κ₁) (X : κ₁ → Dist α) :
    (Dist.pi X).map (fun f i => f (e i)) = Dist.pi (fun i => X (e i)) := by
  classical
  let eqv : (κ₁ → α) ≃ (κ₂ → α) :=
    { toFun := fun f i => f (e i)
      invFun := fun g j => g (e.symm j)
      left_inv := fun f => by funext j; simp
      right_inv := fun g => by funext i; simp }
  ext g
  change ((Dist.pi X).map eqv).p g = (Dist.pi (fun i => X (e i))).p g
  rw [map_p_equiv]
  simp only [pi_p]
  exact (Equiv.prod_comp e (fun j => (X j).p (g (e.symm j)))).symm.trans
    (Finset.prod_congr rfl (fun i _ => by simp))

/-- Splitting an indexed independent product along a decidable predicate on indices. -/
theorem pi_map_split {κ : Type*} [Fintype κ] [DecidableEq κ] (P : κ → Prop) [DecidablePred P]
    (X : κ → Dist α) :
    (Dist.pi X).map (fun f => ((fun i : {i : κ // P i} => f i.1), (fun i : {i : κ // ¬ P i} => f i.1))) =
      (Dist.pi (fun i : {i : κ // P i} => X i.1)).prod
        (Dist.pi (fun i : {i : κ // ¬ P i} => X i.1)) := by
  classical
  let eqv : (κ → α) ≃ ({i : κ // P i} → α) × ({i : κ // ¬ P i} → α) :=
    { toFun := fun f => (fun i => f i.1, fun i => f i.1)
      invFun := fun g i => if h : P i then g.1 ⟨i, h⟩ else g.2 ⟨i, h⟩
      left_inv := fun f => by funext i; by_cases h : P i <;> simp [h]
      right_inv := fun ⟨g₁, g₂⟩ => by
        ext ⟨i, hi⟩
        · simp [hi]
        · simp [hi] }
  ext ⟨g₁, g₂⟩
  change ((Dist.pi X).map eqv).p (g₁, g₂) = _
  rw [map_p_equiv]
  simp only [prod_p, pi_p, eqv, Equiv.coe_fn_symm_mk]
  rw [← Fintype.prod_subtype_mul_prod_subtype P (fun i => (X i).p (if h : P i then g₁ ⟨i, h⟩ else g₂ ⟨i, h⟩))]
  congr 1
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [i.2]
  · refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [i.2]

/-- First marginal of a joint distribution. -/
def fst (μ : Dist (α × β)) : Dist α where
  p := fun a => ∑ b : β, μ.p (a, b)
  nonneg := fun a => Finset.sum_nonneg (fun b _ => μ.nonneg (a, b))
  sum_eq_one := by
    rw [← Fintype.sum_prod_type]
    exact μ.sum_eq_one

/-- Second marginal of a joint distribution. -/
def snd (μ : Dist (α × β)) : Dist β where
  p := fun b => ∑ a : α, μ.p (a, b)
  nonneg := fun b => Finset.sum_nonneg (fun a _ => μ.nonneg (a, b))
  sum_eq_one := by
    rw [← Fintype.sum_prod_type_right]
    exact μ.sum_eq_one

/-- Swapped joint distribution. -/
def swap (μ : Dist (α × β)) : Dist (β × α) where
  p := fun ba => μ.p (ba.2, ba.1)
  nonneg := fun ba => μ.nonneg (ba.2, ba.1)
  sum_eq_one := by
    rw [Fintype.sum_prod_type, ← Fintype.sum_prod_type_right]
    exact μ.sum_eq_one

theorem fst_p (μ : Dist (α × β)) (a : α) : μ.fst.p a = ∑ b : β, μ.p (a, b) := rfl
theorem snd_p (μ : Dist (α × β)) (b : β) : μ.snd.p b = ∑ a : α, μ.p (a, b) := rfl
theorem swap_p (μ : Dist (α × β)) (b : β) (a : α) : μ.swap.p (b, a) = μ.p (a, b) := rfl

@[simp] theorem swap_swap (μ : Dist (α × β)) : μ.swap.swap = μ := by ext ⟨a, b⟩; rfl
@[simp] theorem swap_fst (μ : Dist (α × β)) : μ.swap.fst = μ.snd := by ext b; rfl
@[simp] theorem swap_snd (μ : Dist (α × β)) : μ.swap.snd = μ.fst := by ext a; rfl

theorem map_fst_eq_fst (μ : Dist (α × β)) : μ.map Prod.fst = μ.fst := by
  classical
  ext a
  simp only [map_p, fst_p, Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'
    exact Finset.sum_eq_zero (fun b _ => ite_eq_right ha')
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem map_snd_eq_snd (μ : Dist (α × β)) : μ.map Prod.snd = μ.snd := by
  classical
  ext b
  simp only [map_p, snd_p, Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'
    exact Finset.sum_eq_zero (fun a _ => ite_eq_right hb')
  · intro hb
    exact absurd (Finset.mem_univ b) hb

theorem map_swap_eq_swap (μ : Dist (α × β)) : μ.map Prod.swap = μ.swap := by
  ext ⟨b, a⟩
  exact map_p_equiv μ (Equiv.prodComm α β) (b, a)

@[simp] theorem prod_fst (X : Dist α) (Y : Dist β) : (X.prod Y).fst = X := by
  ext a
  simp [fst_p, prod_p, ← Finset.mul_sum, Y.sum_eq_one]

@[simp] theorem prod_snd (X : Dist α) (Y : Dist β) : (X.prod Y).snd = Y := by
  ext b
  simp [snd_p, prod_p, ← Finset.sum_mul, X.sum_eq_one]

theorem prod_swap (X : Dist α) (Y : Dist β) : (X.prod Y).swap = Y.prod X := by
  ext ⟨b, a⟩
  simp [swap_p, prod_p, mul_comm]

theorem p_le_fst (μ : Dist (α × β)) (a : α) (b : β) : μ.p (a, b) ≤ μ.fst.p a :=
  Finset.single_le_sum (fun b' _ => μ.nonneg (a, b')) (Finset.mem_univ b)

theorem p_le_snd (μ : Dist (α × β)) (a : α) (b : β) : μ.p (a, b) ≤ μ.snd.p b :=
  Finset.single_le_sum (fun a' _ => μ.nonneg (a', b)) (Finset.mem_univ a)

theorem p_eq_zero_of_snd_eq_zero {μ : Dist (α × β)} {a : α} {b : β}
    (hb : μ.snd.p b = 0) : μ.p (a, b) = 0 :=
  le_antisymm (hb ▸ μ.p_le_snd a b) (μ.nonneg (a, b))

theorem p_eq_zero_of_fst_eq_zero {μ : Dist (α × β)} {a : α} {b : β}
    (ha : μ.fst.p a = 0) : μ.p (a, b) = 0 :=
  le_antisymm (ha ▸ μ.p_le_fst a b) (μ.nonneg (a, b))

/-- Conditional distribution of the first coordinate given the second coordinate `b`.
Falls back to `μ.fst` on zero-probability fibres so no `Inhabited` instance is needed. -/
noncomputable def condFst (μ : Dist (α × β)) (b : β) : Dist α :=
  open Classical in
  if h : 0 < μ.snd.p b then
    { p := fun a => μ.p (a, b) / μ.snd.p b
      nonneg := fun a => div_nonneg (μ.nonneg (a, b)) h.le
      sum_eq_one := by
        rw [← Finset.sum_div]
        exact div_self h.ne' }
  else μ.fst

theorem condFst_p_of_pos {μ : Dist (α × β)} {b : β} (hb : 0 < μ.snd.p b) (a : α) :
    (μ.condFst b).p a = μ.p (a, b) / μ.snd.p b := by
  unfold condFst
  simp [hb]

theorem mul_condFst_p (μ : Dist (α × β)) (a : α) (b : β) :
    μ.snd.p b * (μ.condFst b).p a = μ.p (a, b) := by
  by_cases hb : 0 < μ.snd.p b
  · rw [condFst_p_of_pos hb, mul_div_cancel₀ _ hb.ne']
  · have hb0 : μ.snd.p b = 0 := le_antisymm (not_lt.mp hb) (μ.snd.nonneg b)
    rw [hb0, zero_mul, p_eq_zero_of_snd_eq_zero hb0]

theorem sum_condFst_p (μ : Dist (α × β)) (a : α) :
    ∑ b : β, μ.snd.p b * (μ.condFst b).p a = μ.fst.p a := by
  simp_rw [mul_condFst_p]
  rfl

theorem condFst_prod (X : Dist α) (Y : Dist β) (b : β) :
    (X.prod Y).condFst b = X := by
  ext a
  by_cases hb : 0 < (X.prod Y).snd.p b
  · rw [condFst_p_of_pos hb, prod_snd, prod_p]
    rw [prod_snd] at hb
    exact mul_div_cancel_right₀ (X.p a) hb.ne'
  · unfold condFst
    rw [dite_eq_right hb, prod_fst]

theorem condFst_map_left (μ : Dist (α × β)) (f : α → γ) (b : β) :
    (μ.map (fun p => (f p.1, p.2))).condFst b = (μ.condFst b).map f := by
  classical
  have hsnd : (μ.map (fun p => (f p.1, p.2))).snd = μ.snd := by
    rw [← map_snd_eq_snd, map_comp]
    exact map_snd_eq_snd μ
  have hfst : (μ.map (fun p => (f p.1, p.2))).fst = μ.fst.map f := by
    rw [← map_fst_eq_fst, map_comp, ← map_fst_eq_fst, map_comp]
    rfl
  ext c
  by_cases hb : 0 < μ.snd.p b
  · have hb' : 0 < (μ.map (fun p => (f p.1, p.2))).snd.p b := by rwa [hsnd]
    rw [condFst_p_of_pos hb', hsnd, map_p, map_p, Finset.sum_div]
    simp_rw [condFst_p_of_pos hb]
    simp only [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single b]
    · by_cases hfa : f a = c
      · simp [hfa]
      · simp [hfa]
    · intro b' _ hb'
      simp [hb']
    · intro hmem
      exact absurd (Finset.mem_univ b) hmem
  · unfold condFst
    rw [dite_eq_right (by rwa [hsnd]), dite_eq_right hb, hfst]

theorem condFst_map_equiv_right (μ : Dist (α × β)) (e : β ≃ γ) (b : β) :
    (μ.map (fun p => (p.1, e p.2))).condFst (e b) = μ.condFst b := by
  classical
  let eqv : α × β ≃ α × γ := Equiv.prodCongr (Equiv.refl α) e
  have hmap : μ.map (fun p => (p.1, e p.2)) = μ.map eqv := rfl
  have hsnd : (μ.map eqv).snd.p (e b) = μ.snd.p b := by
    simp only [snd_p]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [map_p_equiv]
    simp [eqv]
  have hfst : (μ.map eqv).fst = μ.fst := by
    rw [← map_fst_eq_fst, map_comp]
    exact map_fst_eq_fst μ
  ext a
  rw [hmap]
  by_cases hb : 0 < μ.snd.p b
  · have hb' : 0 < (μ.map eqv).snd.p (e b) := by rwa [hsnd]
    rw [condFst_p_of_pos hb', condFst_p_of_pos hb, hsnd, map_p_equiv]
    simp [eqv]
  · unfold condFst
    rw [dite_eq_right (by rwa [hsnd]), dite_eq_right hb, hfst]

/-- Mixture of distributions weighted by `w`. -/
def mix (w : Dist ι) (P : ι → Dist α) : Dist α where
  p := fun a => ∑ i : ι, w.p i * (P i).p a
  nonneg := fun a => Finset.sum_nonneg (fun i _ => mul_nonneg (w.nonneg i) ((P i).nonneg a))
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, fun i => (P i).sum_eq_one, mul_one]
    exact w.sum_eq_one

theorem mix_p (w : Dist ι) (P : ι → Dist α) (a : α) :
    (mix w P).p a = ∑ i : ι, w.p i * (P i).p a := rfl

theorem mix_map (w : Dist ι) (P : ι → Dist α) (f : α → β) :
    (mix w P).map f = mix w (fun i => (P i).map f) := by
  classical
  ext b
  simp only [map_p, mix_p, Finset.mul_sum]
  exact Finset.sum_comm

/-- Joint distribution constructed from a marginal `w` on `ι` and conditional laws `P i` on `α`. -/
def jointOfCond (w : Dist ι) (P : ι → Dist α) : Dist (α × ι) where
  p := fun ai => w.p ai.2 * (P ai.2).p ai.1
  nonneg := fun ai => mul_nonneg (w.nonneg ai.2) ((P ai.2).nonneg ai.1)
  sum_eq_one := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.mul_sum, fun i => (P i).sum_eq_one, mul_one]
    exact w.sum_eq_one

@[simp] theorem jointOfCond_fst (w : Dist ι) (P : ι → Dist α) :
    (jointOfCond w P).fst = mix w P := by
  ext a; rfl

@[simp] theorem jointOfCond_snd (w : Dist ι) (P : ι → Dist α) :
    (jointOfCond w P).snd = w := by
  ext i
  simp [snd_p, jointOfCond, ← Finset.mul_sum, (P i).sum_eq_one]

theorem jointOfCond_condFst_of_pos (w : Dist ι) (P : ι → Dist α) {i : ι} (hi : 0 < w.p i) :
    (jointOfCond w P).condFst i = P i := by
  ext a
  have hi' : 0 < (jointOfCond w P).snd.p i := by simpa using hi
  rw [condFst_p_of_pos hi', jointOfCond_snd]
  exact mul_div_cancel_left₀ ((P i).p a) hi.ne'

/-- Conditionally independent coupling `((A₁, A₂), Z)` of two copies of `(A | Z)`. -/
noncomputable def condIndepCopy (μ : Dist (α × β)) : Dist ((α × α) × β) where
  p := fun aaz => μ.snd.p aaz.2 * (μ.condFst aaz.2).p aaz.1.1 * (μ.condFst aaz.2).p aaz.1.2
  nonneg := fun aaz =>
    mul_nonneg (mul_nonneg (μ.snd.nonneg aaz.2) ((μ.condFst aaz.2).nonneg aaz.1.1))
      ((μ.condFst aaz.2).nonneg aaz.1.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type_right]
    have hinner : ∀ b : β, ∑ a₁a₂ : α × α,
        μ.snd.p b * (μ.condFst b).p a₁a₂.1 * (μ.condFst b).p a₁a₂.2 = μ.snd.p b := by
      intro b
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (μ.condFst b).sum_eq_one, mul_one, ← Finset.mul_sum,
        (μ.condFst b).sum_eq_one, mul_one]
    simp_rw [hinner]
    exact μ.snd.sum_eq_one

@[simp] theorem condIndepCopy_snd (μ : Dist (α × β)) : μ.condIndepCopy.snd = μ.snd := by
  ext b
  simp only [snd_p, condIndepCopy, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, (μ.condFst b).sum_eq_one, mul_one, ← Finset.mul_sum,
    (μ.condFst b).sum_eq_one, mul_one]

theorem condIndepCopy_condFst_of_pos (μ : Dist (α × β)) {b : β} (hb : 0 < μ.snd.p b) :
    μ.condIndepCopy.condFst b = (μ.condFst b).prod (μ.condFst b) := by
  ext ⟨a₁, a₂⟩
  have hb' : 0 < μ.condIndepCopy.snd.p b := by simpa using hb
  rw [condFst_p_of_pos hb', condIndepCopy_snd]
  simp only [condIndepCopy, prod_p, mul_assoc]
  exact mul_div_cancel_left₀ _ hb.ne'

theorem condIndepCopy_map_fst (μ : Dist (α × β)) :
    μ.condIndepCopy.map (fun p => (p.1.1, p.2)) = μ := by
  classical
  ext ⟨a, b⟩
  simp only [map_p, condIndepCopy, Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_comm, Finset.sum_eq_single a]
    · simp only [↓reduceIte, ← Finset.mul_sum, (μ.condFst b).sum_eq_one, mul_one, mul_condFst_p]
    · intro a' _ ha'
      exact Finset.sum_eq_zero (fun _ _ => by simp [ha'])
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro b' _ hb'
    exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hb']))
  · intro hb; exact absurd (Finset.mem_univ b) hb

theorem condIndepCopy_map_snd (μ : Dist (α × β)) :
    μ.condIndepCopy.map (fun p => (p.1.2, p.2)) = μ := by
  classical
  ext ⟨a, b⟩
  simp only [map_p, condIndepCopy, Finset.sum_filter, Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      have hcomm : ∀ a₁ : α, μ.snd.p b * (μ.condFst b).p a₁ * (μ.condFst b).p a =
          (μ.snd.p b * (μ.condFst b).p a) * (μ.condFst b).p a₁ := fun a₁ => by ring
      simp_rw [hcomm, ← Finset.mul_sum, (μ.condFst b).sum_eq_one, mul_one, mul_condFst_p]
    · intro a' _ ha'
      exact Finset.sum_eq_zero (fun _ _ => by simp [ha'])
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro b' _ hb'
    exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => by simp [hb']))
  · intro hb; exact absurd (Finset.mem_univ b) hb

end Dist

/-! ### Base-2 Logarithm, KL Divergence, and Shannon Entropy -/

private theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem logb2_eq (x : ℝ) : Real.logb 2 x = Real.log x / Real.log 2 := rfl

theorem logb2_zero : Real.logb 2 0 = 0 := by simp [Real.logb]

theorem logb2_one : Real.logb 2 1 = 0 := by simp [Real.logb]

theorem logb2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x * y) = Real.logb 2 x + Real.logb 2 y := by
  simp [Real.logb, Real.log_mul hx hy, add_div]

theorem logb2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.logb 2 (x / y) = Real.logb 2 x - Real.logb 2 y := by
  simp [Real.logb, Real.log_div hx hy, sub_div]

theorem logb2_le_logb2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log2_pos.le

theorem logb2_lt_logb2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.logb 2 x < Real.logb 2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log2_pos

theorem logb2_pow (x : ℝ) (n : ℕ) : Real.logb 2 (x ^ n) = (n : ℝ) * Real.logb 2 x := by
  simp [Real.logb, Real.log_pow, mul_div_assoc]

theorem logb2_two_pow (n : ℕ) : Real.logb 2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [logb2_pow, Real.logb, div_self log2_pos.ne', mul_one]

/-- Absolute continuity of discrete distributions (`supp P ⊆ supp Q`). -/
def AbsCont {α : Type*} [Fintype α] (P Q : Dist α) : Prop :=
  ∀ x : α, 0 < P.p x → 0 < Q.p x

/-- Base-2 Kullback-Leibler divergence (finite form, intended under `AbsCont P Q`). -/
noncomputable def DKL {α : Type*} [Fintype α] (P Q : Dist α) : ℝ :=
  ∑ x : α, P.p x * Real.logb 2 (P.p x / Q.p x)

theorem DKL_self {α : Type*} [Fintype α] (P : Dist α) : DKL P P = 0 := by
  unfold DKL
  refine Finset.sum_eq_zero (fun x _ => ?_)
  by_cases hx : P.p x = 0
  · simp [hx]
  · simp [div_self hx]

theorem DKL_nonneg {α : Type*} [Fintype α] {P Q : Dist α} (h : AbsCont P Q) :
    0 ≤ DKL P Q := by
  unfold DKL
  have hlog2 : 0 < Real.log 2 := log2_pos
  have hsum : ∑ x : α, P.p x * Real.log (P.p x / Q.p x) ≥ 0 := by
    have hterm : ∀ x : α, P.p x - Q.p x ≤ P.p x * Real.log (P.p x / Q.p x) := by
      intro x
      by_cases hpx : 0 < P.p x
      · have hqx : 0 < Q.p x := h x hpx
        have h1 := Real.log_le_sub_one_of_pos (div_pos hqx hpx)
        have h2 : P.p x * Real.log (Q.p x / P.p x) ≤ P.p x * (Q.p x / P.p x - 1) :=
          mul_le_mul_of_nonneg_left h1 hpx.le
        have h3 : P.p x * (Q.p x / P.p x - 1) = Q.p x - P.p x := by
          field_simp [hpx.ne']
        have h4 : Real.log (Q.p x / P.p x) = - Real.log (P.p x / Q.p x) := by
          rw [Real.log_div hqx.ne' hpx.ne', Real.log_div hpx.ne' hqx.ne']
          ring
        rw [h4, h3] at h2
        linarith
      · have hpx0 : P.p x = 0 := le_antisymm (not_lt.mp hpx) (P.nonneg x)
        have hqx : 0 ≤ Q.p x := Q.nonneg x
        simp [hpx0, hqx]
    calc (0 : ℝ) = ∑ x : α, (P.p x - Q.p x) := by
          rw [Finset.sum_sub_distrib, P.sum_eq_one, Q.sum_eq_one, sub_self]
      _ ≤ ∑ x : α, P.p x * Real.log (P.p x / Q.p x) :=
          Finset.sum_le_sum (fun x _ => hterm x)
  have hrew : ∑ x : α, P.p x * Real.logb 2 (P.p x / Q.p x) =
      (∑ x : α, P.p x * Real.log (P.p x / Q.p x)) / Real.log 2 := by
    simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  rw [hrew]
  exact div_nonneg hsum hlog2.le

theorem DKL_eq_zero_iff {α : Type*} [Fintype α] {P Q : Dist α} (h : AbsCont P Q) :
    DKL P Q = 0 ↔ P = Q := by
  constructor
  · intro h0
    have hlog2 : 0 < Real.log 2 := log2_pos
    have hsum0 : ∑ x : α, (P.p x * Real.log (P.p x / Q.p x) - (P.p x - Q.p x)) = 0 := by
      have hrew : ∑ x : α, P.p x * Real.logb 2 (P.p x / Q.p x) =
          (∑ x : α, P.p x * Real.log (P.p x / Q.p x)) / Real.log 2 := by
        simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
      unfold DKL at h0
      rw [hrew, div_eq_zero_iff] at h0
      have hl : ∑ x : α, P.p x * Real.log (P.p x / Q.p x) = 0 :=
        h0.resolve_right hlog2.ne'
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hl, P.sum_eq_one, Q.sum_eq_one]
      ring
    have hnonneg : ∀ x ∈ (Finset.univ : Finset α),
        0 ≤ P.p x * Real.log (P.p x / Q.p x) - (P.p x - Q.p x) := by
      intro x _
      by_cases hpx : 0 < P.p x
      · have hqx : 0 < Q.p x := h x hpx
        have h1 := Real.log_le_sub_one_of_pos (div_pos hqx hpx)
        have h2 := mul_le_mul_of_nonneg_left h1 hpx.le
        have h3 : P.p x * (Q.p x / P.p x - 1) = Q.p x - P.p x := by field_simp [hpx.ne']
        have h4 : Real.log (Q.p x / P.p x) = - Real.log (P.p x / Q.p x) := by
          rw [Real.log_div hqx.ne' hpx.ne', Real.log_div hpx.ne' hqx.ne']; ring
        rw [h4, h3] at h2
        linarith
      · have hpx0 : P.p x = 0 := le_antisymm (not_lt.mp hpx) (P.nonneg x)
        simp [hpx0, Q.nonneg x]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum0
    ext x
    have hx := hall x (Finset.mem_univ x)
    by_cases hpx : 0 < P.p x
    · have hqx : 0 < Q.p x := h x hpx
      by_contra hne
      have hratio_ne : Q.p x / P.p x ≠ 1 := by
        intro h1
        exact hne ((div_eq_one_iff_eq hpx.ne').mp h1).symm
      have hlt : Real.log (Q.p x / P.p x) < Q.p x / P.p x - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos hqx hpx) hratio_ne
      have h2 := mul_lt_mul_of_pos_left hlt hpx
      have h3 : P.p x * (Q.p x / P.p x - 1) = Q.p x - P.p x := by field_simp [hpx.ne']
      have h4 : Real.log (Q.p x / P.p x) = - Real.log (P.p x / Q.p x) := by
        rw [Real.log_div hqx.ne' hpx.ne', Real.log_div hpx.ne' hqx.ne']; ring
      rw [h4, h3] at h2
      linarith
    · have hpx0 : P.p x = 0 := le_antisymm (not_lt.mp hpx) (P.nonneg x)
      simp only [hpx0, zero_mul, zero_sub, sub_neg_eq_add, zero_add] at hx
      linarith
  · rintro rfl
    exact DKL_self P

/-- Joint convexity of KL divergence (log-sum inequality). -/
theorem DKL_mix_le {α ι : Type*} [Fintype α] [Fintype ι]
    (w : Dist ι) (P Q : ι → Dist α)
    (h : ∀ i, 0 < w.p i → AbsCont (P i) (Q i)) :
    AbsCont (Dist.mix w P) (Dist.mix w Q) ∧
      DKL (Dist.mix w P) (Dist.mix w Q) ≤ ∑ i : ι, w.p i * DKL (P i) (Q i) := by
  have hac : AbsCont (Dist.mix w P) (Dist.mix w Q) := by
    intro x hx
    simp only [Dist.mix_p] at hx ⊢
    by_contra hq
    have hq0 : ∑ i : ι, w.p i * (Q i).p x = 0 :=
      le_antisymm (not_lt.mp hq)
        (Finset.sum_nonneg (fun i _ => mul_nonneg (w.nonneg i) ((Q i).nonneg x)))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (w.nonneg i) ((Q i).nonneg x))).mp hq0
    have hp0 : ∑ i : ι, w.p i * (P i).p x = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hi := hall i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with hw | hqi
      · simp [hw]
      · by_cases hwi : 0 < w.p i
        · by_cases hpi : 0 < (P i).p x
          · exact absurd (h i hwi x hpi) (by linarith)
          · have hpi0 : (P i).p x = 0 := le_antisymm (not_lt.mp hpi) ((P i).nonneg x)
            simp [hpi0]
        · have hw0 : w.p i = 0 := le_antisymm (not_lt.mp hwi) (w.nonneg i)
          simp [hw0]
    linarith
  refine ⟨hac, ?_⟩
  unfold DKL
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun x _ => ?_)
  set A := (Dist.mix w P).p x
  set B := (Dist.mix w Q).p x
  by_cases hA : 0 < A
  · have hB : 0 < B := hac x hA
    have hterm : ∀ i : ι,
        w.p i * (P i).p x * Real.log (A / B) - (w.p i * (P i).p x * Real.log ((P i).p x / (Q i).p x))
          ≤ (A / B) * (w.p i * (Q i).p x) - w.p i * (P i).p x := by
      intro i
      by_cases hwi : 0 < w.p i
      · by_cases hpi : 0 < (P i).p x
        · have hqi : 0 < (Q i).p x := h i hwi x hpi
          have hu : 0 < ((Q i).p x * A) / ((P i).p x * B) := by positivity
          have hlog := Real.log_le_sub_one_of_pos hu
          have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hwi.le hpi.le)
          have hlog_eq : Real.log (((Q i).p x * A) / ((P i).p x * B)) =
              Real.log (A / B) - Real.log ((P i).p x / (Q i).p x) := by
            rw [Real.log_div (by positivity) (by positivity),
              Real.log_mul hqi.ne' hA.ne', Real.log_mul hpi.ne' hB.ne',
              Real.log_div hA.ne' hB.ne', Real.log_div hpi.ne' hqi.ne']
            ring
          have hrhs : w.p i * (P i).p x * (((Q i).p x * A) / ((P i).p x * B) - 1) =
              (A / B) * (w.p i * (Q i).p x) - w.p i * (P i).p x := by
            field_simp [hpi.ne', hB.ne']
          rw [hlog_eq, hrhs] at hmul
          linarith
        · have hpi0 : (P i).p x = 0 := le_antisymm (not_lt.mp hpi) ((P i).nonneg x)
          have hnn : 0 ≤ (A / B) * (w.p i * (Q i).p x) := by
            exact mul_nonneg (div_nonneg hA.le hB.le) (mul_nonneg hwi.le ((Q i).nonneg x))
          simp [hpi0, hnn]
      · have hw0 : w.p i = 0 := le_antisymm (not_lt.mp hwi) (w.nonneg i)
        simp [hw0]
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
    have hsumP : ∑ i : ι, w.p i * (P i).p x = A := rfl
    have hsumQ : ∑ i : ι, w.p i * (Q i).p x = B := rfl
    rw [hsumP, hsumQ, div_mul_cancel₀ A hB.ne', sub_self] at hsum
    have hlog2 : 0 < Real.log 2 := log2_pos
    have hdiv := div_le_div_of_nonneg_right (sub_nonpos.mp hsum) hlog2.le
    rw [Finset.sum_div] at hdiv
    have hrewL : A * Real.log (A / B) / Real.log 2 = A * Real.logb 2 (A / B) := by
      simp [Real.logb, mul_div_assoc]
    have hrewR : ∀ i : ι, w.p i * (P i).p x * Real.log ((P i).p x / (Q i).p x) / Real.log 2 =
        w.p i * ((P i).p x * Real.logb 2 ((P i).p x / (Q i).p x)) := fun i => by
      simp [Real.logb, mul_div_assoc, mul_assoc]
    rw [hrewL] at hdiv
    simp_rw [hrewR] at hdiv
    exact hdiv
  · have hA0 : A = 0 := le_antisymm (not_lt.mp hA) ((Dist.mix w P).nonneg x)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (w.nonneg i) ((P i).nonneg x))).mp hA0
    have hR0 : ∑ i : ι, w.p i * ((P i).p x * Real.logb 2 ((P i).p x / (Q i).p x)) = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hi := hall i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with hw | hp
      · simp [hw]
      · simp [hp]
    simp [hA0, hR0]

/-- Base-2 Shannon entropy of a discrete distribution. -/
noncomputable def H {α : Type*} [Fintype α] (X : Dist α) : ℝ :=
  - ∑ x : α, X.p x * Real.logb 2 (X.p x)

theorem H_eq_sum_negMulLog {α : Type*} [Fintype α] (X : Dist α) :
    H X = (∑ x : α, Real.negMulLog (X.p x)) / Real.log 2 := by
  unfold H
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Real.logb, Real.negMulLog]
  ring

theorem H_nonneg {α : Type*} [Fintype α] (X : Dist α) : 0 ≤ H X := by
  rw [H_eq_sum_negMulLog]
  refine div_nonneg (Finset.sum_nonneg (fun x _ => ?_)) log2_pos.le
  exact Real.negMulLog_nonneg (X.nonneg x) (X.p_le_one x)

theorem H_dirac {α : Type*} [Fintype α] (x : α) : H (Dist.dirac x) = 0 := by
  classical
  rw [H_eq_sum_negMulLog]
  have h0 : ∑ y : α, Real.negMulLog ((Dist.dirac x).p y) = 0 := by
    refine Finset.sum_eq_zero (fun y _ => ?_)
    rw [Dist.dirac_p]
    split_ifs <;> simp
  simp [h0]

theorem H_uniform {α : Type*} [Fintype α] (S : Finset α) (hS : S.Nonempty) :
    H (Dist.uniform S hS) = Real.logb 2 (S.card : ℝ) := by
  classical
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  unfold H
  simp only [Dist.uniform_p]
  have hterm : ∀ x : α,
      (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) *
        Real.logb 2 (if x ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) =
      if x ∈ S then - (Real.logb 2 (S.card : ℝ) / (S.card : ℝ)) else 0 := by
    intro x
    split_ifs with hx
    · rw [logb2_div one_ne_zero hcard, logb2_one, zero_sub]
      ring
    · simp
  simp_rw [hterm]
  simp only [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  field_simp [hcard]

theorem H_le_log_supp {α : Type*} [Fintype α] (X : Dist α) {S : Finset α}
    (hS : S.Nonempty) (hsupp : ∀ x, 0 < X.p x → x ∈ S) :
    H X ≤ Real.logb 2 (S.card : ℝ) := by
  classical
  have hac : AbsCont X (Dist.uniform S hS) := by
    intro x hx
    rw [Dist.uniform_p, ite_eq_left (hsupp x hx)]
    have hpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    positivity
  have hkl := DKL_nonneg hac
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hS).ne'
  have heq : DKL X (Dist.uniform S hS) = Real.logb 2 (S.card : ℝ) - H X := by
    unfold DKL H
    have hterm : ∀ x : α,
        X.p x * Real.logb 2 (X.p x / (Dist.uniform S hS).p x) =
          X.p x * Real.logb 2 (X.p x) + X.p x * Real.logb 2 (S.card : ℝ) := by
      intro x
      by_cases hx : 0 < X.p x
      · rw [Dist.uniform_p, ite_eq_left (hsupp x hx), div_div_eq_mul_div, div_one,
          logb2_mul hx.ne' hcard, mul_add]
      · have hx0 : X.p x = 0 := le_antisymm (not_lt.mp hx) (X.nonneg x)
        simp [hx0]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, X.sum_eq_one, one_mul]
    ring
  linarith

theorem H_le_log_card {α : Type*} [Fintype α] (X : Dist α) :
    H X ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  have : Nonempty α := X.nonempty
  simpa using H_le_log_supp X Finset.univ_nonempty (fun x _ => Finset.mem_univ x)

theorem H_map_equiv {α β : Type*} [Fintype α] [Fintype β] (X : Dist α) (e : α ≃ β) :
    H (X.map e) = H X := by
  unfold H
  congr 1
  simp_rw [Dist.map_p_equiv]
  exact Equiv.sum_comp e.symm (fun a => X.p a * Real.logb 2 (X.p a))

theorem H_map_injective {α β : Type*} [Fintype α] [Fintype β] (X : Dist α)
    {f : α → β} (hf : Function.Injective f) : H (X.map f) = H X := by
  classical
  unfold H
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
  · rw [Finset.sum_image (fun a _ b _ hab => hf hab)]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Dist.map_p_injective X hf a]
  · intro y _ hy
    have h0 : (X.map f).p y = 0 := Dist.map_p_injective_eq_zero X (fun x hx =>
      hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩))
    simp [h0]

theorem H_map_le {α β : Type*} [Fintype α] [Fintype β] (X : Dist α) (f : α → β) :
    H (X.map f) ≤ H X := by
  classical
  unfold H
  have hle : ∑ x : α, X.p x * Real.logb 2 (X.p x) ≤
      ∑ y : β, (X.map f).p y * Real.logb 2 ((X.map f).p y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_le_sum (fun y _ => ?_)
    rw [Dist.map_p, Finset.sum_mul]
    refine Finset.sum_le_sum (fun x hx => ?_)
    by_cases hpx : 0 < X.p x
    · have hle_sum : X.p x ≤ ∑ x' ∈ Finset.univ.filter (fun x' => f x' = y), X.p x' :=
        Finset.single_le_sum (fun x' _ => X.nonneg x') hx
      exact mul_le_mul_of_nonneg_left (logb2_le_logb2 hpx hle_sum) hpx.le
    · have hpx0 : X.p x = 0 := le_antisymm (not_lt.mp hpx) (X.nonneg x)
      simp [hpx0]
  linarith

theorem H_map_eq_of_determine_on_supp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {X : Dist α} {f : α → β} {g : α → γ}
    (h1 : ∃ φ : β → γ, ∀ x, 0 < X.p x → φ (f x) = g x)
    (h2 : ∃ ψ : γ → β, ∀ x, 0 < X.p x → ψ (g x) = f x) :
    H (X.map f) = H (X.map g) := by
  obtain ⟨φ, hφ⟩ := h1
  obtain ⟨ψ, hψ⟩ := h2
  have hle1 : H (X.map g) ≤ H (X.map f) := by
    have : X.map g = (X.map f).map φ := by
      rw [Dist.map_comp]
      exact Dist.map_congr_on_supp (fun x hx => (hφ x hx).symm)
    rw [this]
    exact H_map_le _ _
  have hle2 : H (X.map f) ≤ H (X.map g) := by
    have : X.map f = (X.map g).map ψ := by
      rw [Dist.map_comp]
      exact Dist.map_congr_on_supp (fun x hx => (hψ x hx).symm)
    rw [this]
    exact H_map_le _ _
  linarith

theorem H_map_le_of_factor_on_supp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {X : Dist α} {f : α → β} {g : α → γ}
    (h : ∃ φ : β → γ, ∀ x, 0 < X.p x → φ (f x) = g x) :
    H (X.map g) ≤ H (X.map f) := by
  obtain ⟨φ, hφ⟩ := h
  have : X.map g = (X.map f).map φ := by
    rw [Dist.map_comp]
    exact Dist.map_congr_on_supp (fun x hx => (hφ x hx).symm)
  rw [this]
  exact H_map_le _ _

theorem H_swap {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    H μ.swap = H μ := by
  rw [← Dist.map_swap_eq_swap]
  exact H_map_equiv μ (Equiv.prodComm α β)

theorem H_prod {α β : Type*} [Fintype α] [Fintype β] (X : Dist α) (Y : Dist β) :
    H (X.prod Y) = H X + H Y := by
  rw [H_eq_sum_negMulLog, H_eq_sum_negMulLog, H_eq_sum_negMulLog, ← add_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp_rw [Dist.prod_p, Real.negMulLog_mul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [← Finset.sum_mul, Y.sum_eq_one, one_mul]
  · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, X.sum_eq_one, one_mul]

private theorem H_pi_fin : ∀ (n : ℕ) {F : Fin n → Type*} [∀ i, Fintype (F i)]
    (X : ∀ i, Dist (F i)), H (Dist.pi X) = ∑ i : Fin n, H (X i)
  | 0, F, _, X => by
    have h1 : Dist.pi X = Dist.dirac (fun i : Fin 0 => Fin.elim0 i) := by
      ext f
      rw [Dist.pi_p, Dist.dirac_p]
      have hf : f = fun i : Fin 0 => Fin.elim0 i := funext (fun i => Fin.elim0 i)
      simp [hf]
    rw [h1, H_dirac]
    simp
  | n + 1, F, _, X => by
    let eqv : (∀ i : Fin (n + 1), F i) ≃ F 0 × (∀ i : Fin n, F i.succ) :=
      { toFun := fun f => (f 0, fun i => f i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun f => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨x0, g⟩ => by
          ext
          · simp
          · simp }
    have hmap : (Dist.pi X).map eqv = (X 0).prod (Dist.pi (fun i : Fin n => X i.succ)) := by
      ext ⟨x0, g⟩
      rw [Dist.map_p_equiv, Dist.pi_p, Dist.prod_p, Dist.pi_p, Fin.prod_univ_succ]
      simp [eqv]
    rw [← H_map_equiv (Dist.pi X) eqv, hmap, H_prod, H_pi_fin n (fun i => X i.succ),
      Fin.sum_univ_succ]

theorem H_pi {κ : Type*} [Fintype κ] [DecidableEq κ] {F : κ → Type*} [∀ i, Fintype (F i)]
    (X : ∀ i, Dist (F i)) :
    H (Dist.pi X) = ∑ i : κ, H (X i) := by
  let e : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let Y : ∀ j : Fin (Fintype.card κ), Dist (F (e j)) := fun j => X (e j)
  let eqv : (∀ i, F i) ≃ (∀ j : Fin (Fintype.card κ), F (e j)) := (Equiv.piCongrLeft F e).symm
  have hmap : (Dist.pi X).map eqv = Dist.pi Y := by
    ext g
    rw [Dist.map_p_equiv, Dist.pi_p, Dist.pi_p]
    rw [← Equiv.prod_comp e (fun i => (X i).p (eqv.symm g i))]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    change (X (e j)).p ((Equiv.piCongrLeft F e g) (e j)) = (Y j).p (g j)
    rw [Equiv.piCongrLeft_apply_apply]
  rw [← H_map_equiv (Dist.pi X) eqv, hmap, H_pi_fin (Fintype.card κ) Y]
  exact (Equiv.sum_comp e (fun i => H (X i)))

/-! ### Conditional Entropy and Mutual Information -/

/-- Conditional entropy `H(X | Y)` for a joint distribution `μ` of `(X, Y)`. -/
noncomputable def H_cond {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) : ℝ :=
  ∑ b : β, μ.snd.p b * H (μ.condFst b)

theorem H_cond_nonneg {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    0 ≤ H_cond μ :=
  Finset.sum_nonneg (fun b _ => mul_nonneg (μ.snd.nonneg b) (H_nonneg (μ.condFst b)))

/-- Chain rule for Shannon entropy: `H(X, Y) = H(Y) + H(X | Y)`. -/
theorem H_chain_rule {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    H μ = H μ.snd + H_cond μ := by
  rw [H_eq_sum_negMulLog, H_eq_sum_negMulLog]
  unfold H_cond
  simp_rw [H_eq_sum_negMulLog, ← mul_div_assoc, ← Finset.sum_div, ← add_div]
  congr 1
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp_rw [← μ.mul_condFst_p, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, (μ.condFst b).sum_eq_one, one_mul]

theorem H_chain_rule_fst {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    H μ = H μ.fst + H_cond μ.swap := by
  have h := H_chain_rule μ.swap
  simpa [H_swap] using h

theorem H_cond_eq_sub {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    H_cond μ = H μ - H μ.snd := by
  linarith [H_chain_rule μ]

theorem H_cond_prod {α β : Type*} [Fintype α] [Fintype β] (X : Dist α) (Y : Dist β) :
    H_cond (X.prod Y) = H X := by
  rw [H_cond_eq_sub, H_prod, Dist.prod_snd]
  ring

theorem H_pair_deterministic {α β : Type*} [Fintype α] [Fintype β] (X : Dist α) (f : α → β) :
    H (X.map (fun x => (x, f x))) = H X :=
  H_map_injective X (fun _ _ h => (Prod.mk.inj h).1)

theorem H_cond_deterministic {α β : Type*} [Fintype α] [Fintype β] (X : Dist α) (f : α → β) :
    H_cond (X.map (fun x => (f x, x))) = 0 := by
  rw [H_cond_eq_sub]
  have h1 : H (X.map (fun x => (f x, x))) = H X :=
    H_map_injective X (fun _ _ h => (Prod.mk.inj h).2)
  have h2 : (X.map (fun x => (f x, x))).snd = X := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    exact Dist.map_id X
  rw [h1, h2, sub_self]

/-- Mutual information `I(X : Y) = H(X) + H(Y) - H(X, Y)`. -/
noncomputable def I_mut {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) : ℝ :=
  H μ.fst + H μ.snd - H μ

theorem I_mut_comm {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    I_mut μ.swap = I_mut μ := by
  unfold I_mut
  simp [H_swap]
  ring

theorem I_mut_eq_sub_cond {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    I_mut μ = H μ.fst - H_cond μ := by
  unfold I_mut
  linarith [H_chain_rule μ]

theorem I_mut_prod_eq_zero {α β : Type*} [Fintype α] [Fintype β] (X : Dist α) (Y : Dist β) :
    I_mut (X.prod Y) = 0 := by
  unfold I_mut
  rw [Dist.prod_fst, Dist.prod_snd, H_prod]
  ring

theorem absCont_prod_marginals {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    AbsCont μ (μ.fst.prod μ.snd) := by
  intro ⟨a, b⟩ h
  rw [Dist.prod_p]
  exact mul_pos (lt_of_lt_of_le h (μ.p_le_fst a b)) (lt_of_lt_of_le h (μ.p_le_snd a b))

theorem I_mut_eq_DKL {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    I_mut μ = DKL μ (μ.fst.prod μ.snd) := by
  unfold I_mut DKL H
  have hterm : ∀ ab : α × β,
      μ.p ab * Real.logb 2 (μ.p ab / (μ.fst.prod μ.snd).p ab) =
        μ.p ab * Real.logb 2 (μ.p ab) - μ.p ab * Real.logb 2 (μ.fst.p ab.1) -
          μ.p ab * Real.logb 2 (μ.snd.p ab.2) := by
    intro ⟨a, b⟩
    by_cases h : 0 < μ.p (a, b)
    · have ha : 0 < μ.fst.p a := lt_of_lt_of_le h (μ.p_le_fst a b)
      have hb : 0 < μ.snd.p b := lt_of_lt_of_le h (μ.p_le_snd a b)
      rw [Dist.prod_p, logb2_div h.ne' (mul_pos ha hb).ne', logb2_mul ha.ne' hb.ne']
      ring
    · have h0 : μ.p (a, b) = 0 := le_antisymm (not_lt.mp h) (μ.nonneg (a, b))
      simp [h0]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 : ∑ ab : α × β, μ.p ab * Real.logb 2 (μ.fst.p ab.1) =
      ∑ a : α, μ.fst.p a * Real.logb 2 (μ.fst.p a) := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul]
    rfl
  have hsum2 : ∑ ab : α × β, μ.p ab * Real.logb 2 (μ.snd.p ab.2) =
      ∑ b : β, μ.snd.p b * Real.logb 2 (μ.snd.p b) := by
    rw [Fintype.sum_prod_type_right]
    simp_rw [← Finset.sum_mul]
    rfl
  rw [hsum1, hsum2]
  ring

theorem I_mut_nonneg {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    0 ≤ I_mut μ := by
  rw [I_mut_eq_DKL]
  exact DKL_nonneg (absCont_prod_marginals μ)

theorem I_mut_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    I_mut μ = 0 ↔ μ = μ.fst.prod μ.snd := by
  rw [I_mut_eq_DKL]
  exact DKL_eq_zero_iff (absCont_prod_marginals μ)

theorem H_cond_le {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    H_cond μ ≤ H μ.fst := by
  linarith [I_mut_nonneg μ, I_mut_eq_sub_cond μ]

theorem H_fst_le {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    H μ.fst ≤ H μ := by
  linarith [H_chain_rule_fst μ, H_cond_nonneg μ.swap]

theorem H_snd_le {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    H μ.snd ≤ H μ := by
  linarith [H_chain_rule μ, H_cond_nonneg μ]

theorem H_le_fst_add_snd {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    H μ ≤ H μ.fst + H μ.snd := by
  have h := I_mut_nonneg μ
  unfold I_mut at h
  linarith

theorem I_mut_le_H_snd {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    I_mut μ ≤ H μ.snd := by
  unfold I_mut
  linarith [H_fst_le μ]

theorem I_mut_le_H_fst {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    I_mut μ ≤ H μ.fst := by
  unfold I_mut
  linarith [H_snd_le μ]

theorem I_mut_deterministic_right {α β : Type*} [Fintype α] [Fintype β]
    (X : Dist α) (f : α → β) :
    I_mut (X.map (fun x => (x, f x))) = H (X.map f) := by
  unfold I_mut
  have hfst : (X.map (fun x => (x, f x))).fst = X := by
    rw [← Dist.map_fst_eq_fst, Dist.map_comp]; exact Dist.map_id X
  have hsnd : (X.map (fun x => (x, f x))).snd = X.map f := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  rw [hfst, hsnd, H_pair_deterministic]
  ring

theorem I_mut_map_equiv {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : Dist (α × β)) (e₁ : α ≃ γ) (e₂ : β ≃ δ) :
    I_mut (μ.map (fun p => (e₁ p.1, e₂ p.2))) = I_mut μ := by
  unfold I_mut
  have hfst : (μ.map (fun p => (e₁ p.1, e₂ p.2))).fst = μ.fst.map e₁ := by
    rw [← Dist.map_fst_eq_fst, Dist.map_comp, ← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have hsnd : (μ.map (fun p => (e₁ p.1, e₂ p.2))).snd = μ.snd.map e₂ := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  rw [hfst, hsnd, H_map_equiv _ e₁, H_map_equiv _ e₂]
  have heqv : H (μ.map (fun p => (e₁ p.1, e₂ p.2))) = H μ :=
    H_map_equiv μ (Equiv.prodCongr e₁ e₂)
  rw [heqv]

/-- Exact KL conditioning identity (used for Liao's KL penalty two-sided admissibility). -/
theorem DKL_cond_sub_eq_I_mut {α β : Type*} [Fintype α] [Fintype β]
    (μ : Dist (α × β)) (Q : Dist α) (hQ : AbsCont μ.fst Q) :
    (∀ b, 0 < μ.snd.p b → AbsCont (μ.condFst b) Q) ∧
      ∑ b : β, μ.snd.p b * DKL (μ.condFst b) Q - DKL μ.fst Q = I_mut μ := by
  have hac_b : ∀ b, 0 < μ.snd.p b → AbsCont (μ.condFst b) Q := by
    intro b hb a ha
    rw [Dist.condFst_p_of_pos hb] at ha
    have hpab : 0 < μ.p (a, b) := (div_pos_iff_of_pos_right hb).mp ha
    exact hQ a (lt_of_lt_of_le hpab (μ.p_le_fst a b))
  refine ⟨hac_b, ?_⟩
  rw [I_mut_eq_sub_cond]
  unfold H_cond DKL H
  have hterm : ∀ b : β,
      μ.snd.p b * (∑ a : α, (μ.condFst b).p a * Real.logb 2 ((μ.condFst b).p a / Q.p a)) =
        - (μ.snd.p b * (- ∑ a : α, (μ.condFst b).p a * Real.logb 2 ((μ.condFst b).p a))) -
          ∑ a : α, μ.p (a, b) * Real.logb 2 (Q.p a) := by
    intro b
    by_cases hb : 0 < μ.snd.p b
    · have hinner : ∀ a : α,
          (μ.condFst b).p a * Real.logb 2 ((μ.condFst b).p a / Q.p a) =
            (μ.condFst b).p a * Real.logb 2 ((μ.condFst b).p a) -
              (μ.condFst b).p a * Real.logb 2 (Q.p a) := by
        intro a
        by_cases ha : 0 < (μ.condFst b).p a
        · have hqa : 0 < Q.p a := hac_b b hb a ha
          rw [logb2_div ha.ne' hqa.ne', mul_sub]
        · have ha0 : (μ.condFst b).p a = 0 := le_antisymm (not_lt.mp ha) ((μ.condFst b).nonneg a)
          simp [ha0]
      simp_rw [hinner, Finset.sum_sub_distrib, mul_sub]
      have hmul : μ.snd.p b * ∑ a : α, (μ.condFst b).p a * Real.logb 2 (Q.p a) =
          ∑ a : α, μ.p (a, b) * Real.logb 2 (Q.p a) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← mul_assoc, μ.mul_condFst_p]
      rw [hmul]
      ring
    · have hb0 : μ.snd.p b = 0 := le_antisymm (not_lt.mp hb) (μ.snd.nonneg b)
      have h0 : ∑ a : α, μ.p (a, b) * Real.logb 2 (Q.p a) = 0 :=
        Finset.sum_eq_zero (fun a _ => by simp [μ.p_eq_zero_of_snd_eq_zero hb0])
      simp [hb0, h0]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsumQ : ∑ b : β, ∑ a : α, μ.p (a, b) * Real.logb 2 (Q.p a) =
      ∑ a : α, μ.fst.p a * Real.logb 2 (Q.p a) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    rfl
  rw [hsumQ]
  have hfstKL : ∑ a : α, μ.fst.p a * Real.logb 2 (μ.fst.p a / Q.p a) =
      ∑ a : α, μ.fst.p a * Real.logb 2 (μ.fst.p a) - ∑ a : α, μ.fst.p a * Real.logb 2 (Q.p a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : 0 < μ.fst.p a
    · have hqa : 0 < Q.p a := hQ a ha
      rw [logb2_div ha.ne' hqa.ne', mul_sub]
    · have ha0 : μ.fst.p a = 0 := le_antisymm (not_lt.mp ha) (μ.fst.nonneg a)
      simp [ha0]
  rw [hfstKL, Finset.sum_neg_distrib]
  ring

/-! ### Conditional Mutual Information, Submodularity, and Data Processing -/

/-- Conditional mutual information `I(X : Y | Z)` for `μ : Dist ((α × β) × γ)`. -/
noncomputable def I_cmut {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist ((α × β) × γ)) : ℝ :=
  ∑ c : γ, μ.snd.p c * I_mut (μ.condFst c)

theorem I_cmut_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist ((α × β) × γ)) : 0 ≤ I_cmut μ :=
  Finset.sum_nonneg (fun c _ => mul_nonneg (μ.snd.nonneg c) (I_mut_nonneg (μ.condFst c)))

theorem I_cmut_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist ((α × β) × γ)) :
    I_cmut (μ.map (fun p => ((p.1.2, p.1.1), p.2))) = I_cmut μ := by
  unfold I_cmut
  have hsnd : (μ.map (fun p => ((p.1.2, p.1.1), p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    exact Dist.map_snd_eq_snd μ
  rw [hsnd]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  congr 1
  change I_mut ((μ.map (fun p => (Prod.swap p.1, p.2))).condFst c) = I_mut (μ.condFst c)
  rw [Dist.condFst_map_left, Dist.map_swap_eq_swap, I_mut_comm]

theorem I_cmut_eq_H_cond {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist ((α × β) × γ)) :
    I_cmut μ =
      H_cond (μ.map (fun p => (p.1.1, p.2))) +
        H_cond (μ.map (fun p => (p.1.2, p.2))) - H_cond μ := by
  unfold I_cmut H_cond I_mut
  have hsnd1 : (μ.map (fun p => (p.1.1, p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ
  have hsnd2 : (μ.map (fun p => (p.1.2, p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ
  rw [hsnd1, hsnd2]
  have h1 : ∀ c : γ, (μ.map (fun p => (p.1.1, p.2))).condFst c = (μ.condFst c).fst := by
    intro c
    rw [Dist.condFst_map_left μ Prod.fst c, Dist.map_fst_eq_fst]
  have h2 : ∀ c : γ, (μ.map (fun p => (p.1.2, p.2))).condFst c = (μ.condFst c).snd := by
    intro c
    rw [Dist.condFst_map_left μ Prod.snd c, Dist.map_snd_eq_snd]
  simp_rw [h1, h2, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]

theorem I_cmut_eq_H {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist ((α × β) × γ)) :
    I_cmut μ =
      H (μ.map (fun p => (p.1.1, p.2))) +
        H (μ.map (fun p => (p.1.2, p.2))) - H μ - H μ.snd := by
  rw [I_cmut_eq_H_cond, H_cond_eq_sub, H_cond_eq_sub, H_cond_eq_sub]
  have hsnd1 : (μ.map (fun p => (p.1.1, p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ
  have hsnd2 : (μ.map (fun p => (p.1.2, p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ
  rw [hsnd1, hsnd2]
  ring

theorem I_cmut_eq_sub_H_cond {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist ((α × β) × γ)) :
    I_cmut μ =
      H_cond (μ.map (fun p => (p.1.1, p.2))) -
        H_cond (μ.map (fun p => (p.1.1, (p.1.2, p.2)))) := by
  rw [I_cmut_eq_H, H_cond_eq_sub, H_cond_eq_sub]
  have hsnd1 : (μ.map (fun p => (p.1.1, p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ
  have hsnd2 : (μ.map (fun p => (p.1.1, (p.1.2, p.2)))).snd = μ.map (fun p => (p.1.2, p.2)) := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  have hassoc : H (μ.map (fun p => (p.1.1, (p.1.2, p.2)))) = H μ :=
    H_map_equiv μ (Equiv.prodAssoc α β γ)
  rw [hsnd1, hsnd2, hassoc]
  ring

/-- Submodularity of Shannon entropy: `H(X, Y, Z) + H(Z) ≤ H(X, Z) + H(Y, Z)`. -/
theorem H_submodularity {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist ((α × β) × γ)) :
    H μ + H μ.snd ≤ H (μ.map (fun p => (p.1.1, p.2))) + H (μ.map (fun p => (p.1.2, p.2))) := by
  linarith [I_cmut_nonneg μ, I_cmut_eq_H μ]

/-- Submodularity applied to three deterministic functions of a common probability space. -/
theorem H_submodularity_map {ω α β γ : Type*} [Fintype ω] [Fintype α] [Fintype β] [Fintype γ]
    (X : Dist ω) (f : ω → α) (g : ω → β) (h : ω → γ) :
    H (X.map (fun x => ((f x, g x), h x))) + H (X.map h) ≤
      H (X.map (fun x => (f x, h x))) + H (X.map (fun x => (g x, h x))) := by
  have hsub := H_submodularity (X.map (fun x => ((f x, g x), h x)))
  have hsnd : (X.map (fun x => ((f x, g x), h x))).snd = X.map h := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  have h1 : (X.map (fun x => ((f x, g x), h x))).map (fun p => (p.1.1, p.2)) =
      X.map (fun x => (f x, h x)) := by rw [Dist.map_comp]; rfl
  have h2 : (X.map (fun x => ((f x, g x), h x))).map (fun p => (p.1.2, p.2)) =
      X.map (fun x => (g x, h x)) := by rw [Dist.map_comp]; rfl
  rwa [hsnd, h1, h2] at hsub

/-- Conditioning on an additional variable reduces entropy: `H(X | Y, Z) ≤ H(X | Z)`. -/
theorem H_cond_le_of_pair {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist ((α × β) × γ)) :
    H_cond (μ.map (fun p => (p.1.1, (p.1.2, p.2)))) ≤ H_cond (μ.map (fun p => (p.1.1, p.2))) := by
  linarith [I_cmut_nonneg μ, I_cmut_eq_sub_H_cond μ]

/-- Conditioning on a finer variable reduces entropy. -/
theorem H_cond_le_of_factor_on_supp {ω α β γ : Type*}
    [Fintype ω] [Fintype α] [Fintype β] [Fintype γ]
    {X : Dist ω} {f : ω → α} {g : ω → β} {h : ω → γ}
    (hfac : ∃ φ : β → γ, ∀ x, 0 < X.p x → φ (g x) = h x) :
    H_cond (X.map (fun x => (f x, g x))) ≤ H_cond (X.map (fun x => (f x, h x))) := by
  obtain ⟨φ, hφ⟩ := hfac
  let μ : Dist ((α × β) × γ) := X.map (fun x => ((f x, g x), h x))
  have hstep := H_cond_le_of_pair μ
  have hR : μ.map (fun p => (p.1.1, p.2)) = X.map (fun x => (f x, h x)) := by
    rw [Dist.map_comp]; rfl
  have hL : H_cond (μ.map (fun p => (p.1.1, (p.1.2, p.2)))) =
      H_cond (X.map (fun x => (f x, g x))) := by
    rw [H_cond_eq_sub, H_cond_eq_sub]
    have hL1 : μ.map (fun p => (p.1.1, (p.1.2, p.2))) = X.map (fun x => (f x, (g x, h x))) := by
      rw [Dist.map_comp]; rfl
    have hL2 : (μ.map (fun p => (p.1.1, (p.1.2, p.2)))).snd = X.map (fun x => (g x, h x)) := by
      rw [hL1, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    have hL3 : (X.map (fun x => (f x, g x))).snd = X.map g := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [hL2, hL1, hL3]
    have heq1 : H (X.map (fun x => (f x, (g x, h x)))) = H (X.map (fun x => (f x, g x))) :=
      H_map_eq_of_determine_on_supp
        ⟨fun p => (p.1, p.2.1), fun _ _ => rfl⟩
        ⟨fun p => (p.1, (p.2, φ p.2)), fun x hx => by simp [hφ x hx]⟩
    have heq2 : H (X.map (fun x => (g x, h x))) = H (X.map g) :=
      H_map_eq_of_determine_on_supp
        ⟨Prod.fst, fun _ _ => rfl⟩
        ⟨fun b => (b, φ b), fun x hx => by simp [hφ x hx]⟩
    rw [heq1, heq2]
  rw [hR, hL] at hstep
  exact hstep

theorem H_cond_eq_of_determine_on_supp {ω α β γ : Type*}
    [Fintype ω] [Fintype α] [Fintype β] [Fintype γ]
    {X : Dist ω} {f : ω → α} {g : ω → β} {h : ω → γ}
    (h1 : ∃ φ : β → γ, ∀ x, 0 < X.p x → φ (g x) = h x)
    (h2 : ∃ ψ : γ → β, ∀ x, 0 < X.p x → ψ (h x) = g x) :
    H_cond (X.map (fun x => (f x, g x))) = H_cond (X.map (fun x => (f x, h x))) :=
  le_antisymm (H_cond_le_of_factor_on_supp h1) (H_cond_le_of_factor_on_supp h2)

/-- Data processing inequality for mutual information: `I(f(X) : g(Y)) ≤ I(X : Y)`. -/
theorem I_mut_data_processing_left {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist (α × β)) (f : α → γ) :
    I_mut (μ.map (fun p => (f p.1, p.2))) ≤ I_mut μ := by
  let ν : Dist ((α × β) × γ) := μ.map (fun p => (p, f p.1))
  have hcmut := I_cmut_nonneg ν
  rw [I_cmut_eq_H] at hcmut
  have h1 : ν.map (fun q => (q.1.1, q.2)) = μ.fst.map (fun a => (a, f a)) := by
    rw [Dist.map_comp, ← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have h2 : ν.map (fun q => (q.1.2, q.2)) = (μ.map (fun p => (f p.1, p.2))).swap := by
    rw [Dist.map_comp, ← Dist.map_swap_eq_swap, Dist.map_comp]; rfl
  have h3 : ν.snd = (μ.map (fun p => (f p.1, p.2))).fst := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp, ← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have hν : H ν = H μ := H_pair_deterministic μ (fun p => f p.1)
  have hfst : (μ.map (fun p => (f p.1, p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ
  rw [h1, h2, h3, hν, H_pair_deterministic, H_swap] at hcmut
  unfold I_mut
  rw [hfst]
  linarith

theorem I_mut_data_processing {α β γ δ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : Dist (α × β)) (f : α → γ) (g : β → δ) :
    I_mut (μ.map (fun p => (f p.1, g p.2))) ≤ I_mut μ := by
  have h1 := I_mut_data_processing_left μ f
  have h2 := I_mut_data_processing_left (μ.map (fun p => (f p.1, p.2))).swap g
  have heq : (μ.map (fun p => (f p.1, p.2))).swap.map (fun p => (g p.1, p.2)) =
      (μ.map (fun p => (f p.1, g p.2))).swap := by
    rw [← Dist.map_swap_eq_swap, Dist.map_comp, Dist.map_comp, ← Dist.map_swap_eq_swap,
      Dist.map_comp]
    rfl
  rw [heq, I_mut_comm, I_mut_comm] at h2
  exact h2.trans h1

/-- Data processing inequality for conditional mutual information. -/
theorem I_cmut_data_processing {α β γ α' β' : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype α'] [Fintype β']
    (μ : Dist ((α × β) × γ)) (f : α → α') (g : β → β') :
    I_cmut (μ.map (fun p => ((f p.1.1, g p.1.2), p.2))) ≤ I_cmut μ := by
  unfold I_cmut
  have hsnd : (μ.map (fun p => ((f p.1.1, g p.1.2), p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ
  rw [hsnd]
  refine Finset.sum_le_sum (fun c _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (μ.snd.nonneg c)
  change I_mut ((μ.map (fun p => ((fun ab => (f ab.1, g ab.2)) p.1, p.2))).condFst c) ≤ _
  rw [Dist.condFst_map_left μ (fun ab => (f ab.1, g ab.2)) c]
  exact I_mut_data_processing (μ.condFst c) f g

/-- Mutual information chain rule: `I((A, B) : C) = I(A : C) + I(B : C | A)`. -/
theorem I_mut_chain_rule {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (μ : Dist ((α × β) × γ)) :
    I_mut μ =
      I_mut (μ.map (fun p => (p.1.1, p.2))) +
        I_cmut (μ.map (fun p => ((p.1.2, p.2), p.1.1))) := by
  rw [I_cmut_eq_H]
  unfold I_mut
  have h1 : (μ.map (fun p => (p.1.1, p.2))).fst = μ.map (fun p => p.1.1) := by
    rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have h2 : (μ.map (fun p => (p.1.1, p.2))).snd = μ.snd := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; exact Dist.map_snd_eq_snd μ
  have h3 : (μ.map (fun p => ((p.1.2, p.2), p.1.1))).map (fun q => (q.1.1, q.2)) =
      μ.fst.swap := by
    rw [Dist.map_comp, ← Dist.map_swap_eq_swap, ← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
  have h4 : (μ.map (fun p => ((p.1.2, p.2), p.1.1))).map (fun q => (q.1.2, q.2)) =
      (μ.map (fun p => (p.1.1, p.2))).swap := by
    rw [Dist.map_comp, ← Dist.map_swap_eq_swap, Dist.map_comp]; rfl
  have h5 : (μ.map (fun p => ((p.1.2, p.2), p.1.1))).snd = μ.map (fun p => p.1.1) := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  have h6 : H (μ.map (fun p => ((p.1.2, p.2), p.1.1))) = H μ := by
    let e : (α × β) × γ ≃ (β × γ) × α :=
      { toFun := fun p => ((p.1.2, p.2), p.1.1)
        invFun := fun q => ((q.2, q.1.1), q.1.2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    exact H_map_equiv μ e
  rw [h1, h2, h3, h4, h5, h6, H_swap, H_swap]
  ring

/-- Entropy of `condIndepCopy`: `H(A₁, A₂, Z) = 2 H(A, Z) - H(Z)`. -/
theorem H_condIndepCopy {α β : Type*} [Fintype α] [Fintype β] (μ : Dist (α × β)) :
    H μ.condIndepCopy = 2 * H μ - H μ.snd := by
  rw [H_chain_rule μ.condIndepCopy, Dist.condIndepCopy_snd]
  have hcond : H_cond μ.condIndepCopy = 2 * H_cond μ := by
    unfold H_cond
    rw [Dist.condIndepCopy_snd, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : 0 < μ.snd.p b
    · rw [Dist.condIndepCopy_condFst_of_pos μ hb, H_prod]
      ring
    · have hb0 : μ.snd.p b = 0 := le_antisymm (not_lt.mp hb) (μ.snd.nonneg b)
      simp [hb0]
  rw [hcond, H_cond_eq_sub]
  ring

/-- Concavity of Shannon entropy under finite mixtures. -/
theorem H_mix_ge {α ι : Type*} [Fintype α] [Fintype ι] (w : Dist ι) (P : ι → Dist α) :
    ∑ i : ι, w.p i * H (P i) ≤ H (Dist.mix w P) := by
  have h := H_cond_le (Dist.jointOfCond w P)
  rw [Dist.jointOfCond_fst] at h
  have hcond : H_cond (Dist.jointOfCond w P) = ∑ i : ι, w.p i * H (P i) := by
    unfold H_cond
    rw [Dist.jointOfCond_snd]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : 0 < w.p i
    · rw [Dist.jointOfCond_condFst_of_pos w P hi]
    · have hi0 : w.p i = 0 := le_antisymm (not_lt.mp hi) (w.nonneg i)
      simp [hi0]
  rwa [hcond] at h

end PFRLogM
