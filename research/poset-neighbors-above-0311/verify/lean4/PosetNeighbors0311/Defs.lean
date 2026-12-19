module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Order
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Order.Antichain
public import Mathlib.Tactic

@[expose] public section

/-!
# Core Definitions and Elementary Insertion Identities

Formalizes finite posets, linear extensions (`LinExt P`), uniform expectation (`expect`),
expected rank (`expRank`), pair balance (`pairBalance`), expected-rank nondecreasing
orderings (`IsExpectedRankOrder`), neighbor balance (`neighborBalance`), duality,
ordinal sums, and the erasure/insertion identities of Section 2 (Eq. 2.1).
-/

namespace PosetNeighbors0311

open scoped BigOperators

section CoreDefs

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- A bijection `f : P ≃ Fin |P|` is a linear extension if it is strictly order-preserving. -/
def IsLinExt (f : P ≃ Fin (Fintype.card P)) : Prop :=
  ∀ ⦃x y : P⦄, x < y → f x < f y

/-- The type of all linear extensions of a finite poset `P`. -/
abbrev LinExt (P : Type*) [Fintype P] [PartialOrder P] :=
  { f : P ≃ Fin (Fintype.card P) // IsLinExt f }

/-- A finite poset is a nonchain if it contains at least one incomparable pair. -/
def IsNonchain (P : Type*) [PartialOrder P] : Prop :=
  ∃ x y : P, ¬ (x ≤ y) ∧ ¬ (y ≤ x)

/-- Width two: a nonchain with no 3-element antichain. -/
def WidthTwo (P : Type*) [PartialOrder P] : Prop :=
  IsNonchain P ∧ ∀ x y z : P,
    ¬ (x ≤ y) → ¬ (y ≤ x) → ¬ (x ≤ z) → ¬ (z ≤ x) → ¬ (y ≤ z) → ¬ (z ≤ y) → False

/-- Height at most two: no 3-element chain `x < y < z`. -/
def HeightLeTwo (P : Type*) [PartialOrder P] : Prop :=
  ∀ x y z : P, x < y → ¬ (y < z)

lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card { x : α // x ≠ a } + 1 = Fintype.card α := by
  have e : α ≃ Option { x : α // x ≠ a } :=
    { toFun := fun x => if hx : x = a then none else some ⟨x, hx⟩
      invFun := fun o => o.elim a Subtype.val
      left_inv := fun x => by by_cases hx : x = a <;> simp [hx]
      right_inv := fun o => by cases o with
        | none => simp
        | some y => simp [y.2] }
  have h := Fintype.card_congr e
  simp only [Fintype.card_option] at h
  exact h.symm

lemma linExt_nonempty.{u} (P : Type u) [Fintype P] [PartialOrder P] : Nonempty (LinExt P) := by
  classical
  suffices ∀ (n : ℕ) (Q : Type u) [Fintype Q] [PartialOrder Q],
      Fintype.card Q = n → Nonempty (LinExt Q) by
    exact this (Fintype.card P) P rfl
  intro n
  induction n with
  | zero =>
    intro Q _ _ hcard
    have hQ : IsEmpty Q := Fintype.card_eq_zero_iff.mp hcard
    have hFin : IsEmpty (Fin (Fintype.card Q)) := by rw [hcard]; infer_instance
    refine ⟨⟨Equiv.equivOfIsEmpty Q (Fin (Fintype.card Q)), ?_⟩⟩
    intro x
    exact (hQ.false x).elim
  | succ k ih =>
    intro Q _ _ hcard
    have hne : (Finset.univ : Finset Q).Nonempty := by
      rw [Finset.univ_nonempty_iff]
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨m, _, hm⟩ := Finset.exists_minimal hne
    let Q' := { x : Q // x ≠ m }
    have hcard' : Fintype.card Q' = k := by
      have h1 : Fintype.card Q' + 1 = Fintype.card Q := card_subtype_ne m
      omega
    obtain ⟨⟨g, hg⟩⟩ := ih Q' hcard'
    let hcast : Fin (Fintype.card Q' + 1) ≃ Fin (Fintype.card Q) :=
      finCongr (by omega)
    let e1 : Q ≃ Option Q' :=
      { toFun := fun x => if hx : x = m then none else some ⟨x, hx⟩
        invFun := fun o => o.elim m Subtype.val
        left_inv := fun x => by by_cases hx : x = m <;> simp [hx]
        right_inv := fun o => by cases o with
          | none => simp
          | some y => simp [y.2] }
    let e2 : Option Q' ≃ Fin (Fintype.card Q' + 1) :=
      { toFun := fun o => o.elim 0 (fun y => (g y).succ)
        invFun := fun i => Fin.cases none (fun j => some (g.symm j)) i
        left_inv := fun o => by cases o <;> simp
        right_inv := fun i => by refine Fin.cases ?_ ?_ i <;> simp }
    let f : Q ≃ Fin (Fintype.card Q) := (e1.trans e2).trans hcast
    refine ⟨⟨f, ?_⟩⟩
    intro x y hxy
    rw [Fin.lt_def]
    have hval : ∀ z : Q, (f z).val = (e2 (e1 z)).val := fun z => by
      simp [f, hcast]
    rw [hval x, hval y]
    by_cases hx : x = m
    · subst hx
      have hy : y ≠ x := ne_of_gt hxy
      simp [e1, e2, hy]
    · by_cases hy : y = m
      · subst hy
        exact absurd hxy (fun h => by
          have hle : x ≤ y := le_of_lt h
          have hge : y ≤ x := hm (Finset.mem_univ x) hle
          exact hx (le_antisymm hle hge))
      · simp only [e1, hx, hy, ↓reduceDIte, e2, Equiv.coe_fn_mk, Option.elim_some]
        exact Nat.succ_lt_succ (Fin.lt_def.mp (hg (show (⟨x, hx⟩ : Q') < ⟨y, hy⟩ from hxy)))

noncomputable instance instFintypeLinExt (P : Type*) [Fintype P] [PartialOrder P] :
    Fintype (LinExt P) := by
  classical
  infer_instance

/-- The number of linear extensions `e(P)`. -/
noncomputable def linExtCard (P : Type*) [Fintype P] [PartialOrder P] : ℕ :=
  Fintype.card (LinExt P)

lemma linExtCard_pos (P : Type*) [Fintype P] [PartialOrder P] : 0 < linExtCard P := by
  have := linExt_nonempty P
  exact Fintype.card_pos

lemma linExtCard_ne_zero (P : Type*) [Fintype P] [PartialOrder P] :
    (linExtCard P : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (ne_of_gt (linExtCard_pos P))

lemma linExtCard_pos_real (P : Type*) [Fintype P] [PartialOrder P] :
    (0 : ℝ) < (linExtCard P : ℝ) :=
  Nat.cast_pos.mpr (linExtCard_pos P)

/-- The 1-indexed rank of `x` in linear extension `f`, taking values in `{1, ..., n}`. -/
def rank (f : LinExt P) (x : P) : ℕ :=
  (f.1 x).val + 1

lemma rank_pos (f : LinExt P) (x : P) : 1 ≤ rank f x :=
  Nat.succ_le_succ (Nat.zero_le _)

lemma rank_le_card (f : LinExt P) (x : P) : rank f x ≤ Fintype.card P :=
  (f.1 x).isLt

lemma rank_lt_rank_iff (f : LinExt P) (x y : P) : rank f x < rank f y ↔ f.1 x < f.1 y := by
  unfold rank
  rw [Fin.lt_def]
  omega

lemma rank_eq_rank_iff (f : LinExt P) (x y : P) : rank f x = rank f y ↔ x = y := by
  constructor
  · intro h
    unfold rank at h
    exact f.1.injective (Fin.ext (by omega))
  · rintro rfl; rfl

lemma rank_strictMono (f : LinExt P) {x y : P} (h : x < y) : rank f x < rank f y :=
  (rank_lt_rank_iff f x y).mpr (f.2 h)

/-- Uniform expectation of a real-valued random variable on `LinExt P`. -/
noncomputable def expect (P : Type*) [Fintype P] [PartialOrder P] (X : LinExt P → ℝ) : ℝ :=
  (∑ f : LinExt P, X f) / (linExtCard P : ℝ)

/-- Uniform probability of an event on `LinExt P`. -/
noncomputable def prob (P : Type*) [Fintype P] [PartialOrder P] (E : LinExt P → Prop) : ℝ := by
  classical
  exact expect P (fun f => if E f then (1 : ℝ) else 0)

/-- Expected rank `h_x = E[f(x)]`. -/
noncomputable def expRank (P : Type*) [Fintype P] [PartialOrder P] (x : P) : ℝ :=
  expect P (fun f => (rank f x : ℝ))

/-- Event probability `Pr(x ◁ y) = Pr(f(x) < f(y))`. -/
noncomputable def probLt (P : Type*) [Fintype P] [PartialOrder P] (x y : P) : ℝ :=
  prob P (fun f => f.1 x < f.1 y)

/-- Balance of a pair `b_P(x, y) = min(Pr(x ◁ y), Pr(y ◁ x))`. -/
noncomputable def pairBalance (P : Type*) [Fintype P] [PartialOrder P] (x y : P) : ℝ :=
  min (probLt P x y) (probLt P y x)

/-- An ordering `σ : Fin |P| ≃ P` has nondecreasing expected ranks. -/
def IsExpectedRankOrder (P : Type*) [Fintype P] [PartialOrder P]
    (σ : Fin (Fintype.card P) ≃ P) : Prop :=
  Monotone (fun i => expRank P (σ i))

/-- Neighbor balance `N(P, σ) = max_{1 ≤ i < n} b_P(x_i, x_{i+1})` (and `0` for `n ≤ 1`). -/
noncomputable def neighborBalance (P : Type*) [Fintype P] [PartialOrder P]
    (σ : Fin (Fintype.card P) ≃ P) : ℝ :=
  if h : 1 < Fintype.card P then
    (Finset.univ : Finset (Fin (Fintype.card P - 1))).sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.sub_pos_of_lt h⟩⟩)
      (fun i => pairBalance P (σ ⟨i.val, by omega⟩) (σ ⟨i.val + 1, by omega⟩))
  else 0

end CoreDefs

section ExpectAPI

variable {P : Type*} [Fintype P] [PartialOrder P]

lemma expect_add (X Y : LinExt P → ℝ) :
    expect P (fun f => X f + Y f) = expect P X + expect P Y := by
  simp [expect, Finset.sum_add_distrib, add_div]

lemma expect_sub (X Y : LinExt P → ℝ) :
    expect P (fun f => X f - Y f) = expect P X - expect P Y := by
  simp [expect, Finset.sum_sub_distrib, sub_div]

lemma expect_const (c : ℝ) : expect P (fun _ => c) = c := by
  unfold expect
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ((linExtCard P : ℝ) * c) / (linExtCard P : ℝ) = c
  exact mul_div_cancel_left₀ c (linExtCard_ne_zero P)

lemma expect_mul_left (c : ℝ) (X : LinExt P → ℝ) :
    expect P (fun f => c * X f) = c * expect P X := by
  simp [expect, ← Finset.mul_sum, mul_div_assoc]

lemma expect_mono {X Y : LinExt P → ℝ} (h : ∀ f, X f ≤ Y f) :
    expect P X ≤ expect P Y := by
  apply div_le_div_of_nonneg_right
  · exact Finset.sum_le_sum (fun f _ => h f)
  · exact le_of_lt (linExtCard_pos_real P)

lemma expect_nonneg {X : LinExt P → ℝ} (h : ∀ f, 0 ≤ X f) : 0 ≤ expect P X := by
  simpa [expect_const] using expect_mono h

lemma prob_eq_expect (E : LinExt P → Prop) [DecidablePred E] :
    prob P E = expect P (fun f => if E f then (1 : ℝ) else 0) := by
  unfold prob
  congr 1; funext f; split_ifs <;> rfl

lemma prob_eq_card_div (E : LinExt P → Prop) [DecidablePred E] :
    prob P E = ((Finset.univ.filter E).card : ℝ) / (linExtCard P : ℝ) := by
  rw [prob_eq_expect, expect]
  congr 1
  rw [Finset.sum_boole]

lemma prob_nonneg (E : LinExt P → Prop) : 0 ≤ prob P E := by
  classical
  rw [prob_eq_expect]
  exact expect_nonneg (fun f => by split_ifs <;> norm_num)

lemma prob_le_one (E : LinExt P → Prop) : prob P E ≤ 1 := by
  classical
  rw [prob_eq_expect]
  have h : expect P (fun f => if E f then (1 : ℝ) else 0) ≤ expect P (fun _ => (1 : ℝ)) :=
    expect_mono (fun f => by split_ifs <;> norm_num)
  simpa [expect_const] using h

lemma prob_mono {E F : LinExt P → Prop} (h : ∀ f, E f → F f) : prob P E ≤ prob P F := by
  classical
  rw [prob_eq_expect, prob_eq_expect]
  apply expect_mono
  intro f
  by_cases hE : E f
  · simp [hE, h f hE]
  · simp [hE]
    split_ifs <;> norm_num

lemma prob_compl (E : LinExt P → Prop) : prob P (fun f => ¬ E f) = 1 - prob P E := by
  classical
  rw [prob_eq_expect, prob_eq_expect]
  have h : expect P (fun f => (if ¬ E f then (1 : ℝ) else 0) + (if E f then 1 else 0)) = 1 := by
    have hpt : (fun f : LinExt P => (if ¬ E f then (1 : ℝ) else 0) + (if E f then 1 else 0)) =
        fun _ => (1 : ℝ) := by
      funext f; by_cases hE : E f <;> simp [hE]
    rw [hpt, expect_const]
  rw [expect_add] at h
  linarith

lemma prob_union_le (E F : LinExt P → Prop) :
    prob P (fun f => E f ∨ F f) ≤ prob P E + prob P F := by
  classical
  rw [prob_eq_expect, prob_eq_expect, prob_eq_expect, ← expect_add]
  apply expect_mono
  intro f
  by_cases hE : E f <;> by_cases hF : F f <;> simp [hE, hF]

lemma prob_disjoint_union {E F : LinExt P → Prop} (hd : ∀ f, ¬ (E f ∧ F f)) :
    prob P (fun f => E f ∨ F f) = prob P E + prob P F := by
  classical
  rw [prob_eq_expect, prob_eq_expect, prob_eq_expect, ← expect_add]
  congr 1; funext f
  by_cases hE : E f <;> by_cases hF : F f
  · exact (hd f ⟨hE, hF⟩).elim
  · simp [hE, hF]
  · simp [hE, hF]
  · simp [hE, hF]

lemma prob_le_of_inj {E F : LinExt P → Prop}
    (φ : { f : LinExt P // E f } → { f : LinExt P // F f }) (hφ : Function.Injective φ) :
    prob P E ≤ prob P F := by
  classical
  rw [prob_eq_card_div, prob_eq_card_div]
  apply div_le_div_of_nonneg_right _ (le_of_lt (linExtCard_pos_real P))
  norm_cast
  have h1 : Fintype.card { f : LinExt P // E f } ≤ Fintype.card { f : LinExt P // F f } :=
    Fintype.card_le_of_injective φ hφ
  simpa [Fintype.card_subtype] using h1

lemma prob_eq_of_equiv {E F : LinExt P → Prop}
    (φ : { f : LinExt P // E f } ≃ { f : LinExt P // F f }) :
    prob P E = prob P F :=
  le_antisymm (prob_le_of_inj φ φ.injective) (prob_le_of_inj φ.symm φ.symm.injective)

lemma probLt_add_probLt_symm {x y : P} (hne : x ≠ y) :
    probLt P x y + probLt P y x = 1 := by
  classical
  have hcompl : ∀ f : LinExt P, (f.1 y < f.1 x) ↔ ¬ (f.1 x < f.1 y) := by
    intro f
    constructor
    · exact fun h => not_lt.mpr (le_of_lt h)
    · intro h
      have hne' : f.1 x ≠ f.1 y := fun heq => hne (f.1.injective heq)
      exact lt_of_le_of_ne (le_of_not_gt h) hne'.symm
  have h1 : probLt P y x = prob P (fun f => ¬ (f.1 x < f.1 y)) := by
    rw [probLt, prob_eq_expect, prob_eq_expect]
    congr 1; funext f; simp [hcompl f]
  rw [h1, prob_compl]
  change probLt P x y + (1 - probLt P x y) = 1
  ring

lemma probLt_of_lt {x y : P} (h : x < y) : probLt P x y = 1 := by
  classical
  rw [probLt, prob_eq_expect]
  have : (fun f : LinExt P => if f.1 x < f.1 y then (1 : ℝ) else 0) = fun _ => (1 : ℝ) := by
    funext f; simp [f.2 h]
  rw [this, expect_const]

lemma probLt_eq_zero_of_gt {x y : P} (h : y < x) : probLt P x y = 0 := by
  have h1 := probLt_of_lt h
  have h2 := probLt_add_probLt_symm (ne_of_gt h)
  linarith

lemma pairBalance_comm (x y : P) : pairBalance P x y = pairBalance P y x :=
  min_comm _ _

lemma pairBalance_of_lt {x y : P} (h : x < y) : pairBalance P x y = 0 := by
  rw [pairBalance, probLt_of_lt h, probLt_eq_zero_of_gt h]
  norm_num

lemma pairBalance_of_gt {x y : P} (h : y < x) : pairBalance P x y = 0 := by
  rw [pairBalance_comm]
  exact pairBalance_of_lt h

lemma pairBalance_le_neighborBalance (σ : Fin (Fintype.card P) ≃ P)
    (i : Fin (Fintype.card P - 1)) (hcard : 1 < Fintype.card P) :
    pairBalance P (σ ⟨i.val, by omega⟩) (σ ⟨i.val + 1, by omega⟩) ≤ neighborBalance P σ := by
  unfold neighborBalance
  simp only [hcard, ↓reduceDIte]
  exact Finset.le_sup'
    (f := fun j : Fin (Fintype.card P - 1) =>
      pairBalance P (σ ⟨j.val, by omega⟩) (σ ⟨j.val + 1, by omega⟩))
    (Finset.mem_univ i)

lemma expRank_ge_one (x : P) : 1 ≤ expRank P x := by
  have h : expect P (fun _ => (1 : ℝ)) ≤ expRank P x :=
    expect_mono (fun f => by exact_mod_cast rank_pos f x)
  simpa [expect_const] using h

lemma expRank_le_card (x : P) : expRank P x ≤ (Fintype.card P : ℝ) := by
  have h : expRank P x ≤ expect P (fun _ => (Fintype.card P : ℝ)) :=
    expect_mono (fun f => by exact_mod_cast rank_le_card f x)
  simpa [expect_const] using h

lemma sum_rank (f : LinExt P) :
    ∑ x : P, (rank f x : ℝ) = (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) + 1) / 2 := by
  have h1 : ∑ x : P, (rank f x : ℝ) = ∑ i : Fin (Fintype.card P), ((i.val + 1 : ℕ) : ℝ) := by
    refine Fintype.sum_equiv f.1 _ _ (fun x => rfl)
  rw [h1]
  have hnat : 2 * ∑ i : Fin (Fintype.card P), (i.val + 1) =
      Fintype.card P * (Fintype.card P + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k + 1)]
    have hsum : ∑ k ∈ Finset.range (Fintype.card P), (k + 1) =
        ∑ k ∈ Finset.range (Fintype.card P), k + Fintype.card P := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    rw [hsum, mul_add]
    have hg := Finset.sum_range_id_mul_two (Fintype.card P)
    rcases Nat.eq_zero_or_pos (Fintype.card P) with h0 | hpos
    · simp [h0]
    · have hsub : Fintype.card P * (Fintype.card P - 1) + 2 * Fintype.card P =
          Fintype.card P * (Fintype.card P + 1) := by
        cases h : Fintype.card P with
        | zero => omega
        | succ m =>
          have : m + 1 - 1 = m := Nat.add_sub_cancel m 1
          rw [this]; ring
      omega
  have hreal : (2 : ℝ) * ∑ i : Fin (Fintype.card P), ((i.val + 1 : ℕ) : ℝ) =
      (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) + 1) := by
    exact_mod_cast hnat
  linarith

lemma sum_expRank :
    ∑ x : P, expRank P x = (Fintype.card P : ℝ) * ((Fintype.card P : ℝ) + 1) / 2 := by
  simp only [expRank, expect, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [sum_rank]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ((linExtCard P : ℝ) * ((Fintype.card P : ℝ) * ((Fintype.card P : ℝ) + 1) / 2)) /
      (linExtCard P : ℝ) = _
  rw [mul_div_cancel_left₀ _ (linExtCard_ne_zero P)]

/-- Expected rank equality `h_x = 1 + ∑_{y ≠ x} Pr(y ◁ x)`. -/
lemma expRank_eq_one_add_sum_probLt [DecidableEq P] (x : P) :
    expRank P x = 1 + ∑ y ∈ Finset.univ.erase x, probLt P y x := by
  classical
  have hpt : ∀ f : LinExt P,
      (rank f x : ℝ) = 1 + ∑ y ∈ Finset.univ.erase x, if f.1 y < f.1 x then (1 : ℝ) else 0 := by
    intro f
    have hcard : (Finset.univ.filter (fun y : P => f.1 y < f.1 x)).card = (f.1 x).val := by
      have hbij : (Finset.univ.filter (fun y : P => f.1 y < f.1 x)).card =
          (Finset.range (f.1 x).val).card := by
        refine Finset.card_bij (fun y _ => (f.1 y).val) ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          exact Finset.mem_range.mpr (Fin.lt_def.mp hy)
        · intro y1 _ y2 _ heq
          exact f.1.injective (Fin.ext heq)
        · intro k hk
          have hlt := Finset.mem_range.mp hk
          have hltP : k < Fintype.card P := lt_trans hlt (f.1 x).isLt
          refine ⟨f.1.symm ⟨k, hltP⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
          exact Fin.lt_def.mpr hlt
      rw [hbij, Finset.card_range]
    have herase : (Finset.univ.erase x).filter (fun y : P => f.1 y < f.1 x) =
        Finset.univ.filter (fun y : P => f.1 y < f.1 x) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun hxy => by subst hxy; exact lt_irrefl _ h, h⟩⟩
    rw [Finset.sum_boole, herase, hcard]
    simp only [rank, Nat.cast_add, Nat.cast_one]
    ring
  simp only [expRank, hpt, probLt]
  have hpr : ∀ y : P, prob P (fun f => f.1 y < f.1 x) =
      expect P (fun f => if f.1 y < f.1 x then (1 : ℝ) else 0) := fun y => prob_eq_expect _
  simp_rw [hpr]
  simp only [expect, Finset.sum_add_distrib, add_div]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  change (linExtCard P : ℝ) / (linExtCard P : ℝ) + _ = _
  rw [div_self (linExtCard_ne_zero P)]
  congr 1
  rw [Finset.sum_comm, Finset.sum_div]

end ExpectAPI

section AdjacentSwap

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- Swapping two incomparable elements `x, y` that are adjacent in `f` (`f y = f x + 1`)
    produces a valid linear extension with `f' x = f' y + 1`. -/
noncomputable def swapAdjacent (f : LinExt P) {x y : P} (hxy : ¬ (x ≤ y)) (hyx : ¬ (y ≤ x))
    (hadj : rank f y = rank f x + 1) : LinExt P := by
  classical
  refine ⟨(Equiv.swap x y).trans f.1, ?_⟩
  intro u v huv
  simp only [Equiv.trans_apply]
  have hfx_lt_fy : f.1 x < f.1 y := by
    rw [← rank_lt_rank_iff]; omega
  have hno_between : ∀ w : P, f.1 x < f.1 w → f.1 w < f.1 y → False := by
    intro w h1 h2
    rw [← rank_lt_rank_iff] at h1 h2
    omega
  by_cases hu_x : u = x
  · subst hu_x
    have hv_y : v ≠ y := fun h => hxy (h ▸ le_of_lt huv)
    have hv_x : v ≠ u := ne_of_gt huv
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hv_x hv_y]
    have h1 : f.1 u < f.1 v := f.2 huv
    have hne_fy : f.1 v ≠ f.1 y := fun h => hv_y (f.1.injective h)
    by_contra hle
    have hlt : f.1 v < f.1 y := lt_of_le_of_ne (not_lt.mp hle) hne_fy
    exact hno_between v h1 hlt
  · by_cases hu_y : u = y
    · subst hu_y
      have hv_x : v ≠ x := fun h => hyx (h ▸ le_of_lt huv)
      have hv_y : v ≠ u := ne_of_gt huv
      simp only [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hv_x hv_y]
      exact lt_trans hfx_lt_fy (f.2 huv)
    · simp only [Equiv.swap_apply_of_ne_of_ne hu_x hu_y]
      by_cases hv_x : v = x
      · subst hv_x
        simp only [Equiv.swap_apply_left]
        exact lt_trans (f.2 huv) hfx_lt_fy
      · by_cases hv_y : v = y
        · subst hv_y
          simp only [Equiv.swap_apply_right]
          have h1 : f.1 u < f.1 v := f.2 huv
          have hne_fx : f.1 u ≠ f.1 x := fun h => hu_x (f.1.injective h)
          by_contra hle
          have hlt : f.1 x < f.1 u := lt_of_le_of_ne (not_lt.mp hle) hne_fx.symm
          exact hno_between u hlt h1
        · simp only [Equiv.swap_apply_of_ne_of_ne hv_x hv_y]
          exact f.2 huv

lemma swapAdjacent_apply (f : LinExt P) {x y : P} (hxy : ¬ (x ≤ y)) (hyx : ¬ (y ≤ x))
    (hadj : rank f y = rank f x + 1) (z : P) :
    letI := Classical.decEq P
    (swapAdjacent f hxy hyx hadj).1 z = f.1 (Equiv.swap x y z) := rfl

lemma prob_adj_symm {x y : P} (hxy : ¬ (x ≤ y)) (hyx : ¬ (y ≤ x)) :
    prob P (fun f => rank f y = rank f x + 1) = prob P (fun f => rank f x = rank f y + 1) := by
  classical
  refine prob_eq_of_equiv
    { toFun := fun ⟨f, hf⟩ => ⟨swapAdjacent f hxy hyx hf, by
        unfold rank
        rw [swapAdjacent_apply, swapAdjacent_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hf⟩
      invFun := fun ⟨f, hf⟩ => ⟨swapAdjacent f hyx hxy hf, by
        unfold rank
        rw [swapAdjacent_apply, swapAdjacent_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact hf⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; ext z
        rw [swapAdjacent_apply, swapAdjacent_apply, Equiv.swap_comm, Equiv.swap_apply_self]
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; ext z
        rw [swapAdjacent_apply, swapAdjacent_apply, Equiv.swap_comm, Equiv.swap_apply_self] }

/-- For any incomparable pair `x, y`, there exists a linear extension with `rank f y = rank f x + 1`. -/
lemma exists_linExt_adj {x y : P} (hxy : ¬ (x ≤ y)) (hyx : ¬ (y ≤ x)) :
    ∃ f : LinExt P, rank f y = rank f x + 1 := by
  classical
  let D := { u : P // u < x ∨ u < y }
  let R := { u : P // ¬ (u ≤ x) ∧ ¬ (u ≤ y) }
  obtain ⟨fD⟩ := linExt_nonempty D
  obtain ⟨fR⟩ := linExt_nonempty R
  have hneq : x ≠ y := fun h => hxy (h ▸ le_refl x)
  let kD := Fintype.card D
  let kR := Fintype.card R
  have hpart : ∀ u : P, (u < x ∨ u < y) ∨ u = x ∨ u = y ∨ (¬ (u ≤ x) ∧ ¬ (u ≤ y)) := by
    intro u
    by_cases h1 : u ≤ x
    · rcases eq_or_lt_of_le h1 with rfl | hlt
      · right; left; rfl
      · left; left; exact hlt
    · by_cases h2 : u ≤ y
      · rcases eq_or_lt_of_le h2 with rfl | hlt
        · right; right; left; rfl
        · left; right; exact hlt
      · right; right; right; exact ⟨h1, h2⟩
  let toSum : P → D ⊕ Unit ⊕ Unit ⊕ R := fun u =>
    if h1 : u < x ∨ u < y then Sum.inl ⟨u, h1⟩
    else if h2 : u = x then Sum.inr (Sum.inl ())
    else if h3 : u = y then Sum.inr (Sum.inr (Sum.inl ()))
    else Sum.inr (Sum.inr (Sum.inr ⟨u, by
      rcases hpart u with h | rfl | rfl | h
      · exact (h1 h).elim
      · exact (h2 rfl).elim
      · exact (h3 rfl).elim
      · exact h⟩))
  let fromSum : D ⊕ Unit ⊕ Unit ⊕ R → P
    | Sum.inl d => d.1
    | Sum.inr (Sum.inl ()) => x
    | Sum.inr (Sum.inr (Sum.inl ())) => y
    | Sum.inr (Sum.inr (Sum.inr r)) => r.1
  have hx_notD : ¬ (x < x ∨ x < y) := by
    rintro (h | h); exact lt_irrefl _ h; exact hxy (le_of_lt h)
  have hy_notD : ¬ (y < x ∨ y < y) := by
    rintro (h | h); exact hyx (le_of_lt h); exact lt_irrefl _ h
  let eSum : P ≃ D ⊕ Unit ⊕ Unit ⊕ R :=
    { toFun := toSum
      invFun := fromSum
      left_inv := fun u => by
        dsimp [toSum, fromSum]
        split_ifs with h1 h2 h3
        · rfl
        · exact h2.symm
        · exact h3.symm
        · rfl
      right_inv := fun s => by
        rcases s with ⟨u, hu⟩ | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | ⟨u, hu⟩
        · dsimp [toSum, fromSum]; simp only [hu, ↓reduceDIte]
        · dsimp [toSum, fromSum]; simp only [hx_notD, ↓reduceDIte]
        · dsimp [toSum, fromSum]; simp only [hy_notD, hneq.symm, ↓reduceDIte]
        · have hnotD : ¬ (u < x ∨ u < y) := by
            rintro (h | h); exact hu.1 (le_of_lt h); exact hu.2 (le_of_lt h)
          have hnx : u ≠ x := fun h => hu.1 (h ▸ le_refl x)
          have hny : u ≠ y := fun h => hu.2 (h ▸ le_refl y)
          dsimp [toSum, fromSum]; simp only [hnotD, hnx, hny, ↓reduceDIte] }
  have hcard : Fintype.card P = kD + 2 + kR := by
    have := Fintype.card_congr eSum
    simp only [Fintype.card_sum, Fintype.card_unit] at this
    dsimp [kD, kR]
    omega
  let toFin : D ⊕ Unit ⊕ Unit ⊕ R ≃ Fin (kD + 2 + kR) :=
    { toFun := fun s => match s with
        | Sum.inl d => ⟨(fD.1 d).val, by have := (fD.1 d).isLt; omega⟩
        | Sum.inr (Sum.inl ()) => ⟨kD, by omega⟩
        | Sum.inr (Sum.inr (Sum.inl ())) => ⟨kD + 1, by omega⟩
        | Sum.inr (Sum.inr (Sum.inr r)) => ⟨kD + 2 + (fR.1 r).val, by have := (fR.1 r).isLt; omega⟩
      invFun := fun i =>
        if h1 : i.val < kD then Sum.inl (fD.1.symm ⟨i.val, h1⟩)
        else if h2 : i.val = kD then Sum.inr (Sum.inl ())
        else if h3 : i.val = kD + 1 then Sum.inr (Sum.inr (Sum.inl ()))
        else Sum.inr (Sum.inr (Sum.inr (fR.1.symm ⟨i.val - (kD + 2), by have := i.isLt; omega⟩)))
      left_inv := fun s => by
        rcases s with d | ⟨⟨⟩⟩ | ⟨⟨⟩⟩ | r
        · have hlt : (fD.1 d).val < kD := (fD.1 d).isLt
          simp [hlt]
        · simp
        · simp
        · have hge : ¬ (kD + 2 + (fR.1 r).val < kD) := by omega
          have hne1 : kD + 2 + (fR.1 r).val ≠ kD := by omega
          have hne2 : kD + 2 + (fR.1 r).val ≠ kD + 1 := by omega
          simp [hge, hne1, hne2]
      right_inv := fun i => by
        dsimp
        split_ifs with h1 h2 h3
        · ext; simp
        · ext; simp [h2]
        · ext; simp [h3]
        · ext; dsimp; simp; omega }
  let g : P ≃ Fin (Fintype.card P) := (eSum.trans toFin).trans (finCongr hcard.symm)
  have hgval : ∀ z : P, (g z).val = (toFin (toSum z)).val := fun z => by
    simp [g, eSum]
  have hg : IsLinExt g := by
    intro u v huv
    rw [Fin.lt_def, hgval u, hgval v]
    by_cases huD : u < x ∨ u < y
    · by_cases hvD : v < x ∨ v < y
      · simp only [toSum, huD, hvD, ↓reduceDIte]
        exact Fin.lt_def.mp (fD.2 (show (⟨u, huD⟩ : D) < ⟨v, hvD⟩ from huv))
      · have hlt : (fD.1 ⟨u, huD⟩).val < kD := (fD.1 ⟨u, huD⟩).isLt
        dsimp [toSum]
        simp only [huD, hvD, ↓reduceDIte]
        split_ifs <;> dsimp [toFin] <;> omega
    · by_cases hvD : v < x ∨ v < y
      · exfalso
        rcases hvD with hvx | hvy
        · exact huD (Or.inl (lt_trans huv hvx))
        · exact huD (Or.inr (lt_trans huv hvy))
      · dsimp [toSum]
        simp only [huD, hvD, ↓reduceDIte]
        by_cases hux : u = x
        · subst hux
          have hvx : v ≠ u := ne_of_gt huv
          have hvy : v ≠ y := fun h => hxy (h ▸ le_of_lt huv)
          simp only [↓reduceDIte, hvx, hvy, toFin, Equiv.coe_fn_mk]
          omega
        · by_cases huy : u = y
          · subst huy
            have hvx : v ≠ x := fun h => hyx (h ▸ le_of_lt huv)
            have hvy : v ≠ u := ne_of_gt huv
            simp only [hux, ↓reduceDIte, hvx, hvy, toFin, Equiv.coe_fn_mk]
            omega
          · have hvx : v ≠ x := fun h => huD (Or.inl (h ▸ huv))
            have hvy : v ≠ y := fun h => huD (Or.inr (h ▸ huv))
            have huR : ¬ (u ≤ x) ∧ ¬ (u ≤ y) := by
              rcases hpart u with h | rfl | rfl | h
              · exact (huD h).elim
              · exact (hux rfl).elim
              · exact (huy rfl).elim
              · exact h
            have hvR : ¬ (v ≤ x) ∧ ¬ (v ≤ y) := by
              rcases hpart v with h | rfl | rfl | h
              · exact (hvD h).elim
              · exact (hvx rfl).elim
              · exact (hvy rfl).elim
              · exact h
            simp only [hux, huy, hvx, hvy, ↓reduceDIte, toFin, Equiv.coe_fn_mk]
            have hltR : (fR.1 ⟨u, huR⟩).val < (fR.1 ⟨v, hvR⟩).val :=
              Fin.lt_def.mp (fR.2 (show (⟨u, huR⟩ : R) < ⟨v, hvR⟩ from huv))
            omega
  refine ⟨⟨g, hg⟩, ?_⟩
  unfold rank
  rw [hgval y, hgval x]
  dsimp [toSum]
  simp only [hy_notD, hx_notD, hneq.symm, ↓reduceDIte, toFin, Equiv.coe_fn_mk]

lemma prob_adj_pos {x y : P} (hxy : ¬ (x ≤ y)) (hyx : ¬ (y ≤ x)) :
    0 < prob P (fun f => rank f y = rank f x + 1) := by
  classical
  rw [prob_eq_card_div]
  apply div_pos _ (linExtCard_pos_real P)
  obtain ⟨f, hf⟩ := exists_linExt_adj hxy hyx
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf⟩⟩)

lemma probLt_pos_of_incomp {x y : P} (hxy : ¬ (x ≤ y)) (hyx : ¬ (y ≤ x)) :
    0 < probLt P x y := by
  have hpos := prob_adj_pos hxy hyx
  have hle : prob P (fun f => rank f y = rank f x + 1) ≤ probLt P x y := by
    apply prob_mono
    intro f hf
    rw [← rank_lt_rank_iff]
    omega
  linarith

end AdjacentSwap

section OrderIsoAndDual

/-- Order isomorphism induces a bijection on linear extensions. -/
def linExtEquivOfOrderIso {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : P ≃o Q) : LinExt P ≃ LinExt Q :=
  let hcard : Fintype.card P = Fintype.card Q := Fintype.card_congr e.toEquiv
  { toFun := fun f =>
      ⟨(e.toEquiv.symm.trans f.1).trans (finCongr hcard), by
        intro x y hxy
        have hlt : e.symm x < e.symm y := e.symm.strictMono hxy
        exact f.2 hlt⟩
    invFun := fun g =>
      ⟨(e.toEquiv.trans g.1).trans (finCongr hcard.symm), by
        intro x y hxy
        exact g.2 (e.strictMono hxy)⟩
    left_inv := fun f => by ext x; simp
    right_inv := fun g => by ext x; simp }

lemma linExtCard_of_orderIso {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : P ≃o Q) :
    linExtCard P = linExtCard Q :=
  Fintype.card_congr (linExtEquivOfOrderIso e)

lemma expRank_of_orderIso {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : P ≃o Q) (x : P) :
    expRank Q (e x) = expRank P x := by
  simp only [expRank, expect]
  rw [← linExtCard_of_orderIso e]
  congr 1
  refine (Fintype.sum_equiv (linExtEquivOfOrderIso e) _ _ ?_).symm
  intro f
  simp [linExtEquivOfOrderIso, rank]

lemma probLt_of_orderIso {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : P ≃o Q) (x y : P) :
    probLt Q (e x) (e y) = probLt P x y := by
  classical
  rw [probLt, probLt, prob_eq_expect, prob_eq_expect]
  simp only [expect]
  rw [← linExtCard_of_orderIso e]
  congr 1
  refine (Fintype.sum_equiv (linExtEquivOfOrderIso e) _ _ ?_).symm
  intro f
  have hiff : (linExtEquivOfOrderIso e f).1 (e x) < (linExtEquivOfOrderIso e f).1 (e y) ↔
      f.1 x < f.1 y := by
    rw [Fin.lt_def, Fin.lt_def]
    simp [linExtEquivOfOrderIso]
  by_cases h : f.1 x < f.1 y
  · have h' : (linExtEquivOfOrderIso e f).1 (e x) < (linExtEquivOfOrderIso e f).1 (e y) := hiff.mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ ((linExtEquivOfOrderIso e f).1 (e x) < (linExtEquivOfOrderIso e f).1 (e y)) :=
      fun hh => h (hiff.mp hh)
    simp only [h, h', ↓reduceIte]

lemma pairBalance_of_orderIso {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : P ≃o Q) (x y : P) :
    pairBalance Q (e x) (e y) = pairBalance P x y := by
  simp [pairBalance, probLt_of_orderIso]

lemma neighborBalance_of_orderIso {P Q : Type*} [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (e : P ≃o Q) (σ : Fin (Fintype.card P) ≃ P) :
    let hcard : Fintype.card P = Fintype.card Q := Fintype.card_congr e.toEquiv
    neighborBalance Q ((finCongr hcard.symm).trans (σ.trans e.toEquiv)) =
      neighborBalance P σ := by
  intro hcard
  unfold neighborBalance
  by_cases h : 1 < Fintype.card P
  · have hQ : 1 < Fintype.card Q := hcard ▸ h
    simp only [hQ, h, ↓reduceDIte]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      let j : Fin (Fintype.card P - 1) := ⟨i.val, by omega⟩
      have he1 : ((finCongr hcard.symm).trans (σ.trans e.toEquiv)) ⟨i.val, by omega⟩ =
          e (σ ⟨j.val, by omega⟩) := rfl
      have he2 : ((finCongr hcard.symm).trans (σ.trans e.toEquiv)) ⟨i.val + 1, by omega⟩ =
          e (σ ⟨j.val + 1, by omega⟩) := rfl
      rw [he1, he2, pairBalance_of_orderIso]
      exact Finset.le_sup'
        (f := fun k : Fin (Fintype.card P - 1) =>
          pairBalance P (σ ⟨k.val, by omega⟩) (σ ⟨k.val + 1, by omega⟩))
        (Finset.mem_univ j)
    · apply Finset.sup'_le
      intro i _
      let j : Fin (Fintype.card Q - 1) := ⟨i.val, by omega⟩
      have he1 : ((finCongr hcard.symm).trans (σ.trans e.toEquiv)) ⟨j.val, by omega⟩ =
          e (σ ⟨i.val, by omega⟩) := rfl
      have he2 : ((finCongr hcard.symm).trans (σ.trans e.toEquiv)) ⟨j.val + 1, by omega⟩ =
          e (σ ⟨i.val + 1, by omega⟩) := rfl
      have hle := Finset.le_sup'
        (f := fun k : Fin (Fintype.card Q - 1) =>
          pairBalance Q (((finCongr hcard.symm).trans (σ.trans e.toEquiv)) ⟨k.val, by omega⟩)
            (((finCongr hcard.symm).trans (σ.trans e.toEquiv)) ⟨k.val + 1, by omega⟩))
        (Finset.mem_univ j)
      rw [he1, he2, pairBalance_of_orderIso] at hle
      exact hle
  · have hQ : ¬ (1 < Fintype.card Q) := by omega
    simp only [hQ, h, ↓reduceDIte]

/-- Reversal bijection on `Fin n`. -/
def finRev (n : ℕ) : Fin n ≃ Fin n :=
  { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
    invFun := fun i => ⟨n - 1 - i.val, by omega⟩
    left_inv := fun i => by ext; dsimp; omega
    right_inv := fun i => by ext; dsimp; omega }

/-- Dual poset reversal bijection `LinExt P ≃ LinExt Pᵒᵈ`. -/
def linExtDual (P : Type*) [Fintype P] [PartialOrder P] : LinExt P ≃ LinExt Pᵒᵈ :=
  let n := Fintype.card P
  let hcard : Fintype.card P = Fintype.card Pᵒᵈ := by simp
  { toFun := fun f =>
      ⟨((OrderDual.ofDual.trans f.1).trans (finRev n)).trans (finCongr hcard), by
        intro x y hxy
        have hlt : OrderDual.ofDual y < OrderDual.ofDual x := hxy
        have hfl := f.2 hlt
        rw [Fin.lt_def] at hfl ⊢
        show n - 1 - (f.1 (OrderDual.ofDual x)).val < n - 1 - (f.1 (OrderDual.ofDual y)).val
        have hx := (f.1 (OrderDual.ofDual x)).isLt
        have hy := (f.1 (OrderDual.ofDual y)).isLt
        omega⟩
    invFun := fun g =>
      ⟨((OrderDual.toDual.trans g.1).trans (finCongr hcard.symm)).trans (finRev n), by
        intro x y hxy
        have hlt : OrderDual.toDual y < OrderDual.toDual x := hxy
        have hgl := g.2 hlt
        rw [Fin.lt_def] at hgl ⊢
        show n - 1 - (g.1 (OrderDual.toDual x)).val < n - 1 - (g.1 (OrderDual.toDual y)).val
        have hx := (g.1 (OrderDual.toDual x)).isLt
        have hy := (g.1 (OrderDual.toDual y)).isLt
        omega⟩
    left_inv := fun f => by
      ext x
      have hx := (f.1 x).isLt
      show n - 1 - (n - 1 - (f.1 x).val) = (f.1 x).val
      omega
    right_inv := fun g => by
      ext x
      have hx := (g.1 x).isLt
      show n - 1 - (n - 1 - (g.1 x).val) = (g.1 x).val
      omega }

lemma linExtCard_dual (P : Type*) [Fintype P] [PartialOrder P] :
    linExtCard Pᵒᵈ = linExtCard P :=
  (Fintype.card_congr (linExtDual P)).symm

lemma expRank_dual (P : Type*) [Fintype P] [PartialOrder P] (x : P) :
    expRank Pᵒᵈ (OrderDual.toDual x) = (Fintype.card P : ℝ) + 1 - expRank P x := by
  have hsum : ∀ f : LinExt P,
      (rank (linExtDual P f) (OrderDual.toDual x) : ℝ) =
        (Fintype.card P : ℝ) + 1 - (rank f x : ℝ) := by
    intro f
    have hx := (f.1 x).isLt
    have hnat : rank (linExtDual P f) (OrderDual.toDual x) + rank f x = Fintype.card P + 1 := by
      show (Fintype.card P - 1 - (f.1 x).val + 1) + ((f.1 x).val + 1) = Fintype.card P + 1
      omega
    have hreal : (rank (linExtDual P f) (OrderDual.toDual x) : ℝ) + (rank f x : ℝ) =
        (Fintype.card P : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  simp only [expRank, expect, linExtCard_dual]
  have heq : ∑ g : LinExt Pᵒᵈ, (rank g (OrderDual.toDual x) : ℝ) =
      ∑ f : LinExt P, ((Fintype.card P : ℝ) + 1 - (rank f x : ℝ)) := by
    refine (Fintype.sum_equiv (linExtDual P) _ _ (fun f => (hsum f).symm)).symm
  rw [heq, Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change ((linExtCard P : ℝ) * ((Fintype.card P : ℝ) + 1)) / (linExtCard P : ℝ) - _ = _
  rw [mul_div_cancel_left₀ _ (linExtCard_ne_zero P)]

lemma probLt_dual (P : Type*) [Fintype P] [PartialOrder P] (x y : P) :
    probLt Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) = probLt P y x := by
  classical
  rw [probLt, probLt, prob_eq_expect, prob_eq_expect]
  simp only [expect, linExtCard_dual]
  congr 1
  refine (Fintype.sum_equiv (linExtDual P) _ _ ?_).symm
  intro f
  have hiff : (linExtDual P f).1 (OrderDual.toDual x) < (linExtDual P f).1 (OrderDual.toDual y) ↔
      f.1 y < f.1 x := by
    rw [Fin.lt_def, Fin.lt_def]
    show (Fintype.card P - 1 - (f.1 x).val < Fintype.card P - 1 - (f.1 y).val) ↔
      (f.1 y).val < (f.1 x).val
    have hx := (f.1 x).isLt
    have hy := (f.1 y).isLt
    omega
  by_cases h : f.1 y < f.1 x
  · have h' : (linExtDual P f).1 (OrderDual.toDual x) < (linExtDual P f).1 (OrderDual.toDual y) :=
      hiff.mpr h
    simp only [h, h', ↓reduceIte]
  · have h' : ¬ ((linExtDual P f).1 (OrderDual.toDual x) < (linExtDual P f).1 (OrderDual.toDual y)) :=
      fun hh => h (hiff.mp hh)
    simp only [h, h', ↓reduceIte]

lemma pairBalance_dual (P : Type*) [Fintype P] [PartialOrder P] (x y : P) :
    pairBalance Pᵒᵈ (OrderDual.toDual x) (OrderDual.toDual y) = pairBalance P x y := by
  rw [pairBalance, probLt_dual, probLt_dual, min_comm]
  rfl

/-- Reversing an expected-rank ordering gives an expected-rank ordering of `Pᵒᵈ` with the
    exact same neighbor balance. -/
def dualOrder {P : Type*} [Fintype P] [PartialOrder P] (σ : Fin (Fintype.card P) ≃ P) :
    Fin (Fintype.card Pᵒᵈ) ≃ Pᵒᵈ :=
  ((finCongr (by simp : Fintype.card Pᵒᵈ = Fintype.card P)).trans (finRev (Fintype.card P))).trans
    (σ.trans OrderDual.toDual)

lemma isExpectedRankOrder_dual {P : Type*} [Fintype P] [PartialOrder P]
    {σ : Fin (Fintype.card P) ≃ P} (hσ : IsExpectedRankOrder P σ) :
    IsExpectedRankOrder Pᵒᵈ (dualOrder σ) := by
  intro i j hij
  simp only [dualOrder, Equiv.trans_apply, expRank_dual]
  have hle : finRev (Fintype.card P) (finCongr (by simp) j) ≤
      finRev (Fintype.card P) (finCongr (by simp) i) := by
    rw [Fin.le_def]
    have hi := i.isLt
    have hj := j.isLt
    have hcard : Fintype.card Pᵒᵈ = Fintype.card P := by simp
    show Fintype.card P - 1 - j.val ≤ Fintype.card P - 1 - i.val
    rw [Fin.le_def] at hij
    omega
  linarith [hσ hle]

lemma neighborBalance_dual {P : Type*} [Fintype P] [PartialOrder P]
    (σ : Fin (Fintype.card P) ≃ P) :
    neighborBalance Pᵒᵈ (dualOrder σ) = neighborBalance P σ := by
  unfold neighborBalance
  have hcard : Fintype.card Pᵒᵈ = Fintype.card P := by simp
  by_cases h : 1 < Fintype.card P
  · have h' : 1 < Fintype.card Pᵒᵈ := hcard.symm ▸ h
    simp only [h', h, ↓reduceDIte]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i _
      have hi : i.val < Fintype.card P - 1 := by omega
      let j : Fin (Fintype.card P - 1) := ⟨Fintype.card P - 2 - i.val, by omega⟩
      have h1 : (dualOrder σ ⟨i.val, by omega⟩) =
          OrderDual.toDual (σ ⟨j.val + 1, by omega⟩) := by
        simp only [dualOrder, finRev, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply]
        congr 1; apply congrArg σ; ext; simp only [Fin.val_cast, j]; omega
      have h2 : (dualOrder σ ⟨i.val + 1, by omega⟩) =
          OrderDual.toDual (σ ⟨j.val, by omega⟩) := by
        simp only [dualOrder, finRev, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply]
        congr 1; apply congrArg σ; ext; simp only [Fin.val_cast, j]; omega
      rw [h1, h2, pairBalance_dual, pairBalance_comm]
      exact Finset.le_sup'
        (f := fun k : Fin (Fintype.card P - 1) =>
          pairBalance P (σ ⟨k.val, by omega⟩) (σ ⟨k.val + 1, by omega⟩))
        (Finset.mem_univ j)
    · apply Finset.sup'_le
      intro i _
      have hi : i.val < Fintype.card P - 1 := i.isLt
      let j : Fin (Fintype.card Pᵒᵈ - 1) := ⟨Fintype.card P - 2 - i.val, by omega⟩
      have h1 : (dualOrder σ ⟨j.val, by omega⟩) =
          OrderDual.toDual (σ ⟨i.val + 1, by omega⟩) := by
        simp only [dualOrder, finRev, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply]
        congr 1; apply congrArg σ; ext; simp only [Fin.val_cast, j]; omega
      have h2 : (dualOrder σ ⟨j.val + 1, by omega⟩) =
          OrderDual.toDual (σ ⟨i.val, by omega⟩) := by
        simp only [dualOrder, finRev, Equiv.trans_apply, Equiv.coe_fn_mk, finCongr_apply]
        congr 1; apply congrArg σ; ext; simp only [Fin.val_cast, j]; omega
      have hle := Finset.le_sup'
        (f := fun k : Fin (Fintype.card Pᵒᵈ - 1) =>
          pairBalance Pᵒᵈ (dualOrder σ ⟨k.val, by omega⟩)
            (dualOrder σ ⟨k.val + 1, by omega⟩))
        (Finset.mem_univ j)
      rw [h1, h2, pairBalance_dual, pairBalance_comm] at hle
      exact hle
  · have h' : ¬ (1 < Fintype.card Pᵒᵈ) := by omega
    simp only [h', h, ↓reduceDIte]

end OrderIsoAndDual

section OrdinalSum

/-- Ordinal sum `P ⊕ₒ Q`: every element of `P` sits strictly below every element of `Q`. -/
structure OrdSum (P Q : Type*) where
  val : P ⊕ Q
deriving DecidableEq

instance instFintypeOrdSum (P Q : Type*) [Fintype P] [Fintype Q] :
    Fintype (OrdSum P Q) :=
  Fintype.ofEquiv (P ⊕ Q) ⟨OrdSum.mk, OrdSum.val, fun _ => rfl, fun _ => rfl⟩

lemma card_ordSum (P Q : Type*) [Fintype P] [Fintype Q] :
    Fintype.card (OrdSum P Q) = Fintype.card P + Fintype.card Q := by
  have := Fintype.card_congr (⟨OrdSum.mk, OrdSum.val, fun _ => rfl, fun _ => rfl⟩ :
    (P ⊕ Q) ≃ OrdSum P Q)
  simpa using this.symm

instance instPartialOrderOrdSum (P Q : Type*) [PartialOrder P] [PartialOrder Q] :
    PartialOrder (OrdSum P Q) where
  le a b := match a.val, b.val with
    | Sum.inl p1, Sum.inl p2 => p1 ≤ p2
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => False
    | Sum.inr q1, Sum.inr q2 => q1 ≤ q2
  le_refl a := by cases a with | mk v => cases v <;> simp
  le_trans a b c := by
    cases a with | mk va => cases b with | mk vb => cases c with | mk vc =>
      cases va <;> cases vb <;> cases vc
      · exact fun h1 h2 => le_trans h1 h2
      · exact fun _ _ => trivial
      · exact fun _ h2 => h2.elim
      · exact fun _ _ => trivial
      · exact fun h1 _ => h1.elim
      · exact fun h1 _ => h1.elim
      · exact fun _ h2 => h2.elim
      · exact fun h1 h2 => le_trans h1 h2
  le_antisymm a b := by
    cases a with | mk va => cases b with | mk vb =>
      cases va <;> cases vb
      · exact fun h1 h2 => congrArg (fun x => OrdSum.mk (Sum.inl x)) (le_antisymm h1 h2)
      · exact fun _ h2 => h2.elim
      · exact fun h1 _ => h1.elim
      · exact fun h1 h2 => congrArg (fun x => OrdSum.mk (Sum.inr x)) (le_antisymm h1 h2)

lemma ordSum_lt_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q] (a b : OrdSum P Q) :
    a < b ↔ match a.val, b.val with
      | Sum.inl p1, Sum.inl p2 => p1 < p2
      | Sum.inl _, Sum.inr _ => True
      | Sum.inr _, Sum.inl _ => False
      | Sum.inr q1, Sum.inr q2 => q1 < q2 := by
  rw [lt_iff_le_not_ge]
  cases a with | mk va => cases b with | mk vb =>
    cases va with
    | inl p1 => cases vb with
      | inl p2 => exact (lt_iff_le_not_ge (a := p1) (b := p2)).symm
      | inr q2 => simp [LE.le]
    | inr q1 => cases vb with
      | inl p2 => simp [LE.le]
      | inr q2 => exact (lt_iff_le_not_ge (a := q1) (b := q2)).symm

/-- Linear extensions of an ordinal sum factor as products of linear extensions. -/
noncomputable def linExtOrdSum (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] :
    LinExt (OrdSum P Q) ≃ LinExt P × LinExt Q :=
  let nP := Fintype.card P
  let nQ := Fintype.card Q
  have hcard : Fintype.card (OrdSum P Q) = nP + nQ := card_ordSum P Q
  have hsplit : ∀ (f : LinExt (OrdSum P Q)),
      (∀ p : P, (f.1 ⟨Sum.inl p⟩).val < nP) ∧
      (∀ q : Q, nP ≤ (f.1 ⟨Sum.inr q⟩).val) := by
    intro f
    have hlt : ∀ (p : P) (q : Q), (f.1 ⟨Sum.inl p⟩).val < (f.1 ⟨Sum.inr q⟩).val := by
      intro p q
      exact Fin.lt_def.mp (f.2 ((ordSum_lt_iff ⟨Sum.inl p⟩ ⟨Sum.inr q⟩).mpr trivial))
    by_cases hQ : IsEmpty Q
    · constructor
      · intro p
        have h1 := (f.1 ⟨Sum.inl p⟩).isLt
        have hQ0 : nQ = 0 := Fintype.card_eq_zero
        omega
      · intro q; exact (hQ.false q).elim
    · rw [not_isEmpty_iff] at hQ
      by_cases hP : IsEmpty P
      · constructor
        · intro p; exact (hP.false p).elim
        · intro q; have hP0 : nP = 0 := Fintype.card_eq_zero; omega
      · rw [not_isEmpty_iff] at hP
        obtain ⟨pMax, _, hpMax⟩ := Finset.exists_max_image Finset.univ
          (fun p : P => (f.1 ⟨Sum.inl p⟩).val) Finset.univ_nonempty
        obtain ⟨qMin, _, hqMin⟩ := Finset.exists_min_image Finset.univ
          (fun q : Q => (f.1 ⟨Sum.inr q⟩).val) Finset.univ_nonempty
        have hMm : (f.1 ⟨Sum.inl pMax⟩).val < (f.1 ⟨Sum.inr qMin⟩).val := hlt pMax qMin
        have hcardP : nP ≤ (f.1 ⟨Sum.inl pMax⟩).val + 1 := by
          have hinj : Function.Injective (fun p : P =>
              (⟨(f.1 ⟨Sum.inl p⟩).val, Nat.lt_succ_of_le (hpMax p (Finset.mem_univ p))⟩ :
                Fin ((f.1 ⟨Sum.inl pMax⟩).val + 1))) := by
            intro p1 p2 heq
            have hv : (f.1 ⟨Sum.inl p1⟩).val = (f.1 ⟨Sum.inl p2⟩).val :=
              congrArg (fun a : Fin ((f.1 ⟨Sum.inl pMax⟩).val + 1) => a.val) heq
            have := f.1.injective (Fin.ext hv)
            simpa using this
          simpa [nP] using Fintype.card_le_of_injective _ hinj
        have hcardQ : nQ ≤ nP + nQ - (f.1 ⟨Sum.inr qMin⟩).val := by
          have hinj : Function.Injective (fun q : Q =>
              (⟨(f.1 ⟨Sum.inr q⟩).val - (f.1 ⟨Sum.inr qMin⟩).val, by
                have h1 := (f.1 ⟨Sum.inr q⟩).isLt
                have h2 := hqMin q (Finset.mem_univ q)
                omega⟩ : Fin (nP + nQ - (f.1 ⟨Sum.inr qMin⟩).val))) := by
            intro q1 q2 heq
            have h1 := hqMin q1 (Finset.mem_univ q1)
            have h2 := hqMin q2 (Finset.mem_univ q2)
            have hsub : (f.1 ⟨Sum.inr q1⟩).val - (f.1 ⟨Sum.inr qMin⟩).val =
                (f.1 ⟨Sum.inr q2⟩).val - (f.1 ⟨Sum.inr qMin⟩).val :=
              congrArg (fun a : Fin (nP + nQ - (f.1 ⟨Sum.inr qMin⟩).val) => a.val) heq
            have hval : f.1 ⟨Sum.inr q1⟩ = f.1 ⟨Sum.inr q2⟩ := Fin.ext (by omega)
            have := f.1.injective hval
            simpa using this
          simpa [nQ] using Fintype.card_le_of_injective _ hinj
        constructor
        · intro p; have := hpMax p (Finset.mem_univ p); omega
        · intro q; have := hqMin q (Finset.mem_univ q); omega
  { toFun := fun f =>
      let hsp := hsplit f
      let fP : P ≃ Fin nP := Equiv.ofBijective
        (fun p => ⟨(f.1 ⟨Sum.inl p⟩).val, hsp.1 p⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun p1 p2 heq => by
          have hv : (f.1 ⟨Sum.inl p1⟩).val = (f.1 ⟨Sum.inl p2⟩).val :=
            congrArg (fun a : Fin nP => a.val) heq
          have := f.1.injective (Fin.ext hv)
          simpa using this, by simp [nP]⟩)
      let fQ : Q ≃ Fin nQ := Equiv.ofBijective
        (fun q => ⟨(f.1 ⟨Sum.inr q⟩).val - nP, by
          have h1 := (f.1 ⟨Sum.inr q⟩).isLt
          have h2 := hsp.2 q
          omega⟩)
        ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun q1 q2 heq => by
          have h1 := hsp.2 q1
          have h2 := hsp.2 q2
          have hv : (f.1 ⟨Sum.inr q1⟩).val - nP = (f.1 ⟨Sum.inr q2⟩).val - nP :=
            congrArg (fun a : Fin nQ => a.val) heq
          have hval : f.1 ⟨Sum.inr q1⟩ = f.1 ⟨Sum.inr q2⟩ := Fin.ext (by omega)
          have := f.1.injective hval
          simpa using this, by simp [nQ]⟩)
      (⟨fP, fun p1 p2 hp => by
          have := f.2 ((ordSum_lt_iff ⟨Sum.inl p1⟩ ⟨Sum.inl p2⟩).mpr hp)
          exact Fin.lt_def.mp this⟩,
       ⟨fQ, fun q1 q2 hq => by
          have h1 := hsp.2 q1
          have h2 := hsp.2 q2
          have hlt : (f.1 ⟨Sum.inr q1⟩).val < (f.1 ⟨Sum.inr q2⟩).val :=
            Fin.lt_def.mp (f.2 ((ordSum_lt_iff ⟨Sum.inr q1⟩ ⟨Sum.inr q2⟩).mpr hq))
          rw [Fin.lt_def]
          show (f.1 ⟨Sum.inr q1⟩).val - nP < (f.1 ⟨Sum.inr q2⟩).val - nP
          omega⟩)
    invFun := fun fg =>
      let fP := fg.1
      let fQ := fg.2
      let g : OrdSum P Q ≃ Fin (Fintype.card (OrdSum P Q)) :=
        Equiv.ofBijective
          (fun s => match s.val with
            | Sum.inl p => ⟨(fP.1 p).val, by have := (fP.1 p).isLt; omega⟩
            | Sum.inr q => ⟨nP + (fQ.1 q).val, by have := (fQ.1 q).isLt; omega⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b heq => by
            cases a with | mk va => cases b with | mk vb =>
              cases va with
              | inl p1 => cases vb with
                | inl p2 =>
                  have hv : (fP.1 p1).val = (fP.1 p2).val :=
                    congrArg (fun a : Fin (Fintype.card (OrdSum P Q)) => a.val) heq
                  rw [fP.1.injective (Fin.ext hv)]
                | inr q2 =>
                  exfalso
                  have h1 := (fP.1 p1).isLt
                  have hv : (fP.1 p1).val = nP + (fQ.1 q2).val :=
                    congrArg (fun a : Fin (Fintype.card (OrdSum P Q)) => a.val) heq
                  omega
              | inr q1 => cases vb with
                | inl p2 =>
                  exfalso
                  have h2 := (fP.1 p2).isLt
                  have hv : nP + (fQ.1 q1).val = (fP.1 p2).val :=
                    congrArg (fun a : Fin (Fintype.card (OrdSum P Q)) => a.val) heq
                  omega
                | inr q2 =>
                  have hv : nP + (fQ.1 q1).val = nP + (fQ.1 q2).val :=
                    congrArg (fun a : Fin (Fintype.card (OrdSum P Q)) => a.val) heq
                  have hfq : fQ.1 q1 = fQ.1 q2 := Fin.ext (by omega)
                  rw [fQ.1.injective hfq],
            by simp⟩)
      ⟨g, fun a b hab => by
        rw [ordSum_lt_iff] at hab
        rw [Fin.lt_def]
        cases a with | mk va => cases b with | mk vb =>
          cases va with
          | inl p1 => cases vb with
            | inl p2 => exact Fin.lt_def.mp (fP.2 hab)
            | inr q2 =>
              have h1 := (fP.1 p1).isLt
              dsimp [g]; omega
          | inr q1 => cases vb with
            | inl p2 => exact hab.elim
            | inr q2 =>
              have hq := Fin.lt_def.mp (fQ.2 hab)
              dsimp [g]; omega⟩
    left_inv := fun f => by
      apply Subtype.ext; ext s
      cases s with | mk v => cases v with
      | inl p => rfl
      | inr q =>
        have h2 := (hsplit f).2 q
        show nP + ((f.1 ⟨Sum.inr q⟩).val - nP) = (f.1 ⟨Sum.inr q⟩).val
        omega
    right_inv := fun fg => by
      rcases fg with ⟨fP, fQ⟩
      refine Prod.ext ?_ ?_
      · apply Subtype.ext; ext p; rfl
      · apply Subtype.ext; ext q
        show (nP + (fQ.1 q).val) - nP = (fQ.1 q).val
        omega }

lemma linExtOrdSum_fst_val (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (f : LinExt (OrdSum P Q)) (p : P) :
    ((linExtOrdSum P Q f).1.1 p).val = (f.1 ⟨Sum.inl p⟩).val := by
  simp [linExtOrdSum]

lemma linExtOrdSum_snd_val (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (f : LinExt (OrdSum P Q)) (q : Q) :
    Fintype.card P + ((linExtOrdSum P Q f).2.1 q).val = (f.1 ⟨Sum.inr q⟩).val := by
  have h := (linExtOrdSum P Q).left_inv f
  have hv := congrArg (fun g : LinExt (OrdSum P Q) => (g.1 ⟨Sum.inr q⟩).val) h
  simpa [linExtOrdSum] using hv

lemma linExtCard_ordSum (P Q : Type*) [Fintype P] [PartialOrder P] [Fintype Q] [PartialOrder Q] :
    linExtCard (OrdSum P Q) = linExtCard P * linExtCard Q := by
  have := Fintype.card_congr (linExtOrdSum P Q)
  simpa [linExtCard] using this

lemma expRank_ordSum_inl (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (p : P) :
    expRank (OrdSum P Q) ⟨Sum.inl p⟩ = expRank P p := by
  simp only [expRank, expect, linExtCard_ordSum, Nat.cast_mul]
  have hsum : ∑ f : LinExt (OrdSum P Q), (rank f ⟨Sum.inl p⟩ : ℝ) =
      ∑ fg : LinExt P × LinExt Q, (rank fg.1 p : ℝ) := by
    refine Fintype.sum_equiv (linExtOrdSum P Q) _ _ ?_
    intro f
    simp [rank, linExtOrdSum_fst_val]
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, mul_comm]
  change ((∑ x : LinExt P, (rank x p : ℝ)) * (linExtCard Q : ℝ)) /
      ((linExtCard P : ℝ) * (linExtCard Q : ℝ)) = _
  rw [mul_div_mul_right _ _ (linExtCard_ne_zero Q)]

lemma expRank_ordSum_inr (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (q : Q) :
    expRank (OrdSum P Q) ⟨Sum.inr q⟩ = (Fintype.card P : ℝ) + expRank Q q := by
  simp only [expRank, expect, linExtCard_ordSum, Nat.cast_mul]
  have hsum : ∑ f : LinExt (OrdSum P Q), (rank f ⟨Sum.inr q⟩ : ℝ) =
      ∑ fg : LinExt P × LinExt Q, ((Fintype.card P : ℝ) + (rank fg.2 q : ℝ)) := by
    refine Fintype.sum_equiv (linExtOrdSum P Q) _ _ ?_
    intro f
    have hv := linExtOrdSum_snd_val P Q f q
    have hnat : rank f ⟨Sum.inr q⟩ = Fintype.card P + rank (linExtOrdSum P Q f).2 q := by
      unfold rank; omega
    exact_mod_cast hnat
  rw [hsum, Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_comm (Fintype.card (LinExt P) : ℝ)]
  change (((linExtCard Q : ℝ) * (Fintype.card P : ℝ) + ∑ x : LinExt Q, (rank x q : ℝ)) *
      (linExtCard P : ℝ)) / ((linExtCard P : ℝ) * (linExtCard Q : ℝ)) = _
  rw [mul_comm (linExtCard P : ℝ) (linExtCard Q : ℝ),
    mul_div_mul_right _ _ (linExtCard_ne_zero P), add_div,
    mul_div_cancel_left₀ _ (linExtCard_ne_zero Q)]

lemma probLt_ordSum_inl (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (p1 p2 : P) :
    probLt (OrdSum P Q) ⟨Sum.inl p1⟩ ⟨Sum.inl p2⟩ = probLt P p1 p2 := by
  classical
  rw [probLt, probLt, prob_eq_expect, prob_eq_expect]
  simp only [expect, linExtCard_ordSum, Nat.cast_mul]
  have hsum : ∑ f : LinExt (OrdSum P Q),
        (if f.1 ⟨Sum.inl p1⟩ < f.1 ⟨Sum.inl p2⟩ then (1 : ℝ) else 0) =
      ∑ fg : LinExt P × LinExt Q, (if fg.1.1 p1 < fg.1.1 p2 then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv (linExtOrdSum P Q) _ _ ?_
    intro f
    have hiff : f.1 ⟨Sum.inl p1⟩ < f.1 ⟨Sum.inl p2⟩ ↔
        (linExtOrdSum P Q f).1.1 p1 < (linExtOrdSum P Q f).1.1 p2 := by
      rw [Fin.lt_def, Fin.lt_def, linExtOrdSum_fst_val, linExtOrdSum_fst_val]
    by_cases h : f.1 ⟨Sum.inl p1⟩ < f.1 ⟨Sum.inl p2⟩
    · have h' : (linExtOrdSum P Q f).1.1 p1 < (linExtOrdSum P Q f).1.1 p2 := hiff.mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ ((linExtOrdSum P Q f).1.1 p1 < (linExtOrdSum P Q f).1.1 p2) :=
        fun hh => h (hiff.mpr hh)
      simp only [h, h', ↓reduceIte]
  rw [hsum, Fintype.sum_prod_type]
  have hinner : ∑ x : LinExt P, ∑ _y : LinExt Q, (if x.1 p1 < x.1 p2 then (1 : ℝ) else 0) =
      ∑ x : LinExt P, (linExtCard Q : ℝ) * (if x.1 p1 < x.1 p2 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  rw [hinner, ← Finset.mul_sum, mul_comm (linExtCard Q : ℝ)]
  rw [mul_div_mul_right _ _ (linExtCard_ne_zero Q)]

lemma probLt_ordSum_inr (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (q1 q2 : Q) :
    probLt (OrdSum P Q) ⟨Sum.inr q1⟩ ⟨Sum.inr q2⟩ = probLt Q q1 q2 := by
  classical
  rw [probLt, probLt, prob_eq_expect, prob_eq_expect]
  simp only [expect, linExtCard_ordSum, Nat.cast_mul]
  have hsum : ∑ f : LinExt (OrdSum P Q),
        (if f.1 ⟨Sum.inr q1⟩ < f.1 ⟨Sum.inr q2⟩ then (1 : ℝ) else 0) =
      ∑ fg : LinExt P × LinExt Q, (if fg.2.1 q1 < fg.2.1 q2 then (1 : ℝ) else 0) := by
    refine Fintype.sum_equiv (linExtOrdSum P Q) _ _ ?_
    intro f
    have h1 := linExtOrdSum_snd_val P Q f q1
    have h2 := linExtOrdSum_snd_val P Q f q2
    have hiff : f.1 ⟨Sum.inr q1⟩ < f.1 ⟨Sum.inr q2⟩ ↔
        (linExtOrdSum P Q f).2.1 q1 < (linExtOrdSum P Q f).2.1 q2 := by
      rw [Fin.lt_def, Fin.lt_def]
      omega
    by_cases h : f.1 ⟨Sum.inr q1⟩ < f.1 ⟨Sum.inr q2⟩
    · have h' : (linExtOrdSum P Q f).2.1 q1 < (linExtOrdSum P Q f).2.1 q2 := hiff.mp h
      simp only [h, h', ↓reduceIte]
    · have h' : ¬ ((linExtOrdSum P Q f).2.1 q1 < (linExtOrdSum P Q f).2.1 q2) :=
        fun hh => h (hiff.mpr hh)
      simp only [h, h', ↓reduceIte]
  rw [hsum, Fintype.sum_prod_type_right]
  have hinner : ∑ y : LinExt Q, ∑ _x : LinExt P, (if y.1 q1 < y.1 q2 then (1 : ℝ) else 0) =
      ∑ y : LinExt Q, (linExtCard P : ℝ) * (if y.1 q1 < y.1 q2 then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  rw [hinner, ← Finset.mul_sum, mul_comm (linExtCard P : ℝ),
    mul_comm (linExtCard P : ℝ) (linExtCard Q : ℝ)]
  rw [mul_div_mul_right _ _ (linExtCard_ne_zero P)]

lemma pairBalance_ordSum_inl (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (p1 p2 : P) :
    pairBalance (OrdSum P Q) ⟨Sum.inl p1⟩ ⟨Sum.inl p2⟩ = pairBalance P p1 p2 := by
  simp [pairBalance, probLt_ordSum_inl]

lemma pairBalance_ordSum_inr (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q] (q1 q2 : Q) :
    pairBalance (OrdSum P Q) ⟨Sum.inr q1⟩ ⟨Sum.inr q2⟩ = pairBalance Q q1 q2 := by
  simp [pairBalance, probLt_ordSum_inr]

/-- Every expected-rank ordering of `OrdSum P Q` places all of `P` before all of `Q`,
    and its neighbor balance equals `max (neighborBalance P σP) (neighborBalance Q σQ)`. -/
lemma neighborBalance_ordSum (P Q : Type*) [Fintype P] [PartialOrder P]
    [Fintype Q] [PartialOrder Q]
    (σ : Fin (Fintype.card (OrdSum P Q)) ≃ OrdSum P Q)
    (hσ : IsExpectedRankOrder (OrdSum P Q) σ) :
    ∃ (σP : Fin (Fintype.card P) ≃ P) (σQ : Fin (Fintype.card Q) ≃ Q),
      IsExpectedRankOrder P σP ∧ IsExpectedRankOrder Q σQ ∧
      neighborBalance (OrdSum P Q) σ = max (neighborBalance P σP) (neighborBalance Q σQ) := by
  let nP := Fintype.card P
  let nQ := Fintype.card Q
  have hcard : Fintype.card (OrdSum P Q) = nP + nQ := card_ordSum P Q
  have hlt_ord : ∀ (p : P) (q : Q),
      expRank (OrdSum P Q) ⟨Sum.inl p⟩ < expRank (OrdSum P Q) ⟨Sum.inr q⟩ := by
    intro p q
    rw [expRank_ordSum_inl, expRank_ordSum_inr]
    linarith [expRank_le_card p, expRank_ge_one q]
  have hP_lt_Q : ∀ (i j : Fin (Fintype.card (OrdSum P Q))) (p : P) (q : Q),
      σ i = ⟨Sum.inl p⟩ → σ j = ⟨Sum.inr q⟩ → i.val < j.val := by
    intro i j p q hi hj
    by_contra hle
    have hji : j ≤ i := Fin.le_def.mpr (not_lt.mp hle)
    have hmono : expRank (OrdSum P Q) (σ j) ≤ expRank (OrdSum P Q) (σ i) := hσ hji
    rw [hi, hj] at hmono
    linarith [hlt_ord p q]
  have hsplit1 : ∀ i : Fin (Fintype.card (OrdSum P Q)), i.val < nP → ∃ p, σ i = ⟨Sum.inl p⟩ := by
    intro i hi
    cases hval : (σ i).val with
    | inl p => exact ⟨p, by cases hσi : σ i; simp_all⟩
    | inr q =>
      exfalso
      have hσi_eq : σ i = ⟨Sum.inr q⟩ := by cases hσi : σ i; simp_all
      have hinj : Function.Injective (fun p : P =>
          (⟨(σ.symm ⟨Sum.inl p⟩).val,
            hP_lt_Q (σ.symm ⟨Sum.inl p⟩) i p q (σ.apply_symm_apply _) hσi_eq⟩ :
            Fin i.val)) := by
        intro p1 p2 heq
        have hv : (σ.symm ⟨Sum.inl p1⟩).val = (σ.symm ⟨Sum.inl p2⟩).val :=
          congrArg (fun a : Fin i.val => a.val) heq
        have := σ.symm.injective (Fin.ext hv)
        simpa using this
      have hle := Fintype.card_le_of_injective _ hinj
      simp only [Fintype.card_fin] at hle
      omega
  have hsplit2 : ∀ i : Fin (Fintype.card (OrdSum P Q)), nP ≤ i.val → ∃ q, σ i = ⟨Sum.inr q⟩ := by
    intro i hi
    cases hval : (σ i).val with
    | inr q => exact ⟨q, by cases hσi : σ i; simp_all⟩
    | inl p =>
      exfalso
      have hσi_eq : σ i = ⟨Sum.inl p⟩ := by cases hσi : σ i; simp_all
      have hle_inl : ∀ k : Fin (i.val + 1), ∃ p' : P, σ ⟨k.val, by omega⟩ = ⟨Sum.inl p'⟩ := by
        intro k
        cases hkval : (σ ⟨k.val, by omega⟩).val with
        | inl p' => exact ⟨p', by cases hσk : σ ⟨k.val, by omega⟩; simp_all⟩
        | inr q =>
          exfalso
          have hσk_eq : σ ⟨k.val, by omega⟩ = ⟨Sum.inr q⟩ := by
            cases hσk : σ ⟨k.val, by omega⟩; simp_all
          have hlt := hP_lt_Q i ⟨k.val, by omega⟩ p q hσi_eq hσk_eq
          dsimp at hlt
          have hkle := k.isLt
          omega
      let fInj : Fin (i.val + 1) → P := fun k => Classical.choose (hle_inl k)
      have hfInj_spec : ∀ k : Fin (i.val + 1), σ ⟨k.val, by omega⟩ = ⟨Sum.inl (fInj k)⟩ :=
        fun k => Classical.choose_spec (hle_inl k)
      have hinj : Function.Injective fInj := by
        intro k1 k2 heq
        have h1 := hfInj_spec k1
        have h2 := hfInj_spec k2
        rw [heq] at h1
        have hsig := σ.injective (h1.trans h2.symm)
        exact Fin.ext (congrArg (fun a : Fin (Fintype.card (OrdSum P Q)) => a.val) hsig)
      have hle := Fintype.card_le_of_injective fInj hinj
      simp only [Fintype.card_fin] at hle
      omega
  let toP : Fin nP → P := fun i => Classical.choose (hsplit1 ⟨i.val, by omega⟩ i.isLt)
  have htoP : ∀ i : Fin nP, σ ⟨i.val, by omega⟩ = ⟨Sum.inl (toP i)⟩ :=
    fun i => Classical.choose_spec (hsplit1 ⟨i.val, by omega⟩ i.isLt)
  let σP : Fin nP ≃ P := Equiv.ofBijective toP
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
      have h1 := htoP i; have h2 := htoP j
      rw [hij] at h1
      have hsig := σ.injective (h1.trans h2.symm)
      exact Fin.ext (congrArg (fun a : Fin (Fintype.card (OrdSum P Q)) => a.val) hsig), by simp [nP]⟩)
  let toQ : Fin nQ → Q := fun i =>
    Classical.choose (hsplit2 ⟨nP + i.val, by omega⟩ (by dsimp; omega))
  have htoQ : ∀ i : Fin nQ, σ ⟨nP + i.val, by omega⟩ = ⟨Sum.inr (toQ i)⟩ :=
    fun i => Classical.choose_spec (hsplit2 ⟨nP + i.val, by omega⟩ (by dsimp; omega))
  let σQ : Fin nQ ≃ Q := Equiv.ofBijective toQ
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij => by
      have h1 := htoQ i; have h2 := htoQ j
      rw [hij] at h1
      have hv : nP + i.val = nP + j.val :=
        congrArg (fun a : Fin (Fintype.card (OrdSum P Q)) => a.val) (σ.injective (h1.trans h2.symm))
      exact Fin.ext (by omega), by simp [nQ]⟩)
  refine ⟨σP, σQ, ?_, ?_, ?_⟩
  · intro i j hij
    have hm : expRank (OrdSum P Q) (σ ⟨i.val, by omega⟩) ≤
        expRank (OrdSum P Q) (σ ⟨j.val, by omega⟩) :=
      hσ (Fin.le_def.mpr hij)
    rw [htoP i, htoP j, expRank_ordSum_inl, expRank_ordSum_inl] at hm
    exact hm
  · intro i j hij
    have hm : expRank (OrdSum P Q) (σ ⟨nP + i.val, by omega⟩) ≤
        expRank (OrdSum P Q) (σ ⟨nP + j.val, by omega⟩) :=
      hσ (Fin.le_def.mpr (Nat.add_le_add_left hij nP))
    rw [htoQ i, htoQ j, expRank_ordSum_inr, expRank_ordSum_inr] at hm
    show expRank Q (toQ i) ≤ expRank Q (toQ j)
    linarith
  · have hnbP_nn : 0 ≤ neighborBalance P σP := by
      unfold neighborBalance
      split_ifs with h
      · exact le_trans (le_min (prob_nonneg _) (prob_nonneg _))
          (Finset.le_sup' (f := fun j : Fin (Fintype.card P - 1) =>
            pairBalance P (σP ⟨j.val, by omega⟩) (σP ⟨j.val + 1, by omega⟩))
            (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt h⟩))
      · rfl
    have hnbQ_nn : 0 ≤ neighborBalance Q σQ := by
      unfold neighborBalance
      split_ifs with h
      · exact le_trans (le_min (prob_nonneg _) (prob_nonneg _))
          (Finset.le_sup' (f := fun j : Fin (Fintype.card Q - 1) =>
            pairBalance Q (σQ ⟨j.val, by omega⟩) (σQ ⟨j.val + 1, by omega⟩))
            (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt h⟩))
      · rfl
    apply le_antisymm
    · conv_lhs => unfold neighborBalance
      split_ifs with hPQ
      · apply Finset.sup'_le
        intro i _
        by_cases h1 : i.val + 1 < nP
        · have hP : 1 < nP := by omega
          have he1 : σ ⟨i.val, by omega⟩ = ⟨Sum.inl (σP ⟨i.val, by omega⟩)⟩ :=
            htoP ⟨i.val, by omega⟩
          have he2 : σ ⟨i.val + 1, by omega⟩ = ⟨Sum.inl (σP ⟨i.val + 1, by omega⟩)⟩ :=
            htoP ⟨i.val + 1, by omega⟩
          rw [he1, he2, pairBalance_ordSum_inl]
          exact le_trans (pairBalance_le_neighborBalance σP ⟨i.val, by omega⟩ hP)
            (le_max_left _ _)
        · by_cases h2 : nP ≤ i.val
          · have hQ : 1 < nQ := by omega
            have he1 : σ ⟨i.val, by omega⟩ = ⟨Sum.inr (σQ ⟨i.val - nP, by omega⟩)⟩ := by
              have h := htoQ ⟨i.val - nP, by omega⟩
              have hidx : (⟨nP + (i.val - nP), by omega⟩ : Fin (Fintype.card (OrdSum P Q))) =
                  ⟨i.val, by omega⟩ := by ext; dsimp; omega
              rw [hidx] at h; exact h
            have he2 : σ ⟨i.val + 1, by omega⟩ = ⟨Sum.inr (σQ ⟨i.val - nP + 1, by omega⟩)⟩ := by
              have h := htoQ ⟨i.val - nP + 1, by omega⟩
              have hidx : (⟨nP + (i.val - nP + 1), by omega⟩ : Fin (Fintype.card (OrdSum P Q))) =
                  ⟨i.val + 1, by omega⟩ := by ext; dsimp; omega
              rw [hidx] at h; exact h
            rw [he1, he2, pairBalance_ordSum_inr]
            exact le_trans (pairBalance_le_neighborBalance σQ ⟨i.val - nP, by omega⟩ hQ)
              (le_max_right _ _)
          · have hi_eq : i.val = nP - 1 := by omega
            have he1 : σ ⟨i.val, by omega⟩ = ⟨Sum.inl (σP ⟨i.val, by omega⟩)⟩ :=
              htoP ⟨i.val, by omega⟩
            have he2 : σ ⟨i.val + 1, by omega⟩ = ⟨Sum.inr (σQ ⟨0, by omega⟩)⟩ := by
              have h := htoQ ⟨0, by omega⟩
              have hidx : (⟨nP + 0, by omega⟩ : Fin (Fintype.card (OrdSum P Q))) =
                  ⟨i.val + 1, by omega⟩ := by ext; dsimp; omega
              rw [hidx] at h; exact h
            rw [he1, he2, pairBalance_of_lt ((ordSum_lt_iff _ _).mpr trivial)]
            exact le_trans hnbP_nn (le_max_left _ _)
      · exact le_trans hnbP_nn (le_max_left _ _)
    · apply max_le
      · by_cases hP : 1 < Fintype.card P
        · have hPQ : 1 < Fintype.card (OrdSum P Q) := by omega
          unfold neighborBalance
          simp only [hP, hPQ, ↓reduceDIte]
          apply Finset.sup'_le
          intro i _
          let j : Fin (Fintype.card (OrdSum P Q) - 1) := ⟨i.val, by omega⟩
          have hle := Finset.le_sup'
            (f := fun k : Fin (Fintype.card (OrdSum P Q) - 1) =>
              pairBalance (OrdSum P Q) (σ ⟨k.val, by omega⟩) (σ ⟨k.val + 1, by omega⟩))
            (Finset.mem_univ j)
          have he1 : σ ⟨j.val, by omega⟩ = ⟨Sum.inl (σP ⟨i.val, by omega⟩)⟩ :=
            htoP ⟨i.val, by omega⟩
          have he2 : σ ⟨j.val + 1, by omega⟩ = ⟨Sum.inl (σP ⟨i.val + 1, by omega⟩)⟩ :=
            htoP ⟨i.val + 1, by omega⟩
          rw [he1, he2, pairBalance_ordSum_inl] at hle
          exact hle
        · have h0 : neighborBalance P σP = 0 := by
            unfold neighborBalance; simp only [hP, ↓reduceDIte]
          rw [h0]
          unfold neighborBalance
          split_ifs with hPQ
          · exact le_trans (le_min (prob_nonneg _) (prob_nonneg _))
              (Finset.le_sup' (f := fun k : Fin (Fintype.card (OrdSum P Q) - 1) =>
                pairBalance (OrdSum P Q) (σ ⟨k.val, by omega⟩) (σ ⟨k.val + 1, by omega⟩))
                (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hPQ⟩))
          · rfl
      · by_cases hQ : 1 < Fintype.card Q
        · have hPQ : 1 < Fintype.card (OrdSum P Q) := by omega
          unfold neighborBalance
          simp only [hQ, hPQ, ↓reduceDIte]
          apply Finset.sup'_le
          intro i _
          let j : Fin (Fintype.card (OrdSum P Q) - 1) := ⟨nP + i.val, by omega⟩
          have hle := Finset.le_sup'
            (f := fun k : Fin (Fintype.card (OrdSum P Q) - 1) =>
              pairBalance (OrdSum P Q) (σ ⟨k.val, by omega⟩) (σ ⟨k.val + 1, by omega⟩))
            (Finset.mem_univ j)
          have he1 : σ ⟨j.val, by omega⟩ = ⟨Sum.inr (σQ ⟨i.val, by omega⟩)⟩ :=
            htoQ ⟨i.val, by omega⟩
          have he2 : σ ⟨j.val + 1, by omega⟩ = ⟨Sum.inr (σQ ⟨i.val + 1, by omega⟩)⟩ := by
            have h := htoQ ⟨i.val + 1, by omega⟩
            have hidx : (⟨nP + (i.val + 1), by omega⟩ : Fin (Fintype.card (OrdSum P Q))) =
                ⟨j.val + 1, by omega⟩ := by ext; dsimp [j]; omega
            rw [hidx] at h; exact h
          rw [he1, he2, pairBalance_ordSum_inr] at hle
          exact hle
        · have h0 : neighborBalance Q σQ = 0 := by
            unfold neighborBalance; simp only [hQ, ↓reduceDIte]
          rw [h0]
          unfold neighborBalance
          split_ifs with hPQ
          · exact le_trans (le_min (prob_nonneg _) (prob_nonneg _))
              (Finset.le_sup' (f := fun k : Fin (Fintype.card (OrdSum P Q) - 1) =>
                pairBalance (OrdSum P Q) (σ ⟨k.val, by omega⟩) (σ ⟨k.val + 1, by omega⟩))
                (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hPQ⟩))
          · rfl

/-- Appending a `k`-element chain on top preserves expected ranks of `P` and neighbor balance. -/
lemma append_top_chain (P : Type*) [Fintype P] [PartialOrder P] (k : ℕ)
    (σ : Fin (Fintype.card P) ≃ P) (hσ : IsExpectedRankOrder P σ) :
    ∃ τ : Fin (Fintype.card (OrdSum P (Fin k))) ≃ OrdSum P (Fin k),
      IsExpectedRankOrder (OrdSum P (Fin k)) τ ∧
      neighborBalance (OrdSum P (Fin k)) τ = neighborBalance P σ := by
  let nP := Fintype.card P
  have hcard : Fintype.card (OrdSum P (Fin k)) = nP + k := by
    rw [card_ordSum, Fintype.card_fin]
  let τ : Fin (Fintype.card (OrdSum P (Fin k))) ≃ OrdSum P (Fin k) :=
    { toFun := fun i =>
        if h : i.val < nP then ⟨Sum.inl (σ ⟨i.val, h⟩)⟩
        else ⟨Sum.inr ⟨i.val - nP, by omega⟩⟩
      invFun := fun s => match s.val with
        | Sum.inl p => ⟨(σ.symm p).val, by have := (σ.symm p).isLt; omega⟩
        | Sum.inr j => ⟨nP + j.val, by have := j.isLt; omega⟩
      left_inv := fun i => by
        dsimp
        split_ifs with h
        · ext; simp
        · ext; dsimp; omega
      right_inv := fun s => by
        cases s with | mk v => cases v with
        | inl p =>
          have hp : (σ.symm p).val < nP := (σ.symm p).isLt
          simp [hp]
        | inr j =>
          have hj : ¬ (nP + j.val < nP) := by omega
          simp [hj] }
  have hτ : IsExpectedRankOrder (OrdSum P (Fin k)) τ := by
    intro i j hij
    show expRank (OrdSum P (Fin k)) (τ i) ≤ expRank (OrdSum P (Fin k)) (τ j)
    dsimp [τ]
    split_ifs with hi hj hj
    · rw [expRank_ordSum_inl, expRank_ordSum_inl]
      exact hσ (Fin.le_def.mpr hij)
    · rw [expRank_ordSum_inl, expRank_ordSum_inr]
      linarith [expRank_le_card (σ ⟨i.val, hi⟩), expRank_ge_one (⟨j.val - nP, by omega⟩ : Fin k)]
    · exfalso; have := Fin.le_def.mp hij; omega
    · rw [expRank_ordSum_inr, expRank_ordSum_inr]
      have hchain : ∀ a b : Fin k, a ≤ b → expRank (Fin k) a ≤ expRank (Fin k) b := by
        intro a b hab
        apply expect_mono
        intro f
        rcases eq_or_lt_of_le hab with rfl | hlt
        · rfl
        · exact_mod_cast le_of_lt (rank_strictMono f hlt)
      linarith [hchain ⟨i.val - nP, by omega⟩ ⟨j.val - nP, by omega⟩ (by
        rw [Fin.le_def]; dsimp; have := Fin.le_def.mp hij; omega)]
  refine ⟨τ, hτ, ?_⟩
  have hnbP_nn : 0 ≤ neighborBalance P σ := by
    unfold neighborBalance
    split_ifs with hP
    · exact le_trans (le_min (prob_nonneg _) (prob_nonneg _))
        (Finset.le_sup' (f := fun j : Fin (Fintype.card P - 1) =>
          pairBalance P (σ ⟨j.val, by omega⟩) (σ ⟨j.val + 1, by omega⟩))
          (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hP⟩))
    · rfl
  apply le_antisymm
  · conv_lhs => unfold neighborBalance
    split_ifs with hPQ
    · apply Finset.sup'_le
      intro i _
      dsimp [τ]
      split_ifs with h1 h2 h2
      · rw [pairBalance_ordSum_inl]
        exact pairBalance_le_neighborBalance σ ⟨i.val, by omega⟩ (by omega)
      · rw [pairBalance_of_lt ((ordSum_lt_iff _ _).mpr trivial)]
        exact hnbP_nn
      · exfalso; omega
      · rw [pairBalance_ordSum_inr]
        have hlt : (⟨i.val - nP, by omega⟩ : Fin k) < ⟨i.val + 1 - nP, by omega⟩ := by
          rw [Fin.lt_def]; dsimp; omega
        rw [pairBalance_of_lt hlt]
        exact hnbP_nn
    · exact hnbP_nn
  · by_cases hP : 1 < Fintype.card P
    · have hPQ : 1 < Fintype.card (OrdSum P (Fin k)) := by omega
      unfold neighborBalance
      simp only [hP, hPQ, ↓reduceDIte]
      apply Finset.sup'_le
      intro i _
      let j : Fin (Fintype.card (OrdSum P (Fin k)) - 1) := ⟨i.val, by omega⟩
      have hle := Finset.le_sup'
        (f := fun m : Fin (Fintype.card (OrdSum P (Fin k)) - 1) =>
          pairBalance (OrdSum P (Fin k)) (τ ⟨m.val, by omega⟩) (τ ⟨m.val + 1, by omega⟩))
        (Finset.mem_univ j)
      have h1 : i.val < nP := by omega
      have h2 : i.val + 1 < nP := by omega
      have he1 : τ ⟨j.val, by omega⟩ = ⟨Sum.inl (σ ⟨i.val, h1⟩)⟩ := by simp [τ, j, h1]
      have he2 : τ ⟨j.val + 1, by omega⟩ = ⟨Sum.inl (σ ⟨i.val + 1, h2⟩)⟩ := by simp [τ, j, h2]
      rw [he1, he2, pairBalance_ordSum_inl] at hle
      exact hle
    · have h0 : neighborBalance P σ = 0 := by
        unfold neighborBalance; simp only [hP, ↓reduceDIte]
      rw [h0]
      unfold neighborBalance
      split_ifs with hPQ
      · exact le_trans (le_min (prob_nonneg _) (prob_nonneg _))
          (Finset.le_sup' (f := fun m : Fin (Fintype.card (OrdSum P (Fin k)) - 1) =>
            pairBalance (OrdSum P (Fin k)) (τ ⟨m.val, by omega⟩) (τ ⟨m.val + 1, by omega⟩))
            (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hPQ⟩))
      · rfl

/-- Stripping a unique minimum `u` (i.e. `∀ x, u ≤ x`) yields an isomorphic ordinal sum
    `Unit ⊕ₒ {x : P // x ≠ u}` with strictly smaller cardinality and identical neighbor balance. -/
lemma strip_unique_min {P : Type*} [Fintype P] [PartialOrder P] [DecidableEq P]
    (u : P) (hu : ∀ x : P, u ≤ x)
    (σ : Fin (Fintype.card P) ≃ P) (hσ : IsExpectedRankOrder P σ) :
    ∃ σ' : Fin (Fintype.card { x : P // x ≠ u }) ≃ { x : P // x ≠ u },
      IsExpectedRankOrder { x : P // x ≠ u } σ' ∧
      neighborBalance { x : P // x ≠ u } σ' = neighborBalance P σ := by
  let Q := { x : P // x ≠ u }
  let e : P ≃o OrdSum Unit Q :=
    { toFun := fun x => if hx : x = u then ⟨Sum.inl ()⟩ else ⟨Sum.inr ⟨x, hx⟩⟩
      invFun := fun s => match s.val with | Sum.inl () => u | Sum.inr y => y.1
      left_inv := fun x => by by_cases hx : x = u <;> simp [hx]
      right_inv := fun s => by
        cases s with | mk v => cases v with
        | inl a => cases a; simp
        | inr y => simp [y.2]
      map_rel_iff' := by
        intro x y
        dsimp
        by_cases hx : x = u <;> by_cases hy : y = u
        · subst hx; subst hy; simp [LE.le]
        · subst hx; simp [hy, LE.le, hu y]
        · subst hy
          have hnot : ¬ (x ≤ y) := fun h => hx (le_antisymm h (hu x))
          simp [hx, hnot, LE.le]
        · simp [hx, hy, LE.le] }
  let hcard : Fintype.card P = Fintype.card (OrdSum Unit Q) := Fintype.card_congr e.toEquiv
  let τ : Fin (Fintype.card (OrdSum Unit Q)) ≃ OrdSum Unit Q :=
    (finCongr hcard.symm).trans (σ.trans e.toEquiv)
  have hτ : IsExpectedRankOrder (OrdSum Unit Q) τ := by
    intro i j hij
    show expRank (OrdSum Unit Q) (τ i) ≤ expRank (OrdSum Unit Q) (τ j)
    simp only [τ, Equiv.trans_apply, OrderIso.coe_toEquiv, expRank_of_orderIso]
    exact hσ (Fin.le_def.mpr hij)
  have hnb_eq : neighborBalance (OrdSum Unit Q) τ = neighborBalance P σ :=
    neighborBalance_of_orderIso e σ
  obtain ⟨σU, σQ, _, hσQ, hnb⟩ := neighborBalance_ordSum Unit Q τ hτ
  have hU0 : neighborBalance Unit σU = 0 := by
    unfold neighborBalance
    simp
  have hnbQ_nn : 0 ≤ neighborBalance Q σQ := by
    unfold neighborBalance
    split_ifs with hQ
    · exact le_trans (le_min (prob_nonneg _) (prob_nonneg _))
        (Finset.le_sup' (f := fun j : Fin (Fintype.card Q - 1) =>
          pairBalance Q (σQ ⟨j.val, by omega⟩) (σQ ⟨j.val + 1, by omega⟩))
          (Finset.mem_univ ⟨0, Nat.sub_pos_of_lt hQ⟩))
    · rfl
  refine ⟨σQ, hσQ, ?_⟩
  rw [← hnb_eq, hnb, hU0, max_eq_right hnbQ_nn]

/-- Wrapper type on `Fin n` carrying an arbitrary poset structure (avoids clashing with `Fin`'s
    standard linear order). -/
structure PosetWrap (n : ℕ) where
  val : Fin n
deriving DecidableEq

instance instFintypePosetWrap (n : ℕ) : Fintype (PosetWrap n) :=
  Fintype.ofEquiv (Fin n) ⟨PosetWrap.mk, PosetWrap.val, fun _ => rfl, fun _ => rfl⟩

lemma card_posetWrap (n : ℕ) : Fintype.card (PosetWrap n) = n := by
  have := Fintype.card_congr
    (⟨PosetWrap.mk, PosetWrap.val, fun _ => rfl, fun _ => rfl⟩ : Fin n ≃ PosetWrap n)
  simpa using this.symm

/-- Repeatedly stripping any unique minimum from a nonchain leaves a nonchain with at least
    two distinct minimal elements and the exact same neighbor balance. -/
lemma reduce_no_unique_min.{u} :
    ∀ (n : ℕ) (P : Type u) [Fintype P] [PartialOrder P],
      Fintype.card P = n →
      IsNonchain P →
      ∀ (σ : Fin (Fintype.card P) ≃ P), IsExpectedRankOrder P σ →
      ∃ (Q : Type) (_ : Fintype Q) (_ : PartialOrder Q)
        (τ : Fin (Fintype.card Q) ≃ Q),
        Fintype.card Q ≤ n ∧
        IsNonchain Q ∧
        (∀ m : Q, ¬ ∀ x : Q, m ≤ x) ∧
        IsExpectedRankOrder Q τ ∧
        neighborBalance Q τ = neighborBalance P σ := by
  intro n
  induction n with
  | zero =>
    intro P _ _ hcard hnc
    rcases hnc with ⟨x, _⟩
    have := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  | succ k ih =>
    intro P _ _ hcard hnc σ hσ
    classical
    by_cases hmin : ∃ m : P, ∀ x : P, m ≤ x
    · obtain ⟨m, hm⟩ := hmin
      obtain ⟨σ', hσ', hnb'⟩ := strip_unique_min m hm σ hσ
      have hcard' : Fintype.card { x : P // x ≠ m } = k := by
        have h1 := card_subtype_ne m
        omega
      have hnc' : IsNonchain { x : P // x ≠ m } := by
        rcases hnc with ⟨x, y, hxy, hyx⟩
        have hxm : x ≠ m := fun h => hxy (h ▸ hm y)
        have hym : y ≠ m := fun h => hyx (h ▸ hm x)
        exact ⟨⟨x, hxm⟩, ⟨y, hym⟩, hxy, hyx⟩
      obtain ⟨Q, hFQ, hPQ, τ, hle, hncQ, hno, hτ, hnbQ⟩ :=
        ih { x : P // x ≠ m } hcard' hnc' σ' hσ'
      exact ⟨Q, hFQ, hPQ, τ, Nat.le_succ_of_le hle, hncQ, hno, hτ, hnbQ.trans hnb'⟩
    · let eWrap : P ≃ PosetWrap (Fintype.card P) :=
        (Fintype.equivFin P).trans ⟨PosetWrap.mk, PosetWrap.val, fun _ => rfl, fun _ => rfl⟩
      let hPO : PartialOrder (PosetWrap (Fintype.card P)) :=
        PartialOrder.lift eWrap.symm eWrap.symm.injective
      let eIso : @OrderIso P (PosetWrap (Fintype.card P)) _ hPO.toLE :=
        { toEquiv := eWrap
          map_rel_iff' := by
            intro a b
            show eWrap.symm (eWrap a) ≤ eWrap.symm (eWrap b) ↔ a ≤ b
            simp }
      let hcardQ : Fintype.card P = Fintype.card (PosetWrap (Fintype.card P)) :=
        (card_posetWrap (Fintype.card P)).symm
      let τ : Fin (Fintype.card (PosetWrap (Fintype.card P))) ≃ PosetWrap (Fintype.card P) :=
        (finCongr hcardQ.symm).trans (σ.trans eWrap)
      refine ⟨PosetWrap (Fintype.card P), inferInstance, hPO, τ, by rw [card_posetWrap, hcard],
        ?_, ?_, ?_, ?_⟩
      · rcases hnc with ⟨x, y, hxy, hyx⟩
        refine ⟨eWrap x, eWrap y, ?_, ?_⟩
        · intro h
          have h' : eWrap.symm (eWrap x) ≤ eWrap.symm (eWrap y) := h
          exact hxy (by simpa using h')
        · intro h
          have h' : eWrap.symm (eWrap y) ≤ eWrap.symm (eWrap x) := h
          exact hyx (by simpa using h')
      · intro m hm
        apply hmin
        refine ⟨eWrap.symm m, fun x => ?_⟩
        have h := hm (eWrap x)
        have : eWrap.symm m ≤ eWrap.symm (eWrap x) := h
        simpa using this
      · intro i j hij
        show @expRank (PosetWrap (Fintype.card P)) _ hPO (τ i) ≤
            @expRank (PosetWrap (Fintype.card P)) _ hPO (τ j)
        have he1 := @expRank_of_orderIso P (PosetWrap (Fintype.card P)) _ _ _ hPO eIso
          (σ (finCongr hcardQ.symm i))
        have he2 := @expRank_of_orderIso P (PosetWrap (Fintype.card P)) _ _ _ hPO eIso
          (σ (finCongr hcardQ.symm j))
        change @expRank (PosetWrap (Fintype.card P)) _ hPO (eIso (σ (finCongr hcardQ.symm i))) ≤
            @expRank (PosetWrap (Fintype.card P)) _ hPO (eIso (σ (finCongr hcardQ.symm j)))
        rw [he1, he2]
        exact hσ (Fin.le_def.mpr (Fin.le_def.mp hij))
      · exact @neighborBalance_of_orderIso P (PosetWrap (Fintype.card P)) _ _ _ hPO eIso σ

end OrdinalSum

section InsertionErasure

open scoped Classical

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- Strict predecessor set `D_x = {u ∈ P | u < x}`. -/
noncomputable def predSet (x : P) : Finset P :=
  Finset.univ.filter (fun u : P => u < x)

/-- Strict successor set `U_x = {u ∈ P | x < u}`. -/
noncomputable def succSet (x : P) : Finset P :=
  Finset.univ.filter (fun u : P => x < u)

/-- `T_x(f) = max_{u < x} rank f u` (or `0` if `x` is minimal). -/
noncomputable def predRank (f : LinExt P) (x : P) : ℕ :=
  if h : (predSet x).Nonempty then
    (predSet x).sup' h (fun u => rank f u)
  else 0

/-- `S_x(f) = min_{x < u} rank f u` (or `n + 1` if `x` is maximal). -/
noncomputable def succRank (f : LinExt P) (x : P) : ℕ :=
  if h : (succSet x).Nonempty then
    (succSet x).inf' h (fun u => rank f u)
  else Fintype.card P + 1

lemma predRank_lt_rank (f : LinExt P) (x : P) : predRank f x < rank f x := by
  unfold predRank
  split_ifs with h
  · rw [Finset.sup'_lt_iff]
    intro u hu
    rw [predSet, Finset.mem_filter] at hu
    exact rank_strictMono f hu.2
  · exact rank_pos f x

lemma rank_lt_succRank (f : LinExt P) (x : P) : rank f x < succRank f x := by
  unfold succRank
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro u hu
    rw [succSet, Finset.mem_filter] at hu
    exact rank_strictMono f hu.2
  · exact Nat.lt_succ_of_le (rank_le_card f x)

lemma rank_le_predRank_of_lt (f : LinExt P) {u x : P} (hux : u < x) :
    rank f u ≤ predRank f x := by
  have hu : u ∈ predSet x := by simp [predSet, hux]
  have hne : (predSet x).Nonempty := ⟨u, hu⟩
  unfold predRank
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun v => rank f v) hu

lemma succRank_le_rank_of_lt (f : LinExt P) {x u : P} (hxu : x < u) :
    succRank f x ≤ rank f u := by
  have hu : u ∈ succSet x := by simp [succSet, hxu]
  have hne : (succSet x).Nonempty := ⟨u, hu⟩
  unfold succRank
  simp only [hne, ↓reduceDIte]
  exact Finset.inf'_le (fun v => rank f v) hu

lemma predRank_eq_zero_of_isMin (f : LinExt P) {x : P} (hx : ∀ u : P, ¬ (u < x)) :
    predRank f x = 0 := by
  unfold predRank
  have hem : ¬ (predSet x).Nonempty := by
    rintro ⟨u, hu⟩
    simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact hx u hu
  simp only [hem, ↓reduceDIte]

lemma succRank_le_sub_card (f : LinExt P) (x : P) :
    succRank f x + (succSet x).card ≤ Fintype.card P + 1 := by
  by_cases h : (succSet x).Nonempty
  · have hinj : Function.Injective (fun u : { v : P // v ∈ succSet x } =>
        (⟨rank f u.1 - succRank f x, by
          have h1 := rank_le_card f u.1
          have h2 : succRank f x ≤ rank f u.1 := by
            have hu := u.2
            simp only [succSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact succRank_le_rank_of_lt f hu
          omega⟩ : Fin (Fintype.card P + 1 - succRank f x))) := by
      intro u1 u2 heq
      have h1 : succRank f x ≤ rank f u1.1 := by
        have hu := u1.2
        simp only [succSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact succRank_le_rank_of_lt f hu
      have h2 : succRank f x ≤ rank f u2.1 := by
        have hu := u2.2
        simp only [succSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact succRank_le_rank_of_lt f hu
      have hv : rank f u1.1 - succRank f x = rank f u2.1 - succRank f x := congrArg Fin.val heq
      exact Subtype.ext ((rank_eq_rank_iff f u1.1 u2.1).mp (by omega))
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_coe, Fintype.card_fin] at hle
    have hsr : succRank f x ≤ Fintype.card P := by
      obtain ⟨u, hu⟩ := h
      simp only [succSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact le_trans (succRank_le_rank_of_lt f hu) (rank_le_card f u)
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    unfold succRank
    simp only [h, Finset.not_nonempty_empty, ↓reduceDIte, Finset.card_empty]
    omega

/-- Waiting time `w_x = h_x - E[T_x]`. -/
noncomputable def waitTime (P : Type*) [Fintype P] [PartialOrder P] (x : P) : ℝ :=
  expRank P x - expect P (fun f => (predRank f x : ℝ))

/-- Earliest-slot probability `a_x = Pr(f(x) = T_x + 1)`. -/
noncomputable def firstSlotProb (P : Type*) [Fintype P] [PartialOrder P] (x : P) : ℝ :=
  prob P (fun f => rank f x = predRank f x + 1)

/-- In a linear extension `g` of `P \ {x}`, the 1-indexed max predecessor rank of `x`
    (in `{0, ..., n - 1}`). -/
noncomputable def erasedPredRank (x : P) (g : LinExt { u : P // u ≠ x }) : ℕ :=
  let s := Finset.univ.filter (fun u : { u : P // u ≠ x } => u.1 < x)
  if h : s.Nonempty then s.sup' h (fun u => rank g u) else 0

/-- In a linear extension `g` of `P \ {x}`, the 1-indexed min successor rank of `x`
    (in `{1, ..., n}`). -/
noncomputable def erasedSuccRank (x : P) (g : LinExt { u : P // u ≠ x }) : ℕ :=
  let s := Finset.univ.filter (fun u : { u : P // u ≠ x } => x < u.1)
  if h : s.Nonempty then s.inf' h (fun u => rank g u) else Fintype.card P

lemma erasedPredRank_lt_erasedSuccRank (x : P) (g : LinExt { u : P // u ≠ x }) :
    erasedPredRank x g < erasedSuccRank x g := by
  dsimp only [erasedPredRank, erasedSuccRank]
  split_ifs with h1 h2 h2
  · rw [Finset.sup'_lt_iff]
    intro u hu
    rw [Finset.lt_inf'_iff]
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    exact rank_strictMono g (show u < v from lt_trans (b := x) hu hv)
  · rw [Finset.sup'_lt_iff]
    intro u _
    have hcard := card_subtype_ne x
    have := rank_le_card g u
    omega
  · rw [Finset.lt_inf'_iff]
    intro v _
    exact rank_pos g v
  · exact Fintype.card_pos_iff.mpr ⟨x⟩

lemma erasedSuccRank_le_card (x : P) (g : LinExt { u : P // u ≠ x }) :
    erasedSuccRank x g ≤ Fintype.card P := by
  dsimp only [erasedSuccRank]
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    have hle := Finset.inf'_le (fun u => rank g u) hv
    have hcard := card_subtype_ne x
    have := rank_le_card g v
    omega
  · exact le_refl _

/-- Number of legal insertion slots `J(g) = S'(g) - T'(g) ≥ 1` for `x` in `g ∈ LinExt (P \ {x})`. -/
noncomputable def legalSlots (x : P) (g : LinExt { u : P // u ≠ x }) : ℕ :=
  erasedSuccRank x g - erasedPredRank x g

lemma legalSlots_pos (x : P) (g : LinExt { u : P // u ≠ x }) : 0 < legalSlots x g :=
  Nat.sub_pos_of_lt (erasedPredRank_lt_erasedSuccRank x g)

/-- Erasing `x` from a linear extension `f` of `P` gives a linear extension of `P \ {x}`. -/
noncomputable def eraseExt (x : P) (f : LinExt P) : LinExt { u : P // u ≠ x } :=
  let n := Fintype.card P
  have hcard : Fintype.card { u : P // u ≠ x } + 1 = n := card_subtype_ne x
  let toFin : { u : P // u ≠ x } → Fin (Fintype.card { u : P // u ≠ x }) := fun u =>
    if h : (f.1 u.1).val < (f.1 x).val then ⟨(f.1 u.1).val, by have := (f.1 x).isLt; omega⟩
    else ⟨(f.1 u.1).val - 1, by
      have hne : (f.1 u.1).val ≠ (f.1 x).val := fun hv => u.2 (f.1.injective (Fin.ext hv))
      have hlt := (f.1 u.1).isLt
      omega⟩
  have hinj : Function.Injective toFin := by
    intro u v heq
    have hne_u : (f.1 u.1).val ≠ (f.1 x).val := fun hv => u.2 (f.1.injective (Fin.ext hv))
    have hne_v : (f.1 v.1).val ≠ (f.1 x).val := fun hv => v.2 (f.1.injective (Fin.ext hv))
    have hv := congrArg Fin.val heq
    dsimp [toFin] at hv
    split_ifs at hv with hu hv'
    · exact Subtype.ext (f.1.injective (Fin.ext hv))
    · dsimp only at hv; omega
    · dsimp only at hv; omega
    · dsimp only at hv; exact Subtype.ext (f.1.injective (Fin.ext (by omega)))
  let e : { u : P // u ≠ x } ≃ Fin (Fintype.card { u : P // u ≠ x }) :=
    Equiv.ofBijective toFin ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp⟩)
  ⟨e, fun u v huv => by
    have hlt := Fin.lt_def.mp (f.2 (show u.1 < v.1 from huv))
    have hne_u : (f.1 u.1).val ≠ (f.1 x).val := fun hv => u.2 (f.1.injective (Fin.ext hv))
    have hne_v : (f.1 v.1).val ≠ (f.1 x).val := fun hv => v.2 (f.1.injective (Fin.ext hv))
    rw [Fin.lt_def]
    dsimp [e, toFin]
    split_ifs <;> dsimp only <;> omega⟩

/-- Inserting `x` at 0-indexed offset `k < legalSlots x g` (giving 1-indexed rank `T'(g) + 1 + k`)
    into `g ∈ LinExt (P \ {x})`. -/
noncomputable def insertExt (x : P) (g : LinExt { u : P // u ≠ x })
    (k : Fin (legalSlots x g)) : LinExt P :=
  let n := Fintype.card P
  have hcard : Fintype.card { u : P // u ≠ x } + 1 = n := card_subtype_ne x
  let pos : ℕ := erasedPredRank x g + k.val
  have hpos_lt : pos < n := by
    have hk := k.isLt
    have hs := erasedSuccRank_le_card x g
    have hp := erasedPredRank_lt_erasedSuccRank x g
    dsimp [legalSlots] at hk
    omega
  let toFin : P → Fin n := fun u =>
    if hu : u = x then ⟨pos, hpos_lt⟩
    else if (g.1 ⟨u, hu⟩).val < pos then
      ⟨(g.1 ⟨u, hu⟩).val, by omega⟩
    else
      ⟨(g.1 ⟨u, hu⟩).val + 1, by have := (g.1 ⟨u, hu⟩).isLt; omega⟩
  have hinj : Function.Injective toFin := by
    intro u v heq
    have hv := congrArg Fin.val heq
    dsimp [toFin] at hv
    by_cases hu : u = x <;> by_cases hv' : v = x
    · rw [hu, hv']
    · simp only [hu, hv', ↓reduceDIte] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
    · simp only [hu, hv', ↓reduceDIte] at hv
      split_ifs at hv <;> dsimp only at hv <;> omega
    · simp only [hu, hv', ↓reduceDIte] at hv
      split_ifs at hv with h1 h2 h2
      · dsimp only at hv
        have hgu : g.1 ⟨u, hu⟩ = g.1 ⟨v, hv'⟩ := Fin.ext hv
        exact congrArg Subtype.val (g.1.injective hgu)
      · dsimp only at hv; omega
      · dsimp only at hv; omega
      · dsimp only at hv
        have hgu : g.1 ⟨u, hu⟩ = g.1 ⟨v, hv'⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (g.1.injective hgu)
  let e : P ≃ Fin n :=
    Equiv.ofBijective toFin ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [n]⟩)
  ⟨e, fun u v huv => by
    rw [Fin.lt_def]
    dsimp [e, toFin]
    by_cases hu : u = x
    · subst hu
      have hv : v ≠ u := ne_of_gt huv
      simp only [↓reduceDIte, hv]
      have hge : erasedSuccRank u g ≤ rank g ⟨v, hv⟩ := by
        dsimp only [erasedSuccRank]
        have hmem : (⟨v, hv⟩ : { w : P // w ≠ u }) ∈
            Finset.univ.filter (fun w : { w : P // w ≠ u } => u < w.1) := by
          simp [huv]
        have hne : (Finset.univ.filter (fun w : { w : P // w ≠ u } => u < w.1)).Nonempty :=
          ⟨⟨v, hv⟩, hmem⟩
        simp only [hne, ↓reduceDIte]
        exact Finset.inf'_le (fun w => rank g w) hmem
      have hk := k.isLt
      have hp := erasedPredRank_lt_erasedSuccRank u g
      dsimp [legalSlots] at hk
      dsimp [rank] at hge
      have hnotlt : ¬ ((g.1 ⟨v, hv⟩).val < pos) := by omega
      simp only [hnotlt, ↓reduceIte, Fin.val_mk]
      omega
    · by_cases hv : v = x
      · subst hv
        simp only [hu, ↓reduceDIte]
        have hle : rank g ⟨u, hu⟩ ≤ erasedPredRank v g := by
          dsimp only [erasedPredRank]
          have hmem : (⟨u, hu⟩ : { w : P // w ≠ v }) ∈
              Finset.univ.filter (fun w : { w : P // w ≠ v } => w.1 < v) := by
            simp [huv]
          have hne : (Finset.univ.filter (fun w : { w : P // w ≠ v } => w.1 < v)).Nonempty :=
            ⟨⟨u, hu⟩, hmem⟩
          simp only [hne, ↓reduceDIte]
          exact Finset.le_sup' (fun w => rank g w) hmem
        dsimp [rank] at hle
        have hlt : (g.1 ⟨u, hu⟩).val < pos := by omega
        simp only [hlt, ↓reduceIte]
      · simp only [hu, hv, ↓reduceDIte]
        have hlt := Fin.lt_def.mp (g.2 (show (⟨u, hu⟩ : { w : P // w ≠ x }) < ⟨v, hv⟩ from huv))
        split_ifs <;> dsimp only <;> omega⟩

lemma eraseExt_val (x : P) (f : LinExt P) (u : { u : P // u ≠ x }) :
    ((eraseExt x f).1 u).val =
      if (f.1 u.1).val < (f.1 x).val then (f.1 u.1).val else (f.1 u.1).val - 1 := by
  dsimp [eraseExt]
  split_ifs <;> rfl

lemma insertExt_val_self (x : P) (g : LinExt { u : P // u ≠ x }) (k : Fin (legalSlots x g)) :
    ((insertExt x g k).1 x).val = erasedPredRank x g + k.val := by
  dsimp [insertExt]
  simp

lemma insertExt_val_ne (x : P) (g : LinExt { u : P // u ≠ x }) (k : Fin (legalSlots x g))
    {u : P} (hu : u ≠ x) :
    ((insertExt x g k).1 u).val =
      if (g.1 ⟨u, hu⟩).val < erasedPredRank x g + k.val then (g.1 ⟨u, hu⟩).val
      else (g.1 ⟨u, hu⟩).val + 1 := by
  dsimp [insertExt]
  simp only [hu, ↓reduceDIte]
  split_ifs <;> rfl

lemma erasedPredRank_eraseExt (x : P) (f : LinExt P) :
    erasedPredRank x (eraseExt x f) = predRank f x := by
  dsimp only [erasedPredRank, predRank]
  by_cases h : (predSet x).Nonempty
  · have h' : (Finset.univ.filter (fun u : { u : P // u ≠ x } => u.1 < x)).Nonempty := by
      obtain ⟨u, hu⟩ := h
      simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u, ne_of_lt hu⟩, by simp [hu]⟩
    simp only [h', h, ↓reduceDIte]
    apply le_antisymm
    · apply Finset.sup'_le
      intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hlt : (f.1 u.1).val < (f.1 x).val := Fin.lt_def.mp (f.2 hu)
      have hr : rank (eraseExt x f) u = rank f u.1 := by
        simp [rank, eraseExt_val, hlt]
      rw [hr]
      exact Finset.le_sup' (fun v => rank f v) (by simp [predSet, hu])
    · apply Finset.sup'_le
      intro u hu
      simp only [predSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hlt : (f.1 u).val < (f.1 x).val := Fin.lt_def.mp (f.2 hu)
      have hr : rank (eraseExt x f) ⟨u, ne_of_lt hu⟩ = rank f u := by
        simp [rank, eraseExt_val, hlt]
      rw [← hr]
      exact Finset.le_sup' (fun v => rank (eraseExt x f) v) (by simp [hu])
  · have h' : ¬ (Finset.univ.filter (fun u : { u : P // u ≠ x } => u.1 < x)).Nonempty := by
      rintro ⟨u, hu⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact h ⟨u.1, by simp [predSet, hu]⟩
    simp only [h', h, ↓reduceDIte]

lemma erasedSuccRank_eraseExt (x : P) (f : LinExt P) :
    erasedSuccRank x (eraseExt x f) + 1 = succRank f x := by
  dsimp only [erasedSuccRank, succRank]
  by_cases h : (succSet x).Nonempty
  · have h' : (Finset.univ.filter (fun u : { u : P // u ≠ x } => x < u.1)).Nonempty := by
      obtain ⟨u, hu⟩ := h
      simp only [succSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact ⟨⟨u, ne_of_gt hu⟩, by simp [hu]⟩
    simp only [h', h, ↓reduceDIte]
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro u hu
      simp only [succSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hgt : (f.1 x).val < (f.1 u).val := Fin.lt_def.mp (f.2 hu)
      have hnotlt : ¬ ((f.1 u).val < (f.1 x).val) := not_lt.mpr (le_of_lt hgt)
      have hr : rank (eraseExt x f) ⟨u, ne_of_gt hu⟩ + 1 = rank f u := by
        simp only [rank, eraseExt_val, hnotlt, ↓reduceIte]
        omega
      rw [← hr]
      exact Nat.add_le_add_right (Finset.inf'_le (fun v => rank (eraseExt x f) v) (by simp [hu])) 1
    · have hle : Finset.inf' (succSet x) h (fun v => rank f v) - 1 ≤
          Finset.inf' (Finset.univ.filter (fun u : { u : P // u ≠ x } => x < u.1)) h'
            (fun u => rank (eraseExt x f) u) := by
        rw [Finset.le_inf'_iff]
        intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        have hgt : (f.1 x).val < (f.1 u.1).val := Fin.lt_def.mp (f.2 hu)
        have hnotlt : ¬ ((f.1 u.1).val < (f.1 x).val) := not_lt.mpr (le_of_lt hgt)
        have hr : rank (eraseExt x f) u + 1 = rank f u.1 := by
          simp only [rank, eraseExt_val, hnotlt, ↓reduceIte]
          omega
        have hinf := Finset.inf'_le (fun v => rank f v) (by simp [succSet, hu] : u.1 ∈ succSet x)
        omega
      omega
  · have h' : ¬ (Finset.univ.filter (fun u : { u : P // u ≠ x } => x < u.1)).Nonempty := by
      rintro ⟨u, hu⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact h ⟨u.1, by simp [succSet, hu]⟩
    simp only [h', h, ↓reduceDIte]

/-- Fundamental erasure/insertion bijection:
    `LinExt P ≃ Σ g : LinExt (P \ {x}), Fin (legalSlots x g)`. -/
noncomputable def eraseInsertEquiv (x : P) :
    LinExt P ≃ Σ g : LinExt { u : P // u ≠ x }, Fin (legalSlots x g) :=
  { toFun := fun f =>
      ⟨eraseExt x f, ⟨rank f x - predRank f x - 1, by
        have h1 := predRank_lt_rank f x
        have h2 := rank_lt_succRank f x
        have hT := erasedPredRank_eraseExt x f
        have hS := erasedSuccRank_eraseExt x f
        dsimp [legalSlots]
        omega⟩⟩
    invFun := fun ⟨g, k⟩ => insertExt x g k
    left_inv := fun f => by
      apply Subtype.ext; ext u
      have hT := erasedPredRank_eraseExt x f
      have h1 := predRank_lt_rank f x
      have hpos : erasedPredRank x (eraseExt x f) + (rank f x - predRank f x - 1) = (f.1 x).val := by
        dsimp [rank] at h1 ⊢; omega
      by_cases hu : u = x
      · subst hu; rw [insertExt_val_self, hpos]
      · rw [insertExt_val_ne x _ _ hu, eraseExt_val, hpos]
        by_cases hlt : (f.1 u).val < (f.1 x).val
        · simp [hlt]
        · have hne : (f.1 u).val ≠ (f.1 x).val := fun hv => hu (f.1.injective (Fin.ext hv))
          have hnot : ¬ ((f.1 u).val - 1 < (f.1 x).val) := by omega
          simp only [hlt, hnot, ↓reduceIte]
          omega
    right_inv := fun ⟨g, k⟩ => by
      have her : eraseExt x (insertExt x g k) = g := by
        apply Subtype.ext; ext u
        rw [eraseExt_val, insertExt_val_ne x g k u.2, insertExt_val_self]
        by_cases hlt : (g.1 u).val < erasedPredRank x g + k.val
        · simp [hlt]
        · have hnot : ¬ ((g.1 u).val + 1 < erasedPredRank x g + k.val) := by omega
          simp [hlt, hnot]
      refine Sigma.ext her ?_
      rw [Fin.heq_ext_iff (by dsimp only; rw [her])]
      have hT : predRank (insertExt x g k) x = erasedPredRank x g := by
        rw [← erasedPredRank_eraseExt x (insertExt x g k), her]
      have hr : rank (insertExt x g k) x = erasedPredRank x g + k.val + 1 := by
        simp [rank, insertExt_val_self]
      dsimp
      omega }

lemma rank_insertExt_self (x : P) (g : LinExt { u : P // u ≠ x }) (k : Fin (legalSlots x g)) :
    rank (insertExt x g k) x = erasedPredRank x g + k.val + 1 := by
  simp [rank, insertExt_val_self]

lemma predRank_insertExt_self (x : P) (g : LinExt { u : P // u ≠ x }) (k : Fin (legalSlots x g)) :
    predRank (insertExt x g k) x = erasedPredRank x g := by
  have h1 := erasedPredRank_eraseExt x (insertExt x g k)
  have h2 : eraseExt x (insertExt x g k) = g := by
    have h := (eraseInsertEquiv x).right_inv ⟨g, k⟩
    exact congrArg Sigma.fst h
  rw [h2] at h1
  exact h1.symm

lemma succRank_insertExt_self (x : P) (g : LinExt { u : P // u ≠ x }) (k : Fin (legalSlots x g)) :
    succRank (insertExt x g k) x = erasedSuccRank x g + 1 := by
  have h1 := erasedSuccRank_eraseExt x (insertExt x g k)
  have h2 : eraseExt x (insertExt x g k) = g := by
    have h := (eraseInsertEquiv x).right_inv ⟨g, k⟩
    exact congrArg Sigma.fst h
  rw [h2] at h1
  exact h1.symm

/-- `w_x = E[S_x - rank x]` (Eq. 2.1). -/
lemma waitTime_eq_expect_succ_sub (x : P) :
    waitTime P x = expect P (fun f => (succRank f x : ℝ) - (rank f x : ℝ)) := by
  unfold waitTime expRank
  rw [← expect_sub]
  simp only [expect]
  congr 1
  have hLHS : ∑ f : LinExt P, ((rank f x : ℝ) - (predRank f x : ℝ)) =
      ∑ p : (Σ g : LinExt { u : P // u ≠ x }, Fin (legalSlots x g)),
        ((p.2.val + 1 : ℕ) : ℝ) := by
    refine Fintype.sum_equiv (eraseInsertEquiv x) _ _ ?_
    intro f
    have h : insertExt x (eraseInsertEquiv x f).1 (eraseInsertEquiv x f).2 = f :=
      (eraseInsertEquiv x).left_inv f
    have hr := rank_insertExt_self x (eraseInsertEquiv x f).1 (eraseInsertEquiv x f).2
    have hp := predRank_insertExt_self x (eraseInsertEquiv x f).1 (eraseInsertEquiv x f).2
    rw [h] at hr hp
    rw [hr, hp]
    push_cast; ring
  have hRHS : ∑ f : LinExt P, ((succRank f x : ℝ) - (rank f x : ℝ)) =
      ∑ p : (Σ g : LinExt { u : P // u ≠ x }, Fin (legalSlots x g)),
        ((legalSlots x p.1 - p.2.val : ℕ) : ℝ) := by
    refine Fintype.sum_equiv (eraseInsertEquiv x) _ _ ?_
    intro f
    have h : insertExt x (eraseInsertEquiv x f).1 (eraseInsertEquiv x f).2 = f :=
      (eraseInsertEquiv x).left_inv f
    have hr := rank_insertExt_self x (eraseInsertEquiv x f).1 (eraseInsertEquiv x f).2
    have hs := succRank_insertExt_self x (eraseInsertEquiv x f).1 (eraseInsertEquiv x f).2
    rw [h] at hr hs
    rw [hr, hs]
    have hk := (eraseInsertEquiv x f).2.isLt
    have hT := erasedPredRank_lt_erasedSuccRank x (eraseInsertEquiv x f).1
    have hnat : (erasedSuccRank x (eraseInsertEquiv x f).1 + 1) -
        (erasedPredRank x (eraseInsertEquiv x f).1 + (eraseInsertEquiv x f).2.val + 1) =
        legalSlots x (eraseInsertEquiv x f).1 - (eraseInsertEquiv x f).2.val := by
      dsimp [legalSlots] at hk ⊢; omega
    have hle : erasedPredRank x (eraseInsertEquiv x f).1 + (eraseInsertEquiv x f).2.val + 1 ≤
        erasedSuccRank x (eraseInsertEquiv x f).1 + 1 := by
      dsimp [legalSlots] at hk; omega
    have hcast : ((erasedSuccRank x (eraseInsertEquiv x f).1 + 1 : ℕ) : ℝ) -
        ((erasedPredRank x (eraseInsertEquiv x f).1 + (eraseInsertEquiv x f).2.val + 1 : ℕ) : ℝ) =
        ((legalSlots x (eraseInsertEquiv x f).1 - (eraseInsertEquiv x f).2.val : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hle, hnat]
    exact hcast
  rw [hLHS, hRHS, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun g _ => ?_)
  let J := legalSlots x g
  refine Fintype.sum_equiv (finRev J) _ _ ?_
  intro k
  have hk := k.isLt
  have hnat : k.val + 1 = J - (J - 1 - k.val) := by omega
  simp only [finRev, Equiv.coe_fn_mk]
  exact_mod_cast hnat

/-- `2 h_x = E[T_x] + E[S_x]`. -/
lemma two_mul_expRank_eq (x : P) :
    2 * expRank P x =
      expect P (fun f => (predRank f x : ℝ)) + expect P (fun f => (succRank f x : ℝ)) := by
  have h := waitTime_eq_expect_succ_sub x
  rw [waitTime, expect_sub] at h
  change expRank P x - expect P (fun f => (predRank f x : ℝ)) =
    expect P (fun f => (succRank f x : ℝ)) - expRank P x at h
  linarith

/-- `w_x = E[(J + 1) / 2]` where `J(f) = S_x(f) - T_x(f) - 1 = legalSlots x (eraseExt x f)`. -/
lemma waitTime_eq_expect_slots (x : P) :
    waitTime P x = expect P (fun f => ((legalSlots x (eraseExt x f) : ℝ) + 1) / 2) := by
  have h1 := waitTime_eq_expect_succ_sub x
  have h2 : waitTime P x = expect P (fun f => (rank f x : ℝ) - (predRank f x : ℝ)) := by
    rw [waitTime, expRank, expect_sub]
  have hsum : 2 * waitTime P x =
      expect P (fun f => (succRank f x : ℝ) - (predRank f x : ℝ)) := by
    have : expect P (fun f => ((rank f x : ℝ) - (predRank f x : ℝ)) +
        ((succRank f x : ℝ) - (rank f x : ℝ))) =
        expect P (fun f => (succRank f x : ℝ) - (predRank f x : ℝ)) := by
      congr 1; funext f; ring
    rw [expect_add] at this
    linarith
  have hslot : ∀ f : LinExt P,
      (succRank f x : ℝ) - (predRank f x : ℝ) = (legalSlots x (eraseExt x f) : ℝ) + 1 := by
    intro f
    have hT := erasedPredRank_eraseExt x f
    have hS := erasedSuccRank_eraseExt x f
    have hlt := erasedPredRank_lt_erasedSuccRank x (eraseExt x f)
    dsimp [legalSlots]
    have hnat : succRank f x = (erasedSuccRank x (eraseExt x f) - erasedPredRank x (eraseExt x f)) +
        predRank f x + 1 := by omega
    have hreal : (succRank f x : ℝ) =
        ((erasedSuccRank x (eraseExt x f) - erasedPredRank x (eraseExt x f) : ℕ) : ℝ) +
        (predRank f x : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hdiv : expect P (fun f => ((legalSlots x (eraseExt x f) : ℝ) + 1) / 2) =
      expect P (fun f => (legalSlots x (eraseExt x f) : ℝ) + 1) / 2 := by
    simp only [div_eq_mul_inv]
    rw [show (fun f => ((legalSlots x (eraseExt x f) : ℝ) + 1) * (2 : ℝ)⁻¹) =
      (fun f => (2 : ℝ)⁻¹ * ((legalSlots x (eraseExt x f) : ℝ) + 1)) from by funext f; ring]
    rw [expect_mul_left, mul_comm]
  rw [hdiv]
  simp_rw [← hslot]
  linarith

lemma waitTime_ge_one (x : P) : 1 ≤ waitTime P x := by
  rw [waitTime_eq_expect_slots]
  have h : expect P (fun _ => (1 : ℝ)) ≤
      expect P (fun f => ((legalSlots x (eraseExt x f) : ℝ) + 1) / 2) := by
    apply expect_mono
    intro f
    have hpos : (1 : ℝ) ≤ (legalSlots x (eraseExt x f) : ℝ) := by
      exact_mod_cast legalSlots_pos x (eraseExt x f)
    linarith
  simpa [expect_const] using h

/-- `a_x = e(P \ {x}) / e(P)` (Eq. 2.1). -/
lemma firstSlotProb_eq_ratio (x : P) :
    firstSlotProb P x = (linExtCard { u : P // u ≠ x } : ℝ) / (linExtCard P : ℝ) := by
  rw [firstSlotProb, prob_eq_card_div]
  congr 1
  norm_cast
  have hbij : { f : LinExt P // rank f x = predRank f x + 1 } ≃ LinExt { u : P // u ≠ x } :=
    { toFun := fun f => eraseExt x f.1
      invFun := fun g => ⟨insertExt x g ⟨0, legalSlots_pos x g⟩, by
        rw [rank_insertExt_self, predRank_insertExt_self]; simp⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        have h := (eraseInsertEquiv x).left_inv f
        dsimp [eraseInsertEquiv] at h
        have h0 : rank f x - predRank f x - 1 = 0 := by omega
        convert h using 2
        ext; simp [h0]
      right_inv := fun g => by
        have h := (eraseInsertEquiv x).right_inv ⟨g, ⟨0, legalSlots_pos x g⟩⟩
        exact congrArg Sigma.fst h }
  simpa [linExtCard, Fintype.card_subtype] using Fintype.card_congr hbij

lemma firstSlotProb_pos (x : P) : 0 < firstSlotProb P x := by
  rw [firstSlotProb_eq_ratio]
  exact div_pos (linExtCard_pos_real _) (linExtCard_pos_real _)

/-- Comparable gap bound: `x < y → h_y - h_x ≥ max(w_x, w_y)` (Eq. 2.1). -/
lemma expRank_sub_ge_max_wait {x y : P} (hxy : x < y) :
    max (waitTime P x) (waitTime P y) ≤ expRank P y - expRank P x := by
  apply max_le
  · rw [waitTime_eq_expect_succ_sub]
    rw [expRank, expRank, ← expect_sub]
    apply expect_mono
    intro f
    have h := succRank_le_rank_of_lt f hxy
    have hreal : (succRank f x : ℝ) ≤ (rank f y : ℝ) := by exact_mod_cast h
    linarith
  · rw [waitTime]
    have h : expRank P x ≤ expect P (fun f => (predRank f y : ℝ)) := by
      rw [expRank]
      apply expect_mono
      intro f
      exact_mod_cast rank_le_predRank_of_lt f hxy
    linarith

/-- Every atom `Pr(rank x = k)` is at most `a_x`. -/
lemma prob_rank_eq_le_firstSlotProb (x : P) (k : ℕ) :
    prob P (fun f => rank f x = k) ≤ firstSlotProb P x := by
  rw [prob_eq_card_div, firstSlotProb_eq_ratio]
  apply div_le_div_of_nonneg_right _ (le_of_lt (linExtCard_pos_real P))
  norm_cast
  have hinj : Function.Injective (fun f : { f : LinExt P // rank f x = k } => eraseExt x f.1) := by
    intro ⟨f1, h1⟩ ⟨f2, h2⟩ heq
    dsimp at heq
    apply Subtype.ext
    have hT1 := erasedPredRank_eraseExt x f1
    have hT2 := erasedPredRank_eraseExt x f2
    rw [heq] at hT1
    have hT : predRank f1 x = predRank f2 x := hT1.symm.trans hT2
    apply (eraseInsertEquiv x).injective
    refine Sigma.ext heq ?_
    rw [Fin.heq_ext_iff (by simp only [eraseInsertEquiv, Equiv.coe_fn_mk, heq])]
    dsimp [eraseInsertEquiv]
    rw [h1, h2, hT]
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_subtype] at hle
  exact hle

/-- Every nonzero rank-difference atom `Pr(rank y - rank x = j)` is at most `a_x`. -/
lemma prob_rank_diff_le_firstSlotProb {x y : P} (hxy : x ≠ y) {j : ℤ} (_hj : j ≠ 0) :
    prob P (fun f => (rank f y : ℤ) - (rank f x : ℤ) = j) ≤ firstSlotProb P x := by
  rw [prob_eq_card_div, firstSlotProb_eq_ratio]
  apply div_le_div_of_nonneg_right _ (le_of_lt (linExtCard_pos_real P))
  norm_cast
  have hinj : Function.Injective
      (fun f : { f : LinExt P // (rank f y : ℤ) - (rank f x : ℤ) = j } => eraseExt x f.1) := by
    intro ⟨f1, h1⟩ ⟨f2, h2⟩ heq
    dsimp at heq
    apply Subtype.ext
    have hy : y ≠ x := hxy.symm
    have hgy : rank (eraseExt x f1) ⟨y, hy⟩ = rank (eraseExt x f2) ⟨y, hy⟩ := by rw [heq]
    have hrel : ∀ f : LinExt P,
        (rank f y : ℤ) - (rank f x : ℤ) =
          if (f.1 y).val < (f.1 x).val then
            (rank (eraseExt x f) ⟨y, hy⟩ : ℤ) - (rank f x : ℤ)
          else
            (rank (eraseExt x f) ⟨y, hy⟩ : ℤ) + 1 - (rank f x : ℤ) := by
      intro f
      have hne : (f.1 y).val ≠ (f.1 x).val := fun hv => hy (f.1.injective (Fin.ext hv))
      split_ifs with hlt
      · simp [rank, eraseExt_val, hlt]
      · simp only [rank, eraseExt_val, hlt, ↓reduceIte]
        omega
    have hsign : ∀ f : LinExt P,
        ((f.1 y).val < (f.1 x).val ↔ (rank f y : ℤ) - (rank f x : ℤ) < 0) := by
      intro f; simp [rank]
    have hrx : rank f1 x = rank f2 x := by
      have r1 := hrel f1
      have r2 := hrel f2
      have s1 : (f1.1 y).val < (f1.1 x).val ↔ j < 0 := by rw [hsign, h1]
      have s2 : (f2.1 y).val < (f2.1 x).val ↔ j < 0 := by rw [hsign, h2]
      by_cases hjn : j < 0
      · have hs1 : (f1.1 y).val < (f1.1 x).val := s1.mpr hjn
        have hs2 : (f2.1 y).val < (f2.1 x).val := s2.mpr hjn
        simp only [hs1, ↓reduceIte] at r1
        simp only [hs2, ↓reduceIte] at r2
        omega
      · have hs1 : ¬ ((f1.1 y).val < (f1.1 x).val) := fun h => hjn (s1.mp h)
        have hs2 : ¬ ((f2.1 y).val < (f2.1 x).val) := fun h => hjn (s2.mp h)
        simp only [hs1, ↓reduceIte] at r1
        simp only [hs2, ↓reduceIte] at r2
        omega
    have hT1 := erasedPredRank_eraseExt x f1
    have hT2 := erasedPredRank_eraseExt x f2
    rw [heq] at hT1
    have hT : predRank f1 x = predRank f2 x := hT1.symm.trans hT2
    apply (eraseInsertEquiv x).injective
    refine Sigma.ext heq ?_
    rw [Fin.heq_ext_iff (by simp only [eraseInsertEquiv, Equiv.coe_fn_mk, heq])]
    dsimp [eraseInsertEquiv]
    rw [hrx, hT]
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_subtype] at hle
  exact hle

/-- For a minimal element `x`, `2 h_x = E[S_x]` and `2 h_x ≤ n + 1 - |U_x|`. -/
lemma two_mul_expRank_minimal {x : P} (hx : ∀ u : P, ¬ (u < x)) :
    2 * expRank P x = expect P (fun f => (succRank f x : ℝ)) := by
  have h := two_mul_expRank_eq x
  have h0 : expect P (fun f => (predRank f x : ℝ)) = 0 := by
    simp [predRank_eq_zero_of_isMin _ hx, expect_const]
  linarith

lemma two_mul_expRank_minimal_le {x : P} (hx : ∀ u : P, ¬ (u < x)) :
    2 * expRank P x ≤ (Fintype.card P : ℝ) + 1 - ((succSet x).card : ℝ) := by
  rw [two_mul_expRank_minimal hx]
  have h : expect P (fun f => (succRank f x : ℝ)) ≤
      expect P (fun _ => (Fintype.card P : ℝ) + 1 - ((succSet x).card : ℝ)) := by
    apply expect_mono
    intro f
    have hle := succRank_le_sub_card f x
    have hreal : (succRank f x : ℝ) + ((succSet x).card : ℝ) ≤ (Fintype.card P : ℝ) + 1 := by
      exact_mod_cast hle
    linarith
  simpa [expect_const] using h

/-- For a minimal element `x`, `w_x = h_x`, so `x < y → h_y ≥ 2 h_x`. -/
lemma waitTime_minimal {x : P} (hx : ∀ u : P, ¬ (u < x)) :
    waitTime P x = expRank P x := by
  rw [waitTime]
  have h0 : expect P (fun f => (predRank f x : ℝ)) = 0 := by
    simp [predRank_eq_zero_of_isMin _ hx, expect_const]
  linarith

lemma expRank_ge_two_mul_of_min_lt {x y : P} (hx : ∀ u : P, ¬ (u < x)) (hxy : x < y) :
    2 * expRank P x ≤ expRank P y := by
  have h := expRank_sub_ge_max_wait hxy
  have hw := waitTime_minimal hx
  have hle : waitTime P x ≤ expRank P y - expRank P x := le_trans (le_max_left _ _) h
  linarith

/-- For a minimal element `x`, `a_x = Pr(rank f x = 1)`. -/
lemma firstSlotProb_minimal {x : P} (hx : ∀ u : P, ¬ (u < x)) :
    firstSlotProb P x = prob P (fun f => rank f x = 1) := by
  simp only [firstSlotProb, predRank_eq_zero_of_isMin _ hx, zero_add]

/-- For an isolated element `z`, `h_z = (n + 1) / 2` and `Pr(z ◁ x) = h_x / (n + 1)` for all `x ≠ z`. -/
lemma isolated_expRank_and_probLt {z : P}
    (hz : ∀ u : P, u ≠ z → ¬ (u ≤ z) ∧ ¬ (z ≤ u)) :
    expRank P z = ((Fintype.card P : ℝ) + 1) / 2 ∧
    ∀ x : P, x ≠ z → probLt P z x = expRank P x / ((Fintype.card P : ℝ) + 1) := by
  have hmin : ∀ u : P, ¬ (u < z) := fun u hu => (hz u (ne_of_lt hu)).1 (le_of_lt hu)
  have hmax : ∀ u : P, ¬ (z < u) := fun u hu => (hz u (ne_of_gt hu)).2 (le_of_lt hu)
  have hT : ∀ g : LinExt { u : P // u ≠ z }, erasedPredRank z g = 0 := by
    intro g
    dsimp only [erasedPredRank]
    have hem : ¬ (Finset.univ.filter (fun u : { u : P // u ≠ z } => u.1 < z)).Nonempty := by
      rintro ⟨u, hu⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hmin u.1 hu
    simp only [hem, ↓reduceDIte]
  have hS : ∀ g : LinExt { u : P // u ≠ z }, erasedSuccRank z g = Fintype.card P := by
    intro g
    dsimp only [erasedSuccRank]
    have hem : ¬ (Finset.univ.filter (fun u : { u : P // u ≠ z } => z < u.1)).Nonempty := by
      rintro ⟨u, hu⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      exact hmax u.1 hu
    simp only [hem, ↓reduceDIte]
  have hJ : ∀ g : LinExt { u : P // u ≠ z }, legalSlots z g = Fintype.card P := by
    intro g; simp [legalSlots, hT g, hS g]
  have hez : expRank P z = ((Fintype.card P : ℝ) + 1) / 2 := by
    have h1 := two_mul_expRank_minimal hmin
    have h2 : ∀ f : LinExt P, succRank f z = Fintype.card P + 1 := by
      intro f
      have h := erasedSuccRank_eraseExt z f
      rw [hS] at h; exact h.symm
    simp_rw [h2] at h1
    rw [expect_const] at h1
    push_cast at h1
    linarith
  refine ⟨hez, ?_⟩
  intro x hxz
  let Q := { u : P // u ≠ z }
  have hcard_pos : (0 : ℝ) < (Fintype.card P : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  have hsum_lt : ∑ f : LinExt P, (if f.1 z < f.1 x then (1 : ℝ) else 0) =
      ∑ g : LinExt Q, (rank g ⟨x, hxz⟩ : ℝ) := by
    rw [← (Fintype.sum_equiv (eraseInsertEquiv z).symm _ _ (fun _ => rfl)), Fintype.sum_sigma]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    have hiff : ∀ k : Fin (legalSlots z g),
        ((insertExt z g k).1 z < (insertExt z g k).1 x) ↔ k.val < rank g ⟨x, hxz⟩ := by
      intro k
      rw [Fin.lt_def, insertExt_val_self, insertExt_val_ne z g k hxz, hT g, zero_add]
      unfold rank
      split_ifs with hlt <;> constructor <;> intro h <;> omega
    simp only [eraseInsertEquiv, Equiv.coe_fn_symm_mk]
    simp_rw [hiff]
    rw [Finset.sum_boole]
    have hfilt : (Finset.univ.filter (fun k : Fin (legalSlots z g) => k.val < rank g ⟨x, hxz⟩)).card =
        rank g ⟨x, hxz⟩ := by
      have hrle : rank g ⟨x, hxz⟩ ≤ legalSlots z g := by
        rw [hJ g]
        have hcardQ := card_subtype_ne z
        have := rank_le_card g ⟨x, hxz⟩
        omega
      have heq : (Finset.univ.filter (fun k : Fin (legalSlots z g) => k.val < rank g ⟨x, hxz⟩)).card =
          (Finset.range (rank g ⟨x, hxz⟩)).card := by
        refine Finset.card_bij (fun k _ => k.val) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
          exact Finset.mem_range.mpr hk
        · intro k1 _ k2 _ h; exact Fin.ext h
        · intro m hm
          have hlt := Finset.mem_range.mp hm
          exact ⟨⟨m, lt_of_lt_of_le hlt hrle⟩, by simp [hlt], rfl⟩
      rw [heq, Finset.card_range]
    exact_mod_cast hfilt
  have hsum_rk : ∑ f : LinExt P, (rank f x : ℝ) =
      ((Fintype.card P : ℝ) + 1) * ∑ g : LinExt Q, (rank g ⟨x, hxz⟩ : ℝ) := by
    have hpt : ∀ f : LinExt P,
        (rank f x : ℝ) = (rank (eraseExt z f) ⟨x, hxz⟩ : ℝ) +
          if f.1 z < f.1 x then 1 else 0 := by
      intro f
      have hne : (f.1 x).val ≠ (f.1 z).val := fun hv => hxz (f.1.injective (Fin.ext hv))
      have hlt_iff : f.1 z < f.1 x ↔ ¬ ((f.1 x).val < (f.1 z).val) := by
        rw [Fin.lt_def]; omega
      simp only [rank, eraseExt_val, hlt_iff]
      split_ifs with hlt
      · push_cast; ring
      · have hpos : 1 ≤ (f.1 x).val := by omega
        have hnat : (f.1 x).val + 1 = ((f.1 x).val - 1 + 1) + 1 := by omega
        exact_mod_cast hnat
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [hsum_lt]
    have h1 : ∑ f : LinExt P, (rank (eraseExt z f) ⟨x, hxz⟩ : ℝ) =
        (Fintype.card P : ℝ) * ∑ g : LinExt Q, (rank g ⟨x, hxz⟩ : ℝ) := by
      rw [← (Fintype.sum_equiv (eraseInsertEquiv z).symm _ _ (fun _ => rfl)), Fintype.sum_sigma]
      have hfst : ∀ (g : LinExt Q) (k : Fin (legalSlots z g)),
          eraseExt z ((eraseInsertEquiv z).symm ⟨g, k⟩) = g := by
        intro g k
        have h := (eraseInsertEquiv z).right_inv ⟨g, k⟩
        exact congrArg Sigma.fst h
      simp_rw [hfst]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hJ, nsmul_eq_mul,
        ← Finset.mul_sum]
      rfl
    rw [h1]; ring
  rw [probLt, prob_eq_expect, expect, expRank, expect, hsum_lt, hsum_rk]
  have hne : (Fintype.card P : ℝ) + 1 ≠ 0 := by linarith
  field_simp [hne, linExtCard_ne_zero P]

end InsertionErasure

end PosetNeighbors0311
