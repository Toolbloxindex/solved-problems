module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace SantaClaus134

open Classical

section SimplicialComplex

/-- An abstract finite simplicial complex on vertex type `V`, including the empty face. -/
structure SimpComplex (V : Type*) where
  mem : Finset V → Prop
  empty_mem : mem ∅
  down : ∀ {s t : Finset V}, s ⊆ t → mem t → mem s

/-- The full simplex on `V`. -/
def fullSimplex (V : Type*) : SimpComplex V where
  mem _ := True
  empty_mem := trivial
  down _ _ := trivial

/-- The independence complex `K(G)` of a simple graph `G`. -/
def indepComplex {V : Type*} (G : SimpleGraph V) : SimpComplex V where
  mem s := ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v
  empty_mem := fun _ hu => (Finset.notMem_empty _ hu).elim
  down hst ht u hu v hv := ht u (hst hu) v (hst hv)

/-- Restriction of a simplicial complex to faces contained in a subset `S`. -/
def SimpComplex.restrict {V : Type*} (K : SimpComplex V) (S : Finset V) : SimpComplex V where
  mem s := K.mem s ∧ s ⊆ S
  empty_mem := ⟨K.empty_mem, Finset.empty_subset S⟩
  down hst ht := ⟨K.down hst ht.1, Finset.Subset.trans hst ht.2⟩

end SimplicialComplex

section PermHelpers

/-- Helper: if a function on `Fin n → V` negates under every adjacent transposition,
then it is alternating under all permutations of `Fin n`. -/
lemma alt_of_adj_swap {V : Type*} {n : ℕ} {f : (Fin n → V) → ℝ}
    (hadj : ∀ (t : Fin n → V) (a b : Fin n), b.1 = a.1 + 1 →
      f (t ∘ Equiv.swap a b) = - f t) :
    ∀ (t : Fin n → V) (σ : Equiv.Perm (Fin n)),
      f (t ∘ σ) = (Equiv.Perm.sign σ : ℝ) * f t := by
  have hswap_lt : ∀ (d : ℕ) (a b : Fin n), b.1 - a.1 = d → a < b →
      ∀ t : Fin n → V, f (t ∘ Equiv.swap a b) = - f t := by
    intro d
    induction d with
    | zero =>
      intro a b hsub hlt
      have hlt' : a.1 < b.1 := hlt
      omega
    | succ d ih =>
      intro a b hsub hlt t
      have hlt' : a.1 < b.1 := hlt
      by_cases hd : d = 0
      · subst hd
        exact hadj t a b (by omega)
      · let c : Fin n := ⟨b.1 - 1, by omega⟩
        have hlt_ac : a < c := by change a.1 < b.1 - 1; omega
        have hsub_ac : c.1 - a.1 = d := by change b.1 - 1 - a.1 = d; omega
        have hcb : b.1 = c.1 + 1 := by change b.1 = b.1 - 1 + 1; omega
        have hconj : Equiv.swap a b = Equiv.swap c b * Equiv.swap a c * Equiv.swap c b := by
          apply Equiv.ext
          intro x
          have hab : a ≠ b := ne_of_lt hlt
          have hac : a ≠ c := ne_of_lt hlt_ac
          have hcb_ne : c ≠ b := by
            intro h; have : c.1 = b.1 := congrArg Fin.val h; change b.1 - 1 = b.1 at this; omega
          change Equiv.swap a b x = Equiv.swap c b (Equiv.swap a c (Equiv.swap c b x))
          by_cases h1 : x = a
          · rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac hab,
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases h2 : x = b
            · rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac hab]
            · by_cases h3 : x = c
              · rw [h3, Equiv.swap_apply_of_ne_of_ne hac.symm hcb_ne, Equiv.swap_apply_left,
                  Equiv.swap_apply_of_ne_of_ne hab.symm hcb_ne.symm, Equiv.swap_apply_right]
              · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h2,
                  Equiv.swap_apply_of_ne_of_ne h1 h3, Equiv.swap_apply_of_ne_of_ne h3 h2]
        have hstep1 : ∀ s : Fin n → V, f (s ∘ Equiv.swap c b) = - f s :=
          fun s => hadj s c b hcb
        have hcomp : t ∘ Equiv.swap a b = ((t ∘ Equiv.swap c b) ∘ Equiv.swap a c) ∘ Equiv.swap c b := by
          rw [hconj]; rfl
        rw [hcomp, hstep1, ih a c hsub_ac hlt_ac, hstep1]
        ring
  have hswap : ∀ (a b : Fin n), a ≠ b → ∀ t : Fin n → V,
      f (t ∘ Equiv.swap a b) = - f t := by
    intro a b hab t
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hswap_lt (b.1 - a.1) a b rfl hlt t
    · rw [Equiv.swap_comm]
      exact hswap_lt (a.1 - b.1) b a rfl hgt t
  intro t σ
  induction σ using Equiv.Perm.swap_induction_on generalizing t with
  | one =>
    simp
  | swap_mul σ a b hab ih =>
    have hcomp : t ∘ (Equiv.swap a b * σ) = (t ∘ Equiv.swap a b) ∘ σ := rfl
    rw [hcomp, ih (t ∘ Equiv.swap a b), hswap a b hab t]
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]

/-- Explicit equivalence `V × (Fin k → V) ≃ (Fin (k + 1) → V)` via `Fin.insertNth i`. -/
def finInsertEquiv {V : Type*} {k : ℕ} (i : Fin (k + 1)) :
    V × (Fin k → V) ≃ (Fin (k + 1) → V) where
  toFun p := Fin.insertNth (α := fun _ => V) i p.1 p.2
  invFun t := (t i, t ∘ Fin.succAbove i)
  left_inv p := by
    apply Prod.ext
    · exact Fin.insertNth_apply_same (α := fun _ => V) i p.1 p.2
    · funext j
      exact Fin.insertNth_apply_succAbove (α := fun _ => V) i p.1 p.2 j
  right_inv t := by
    funext j
    by_cases hj : j = i
    · rw [hj]
      exact Fin.insertNth_apply_same (α := fun _ => V) i (t i) (t ∘ Fin.succAbove i)
    · rcases Fin.exists_succAbove_eq hj with ⟨r, rfl⟩
      exact Fin.insertNth_apply_succAbove (α := fun _ => V) i (t i) (t ∘ Fin.succAbove i) r

lemma fin_succAbove_succ_succ {k : ℕ} (i : Fin (k + 1)) (r : Fin k) :
    Fin.succAbove i.succ r.succ = (Fin.succAbove i r).succ := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp <;> omega

lemma swap_adj_succAbove_left {k : ℕ} {a b : Fin (k + 1)} (hab : b.1 = a.1 + 1) :
    Equiv.swap a b ∘ Fin.succAbove a = Fin.succAbove b := by
  funext j
  simp only [Function.comp_apply]
  by_cases hj : j.1 < a.1
  · have hjb : j.1 < b.1 := by omega
    have h1 : Fin.succAbove a j = ⟨j.1, by omega⟩ := by
      ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hj, ↓reduceIte]
    have h2 : Fin.succAbove b j = ⟨j.1, by omega⟩ := by
      ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hjb, ↓reduceIte]
    have hne1 : Fin.succAbove a j ≠ a := fun h => by
      have := congrArg Fin.val (h1.symm.trans h); dsimp at this; omega
    have hne2 : Fin.succAbove a j ≠ b := fun h => by
      have := congrArg Fin.val (h1.symm.trans h); dsimp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, h1, h2]
  · by_cases hjeq : j.1 = a.1
    · have hjb : j.1 < b.1 := by omega
      have h1 : Fin.succAbove a j = b := by
        ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hj, ↓reduceIte]; dsimp; omega
      have h2 : Fin.succAbove b j = a := by
        ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hjb, ↓reduceIte]; omega
      rw [h1, Equiv.swap_apply_right, h2]
    · have hgt : a.1 < j.1 := by omega
      have hjb : ¬ j.1 < b.1 := by omega
      have h1 : Fin.succAbove a j = ⟨j.1 + 1, by omega⟩ := by
        ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hj, ↓reduceIte]; rfl
      have h2 : Fin.succAbove b j = ⟨j.1 + 1, by omega⟩ := by
        ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hjb, ↓reduceIte]; rfl
      have hne1 : Fin.succAbove a j ≠ a := fun h => by
        have := congrArg Fin.val (h1.symm.trans h); dsimp at this; omega
      have hne2 : Fin.succAbove a j ≠ b := fun h => by
        have := congrArg Fin.val (h1.symm.trans h); dsimp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, h1, h2]

lemma swap_adj_succAbove_right {k : ℕ} {a b : Fin (k + 1)} (hab : b.1 = a.1 + 1) :
    Equiv.swap a b ∘ Fin.succAbove b = Fin.succAbove a := by
  rw [← swap_adj_succAbove_left hab]
  ext j
  simp

/-- Lift a permutation of `Fin k` to `Fin (k + 1)` fixing `0`. -/
def liftPermSucc {k : ℕ} (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun := Fin.cases 0 (fun i => (σ i).succ)
  invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
  left_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp
  right_inv x := by
    refine Fin.cases ?_ ?_ x
    · simp
    · intro i; simp

lemma liftPermSucc_zero {k : ℕ} (σ : Equiv.Perm (Fin k)) : liftPermSucc σ 0 = 0 := rfl

lemma liftPermSucc_succ {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    liftPermSucc σ i.succ = (σ i).succ := rfl

lemma cons_comp_liftPermSucc {V : Type*} {k : ℕ} (v : V) (t : Fin k → V)
    (σ : Equiv.Perm (Fin k)) :
    Fin.cons v (t ∘ σ) = (Fin.cons v t) ∘ liftPermSucc σ := by
  ext x
  refine Fin.cases ?_ ?_ x
  · simp [liftPermSucc]
  · intro i; simp [liftPermSucc]

lemma sign_liftPermSucc {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (liftPermSucc σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : liftPermSucc (1 : Equiv.Perm (Fin k)) = 1 := by
      ext x; refine Fin.cases ?_ ?_ x <;> simp [liftPermSucc]
    rw [h1]; simp
  | swap_mul σ a b hab ih =>
    have hmul : liftPermSucc (Equiv.swap a b * σ) =
        Equiv.swap a.succ b.succ * liftPermSucc σ := by
      ext x
      refine Fin.cases ?_ ?_ x
      · simp [liftPermSucc, Equiv.swap_apply_def, (Fin.succ_ne_zero _).symm]
      · intro i
        simp only [liftPermSucc_succ, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
        by_cases h1 : σ i = a
        · simp [h1]
        · by_cases h2 : σ i = b
          · simp [h2, Fin.succ_injective _ |>.eq_iff, hab.symm]
          · simp [h1, h2]
    rw [hmul, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, ih,
      Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap (Fin.succ_injective _ |>.ne hab)]

/-- Swap `i` and `i + 1` in `Fin.insertNth` shifts the insertion point by 1. -/
lemma insertNth_succ_eq_swap {V : Type*} {k : ℕ} (v : V) (s : Fin k → V)
    (m : ℕ) (hm : m + 1 < k + 1) :
    Fin.insertNth (α := fun _ => V) ⟨m + 1, hm⟩ v s =
      (Fin.insertNth (α := fun _ => V) ⟨m, Nat.lt_of_succ_lt hm⟩ v s) ∘
        Equiv.swap ⟨m, Nat.lt_of_succ_lt hm⟩ ⟨m + 1, hm⟩ := by
  let a : Fin (k + 1) := ⟨m, Nat.lt_of_succ_lt hm⟩
  let b : Fin (k + 1) := ⟨m + 1, hm⟩
  have hab : b.1 = a.1 + 1 := rfl
  funext x
  change Fin.insertNth (α := fun _ => V) b v s x =
    Fin.insertNth (α := fun _ => V) a v s (Equiv.swap a b x)
  by_cases hxb : x = b
  · rw [hxb, Equiv.swap_apply_right, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  · rcases Fin.exists_succAbove_eq hxb with ⟨j, rfl⟩
    rw [Fin.insertNth_apply_succAbove]
    have hsw : Equiv.swap a b (Fin.succAbove b j) = Fin.succAbove a j :=
      congrFun (swap_adj_succAbove_right hab) j
    rw [hsw, Fin.insertNth_apply_succAbove]

end PermHelpers

section AlternatingChains

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Alternating real chains/cochains of face cardinality `k` supported on `K`. -/
def Alt (K : SimpComplex V) (k : ℕ) : Submodule ℝ ((Fin k → V) → ℝ) where
  carrier := { f | (∀ t : Fin k → V, ¬ K.mem (Finset.univ.image t) → f t = 0) ∧
    (∀ (t : Fin k → V) (σ : Equiv.Perm (Fin k)), f (t ∘ σ) = (Equiv.Perm.sign σ : ℝ) * f t) }
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => by simp⟩
  add_mem' := fun {f g} hf hg =>
    ⟨fun t ht => by simp [hf.1 t ht, hg.1 t ht],
     fun t σ => by simp [hf.2 t σ, hg.2 t σ, mul_add]⟩
  smul_mem' := fun c {f} hf =>
    ⟨fun t ht => by simp [hf.1 t ht],
     fun t σ => by simp [hf.2 t σ]; ring⟩

omit [Fintype V] in
lemma alt_support {K : SimpComplex V} {k : ℕ} (f : Alt K k)
    {t : Fin k → V} (ht : ¬ K.mem (Finset.univ.image t)) : f.1 t = 0 :=
  f.2.1 t ht

omit [Fintype V] in
lemma alt_perm {K : SimpComplex V} {k : ℕ} (f : Alt K k)
    (t : Fin k → V) (σ : Equiv.Perm (Fin k)) :
    f.1 (t ∘ σ) = (Equiv.Perm.sign σ : ℝ) * f.1 t :=
  f.2.2 t σ

omit [Fintype V] in
lemma alt_eq_zero_of_eq {K : SimpComplex V} {k : ℕ} (f : Alt K k)
    {t : Fin k → V} {i j : Fin k} (hij : i ≠ j) (ht : t i = t j) :
    f.1 t = 0 := by
  have hcomp : t ∘ Equiv.swap i j = t := by
    ext x
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact ht.symm
    · subst h2; exact ht
    · rfl
  have hperm := alt_perm f t (Equiv.swap i j)
  rw [hcomp, Equiv.Perm.sign_swap hij] at hperm
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hperm
  linarith

omit [Fintype V] in
lemma alt_eq_zero_of_not_inj {K : SimpComplex V} {k : ℕ} (f : Alt K k)
    {t : Fin k → V} (ht : ¬ Function.Injective t) : f.1 t = 0 := by
  unfold Function.Injective at ht
  push Not at ht
  rcases ht with ⟨i, j, hEq, hne⟩
  exact alt_eq_zero_of_eq f hne hEq

omit [Fintype V] in
lemma alt_insertNth {K : SimpComplex V} {k : ℕ} (f : Alt K (k + 1))
    (i : Fin (k + 1)) (v : V) (s : Fin k → V) :
    f.1 (Fin.insertNth i v s) = (-1 : ℝ) ^ (i : ℕ) * f.1 (Fin.cons v s) := by
  rcases i with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (⟨0, hm⟩ : Fin (k + 1)) = 0 := rfl
    rw [h0, Fin.insertNth_zero]
    simp
  | succ m ih =>
    rw [insertNth_succ_eq_swap v s m hm]
    rw [alt_perm f]
    have hne : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin (k + 1)) ≠ ⟨m + 1, hm⟩ := by
      intro h; have h1 : m = m + 1 := congrArg Fin.val h; omega
    rw [Equiv.Perm.sign_swap hne]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [ih (Nat.lt_of_succ_lt hm)]
    rw [pow_succ]
    ring

/-- Raw coboundary on functions `(Fin k → V) → ℝ`. -/
def rawCoboundary {k : ℕ} (f : (Fin k → V) → ℝ) (t : Fin (k + 1) → V) : ℝ :=
  ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * f (t ∘ Fin.succAbove i)

omit [Fintype V] [DecidableEq V] in
/-- Raw coboundary preserves the alternating property. -/
lemma rawCoboundary_perm {k : ℕ} {f : (Fin k → V) → ℝ}
    (hf : ∀ (s : Fin k → V) (σ : Equiv.Perm (Fin k)), f (s ∘ σ) = (Equiv.Perm.sign σ : ℝ) * f s)
    (t : Fin (k + 1) → V) (σ : Equiv.Perm (Fin (k + 1))) :
    rawCoboundary f (t ∘ σ) = (Equiv.Perm.sign σ : ℝ) * rawCoboundary f t := by
  refine alt_of_adj_swap (f := rawCoboundary f) ?_ t σ
  intro s a b hab_val
  let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap a b
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have hswap_a : (s ∘ sw) ∘ Fin.succAbove a = s ∘ Fin.succAbove b := by
    rw [Function.comp_assoc, swap_adj_succAbove_left hab_val]
  have hswap_b : (s ∘ sw) ∘ Fin.succAbove b = s ∘ Fin.succAbove a := by
    rw [Function.comp_assoc, swap_adj_succAbove_right hab_val]
  have hterm_other : ∀ i : Fin (k + 1), i ≠ a → i ≠ b →
      (-1 : ℝ) ^ (i : ℕ) * f ((s ∘ sw) ∘ Fin.succAbove i) =
        - ((-1 : ℝ) ^ (i : ℕ) * f (s ∘ Fin.succAbove i)) := by
    intro i hia hib
    have ha_img : ∃ j : Fin k, Fin.succAbove i j = a :=
      Fin.exists_succAbove_eq (Ne.symm hia)
    have hb_img : ∃ j : Fin k, Fin.succAbove i j = b :=
      Fin.exists_succAbove_eq (Ne.symm hib)
    rcases ha_img with ⟨ja, hja⟩
    rcases hb_img with ⟨jb, hjb⟩
    have hjab : ja ≠ jb := fun h => hab (hja ▸ hjb ▸ congrArg (Fin.succAbove i) h)
    have hcomp : (s ∘ sw) ∘ Fin.succAbove i = (s ∘ Fin.succAbove i) ∘ Equiv.swap ja jb := by
      ext j
      simp only [Function.comp_apply, Equiv.swap_apply_def, sw]
      by_cases h1 : j = ja
      · subst h1; simp [hja, hjb]
      · by_cases h2 : j = jb
        · subst h2; simp [h1, hja, hjb, hab.symm]
        · have hne1 : Fin.succAbove i j ≠ a := fun h => h1 (Fin.succAbove_right_injective (h.trans hja.symm))
          have hne2 : Fin.succAbove i j ≠ b := fun h => h2 (Fin.succAbove_right_injective (h.trans hjb.symm))
          simp [h1, h2, hne1, hne2]
    rw [hcomp, hf, Equiv.Perm.sign_swap hjab]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring
  unfold rawCoboundary
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun i _ => sw i) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => sw.injective h)
    (fun i _ => ⟨sw i, Finset.mem_univ _, by simp [sw]⟩) ?_
  intro i _
  by_cases hia : i = a
  · rw [hia]
    have hsw : sw a = b := Equiv.swap_apply_left a b
    rw [hsw, hswap_a]
    rw [hab_val, pow_succ]; ring
  · by_cases hib : i = b
    · rw [hib]
      have hsw : sw b = a := Equiv.swap_apply_right a b
      rw [hsw, hswap_b]
      rw [hab_val, pow_succ]; ring
    · have hsw : sw i = i := Equiv.swap_apply_of_ne_of_ne hia hib
      rw [hsw]
      exact hterm_other i hia hib

/-- Coboundary operator `d : Alt K k →ₗ[ℝ] Alt K (k + 1)`. -/
def coboundary (K : SimpComplex V) (k : ℕ) : Alt K k →ₗ[ℝ] Alt K (k + 1) where
  toFun f :=
    ⟨fun t => if K.mem (Finset.univ.image t) then rawCoboundary f.1 t else 0,
     ⟨fun t ht => by simp [ht],
      fun t σ => by
        have himg : Finset.univ.image (t ∘ σ) = Finset.univ.image t := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
          exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
        change (if K.mem (Finset.univ.image (t ∘ σ)) then rawCoboundary f.1 (t ∘ σ) else 0) =
          (Equiv.Perm.sign σ : ℝ) * (if K.mem (Finset.univ.image t) then rawCoboundary f.1 t else 0)
        rw [himg]
        split_ifs
        · exact rawCoboundary_perm f.2.2 t σ
        · simp⟩⟩
  map_add' f g := by
    ext t
    change (if K.mem (Finset.univ.image t) then rawCoboundary (f.1 + g.1) t else 0) =
      (if K.mem (Finset.univ.image t) then rawCoboundary f.1 t else 0) +
      (if K.mem (Finset.univ.image t) then rawCoboundary g.1 t else 0)
    split_ifs
    · simp [rawCoboundary, mul_add, Finset.sum_add_distrib]
    · simp
  map_smul' c f := by
    ext t
    change (if K.mem (Finset.univ.image t) then rawCoboundary (c • f.1) t else 0) =
      c * (if K.mem (Finset.univ.image t) then rawCoboundary f.1 t else 0)
    split_ifs
    · simp only [rawCoboundary, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    · simp

omit [Fintype V] in
lemma coboundary_apply (K : SimpComplex V) (k : ℕ) (f : Alt K k) (t : Fin (k + 1) → V) :
    (coboundary K k f).1 t = if K.mem (Finset.univ.image t) then rawCoboundary f.1 t else 0 := rfl

omit [Fintype V] in
/-- `d ∘ d = 0` on alternating cochains. -/
lemma coboundary_comp_coboundary (K : SimpComplex V) (k : ℕ) (f : Alt K k) :
    coboundary K (k + 1) (coboundary K k f) = 0 := by
  ext t
  change (if K.mem (Finset.univ.image t) then
    rawCoboundary (fun s => if K.mem (Finset.univ.image s) then rawCoboundary f.1 s else 0) t else 0) = 0
  split_ifs with ht
  · have hmem_sub : ∀ i : Fin (k + 2), K.mem (Finset.univ.image (t ∘ Fin.succAbove i)) := by
      intro i
      refine K.down ?_ ht
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      exact Finset.mem_image.mpr ⟨Fin.succAbove i j, Finset.mem_univ _, rfl⟩
    unfold rawCoboundary
    simp only [hmem_sub, ↓reduceIte, Finset.mul_sum]
    -- Split the double sum into `i ≤ j.castSucc` and `j.castSucc < i` and cancel via `succAbove_succAbove`.
    have hsplit :
        ∑ i : Fin (k + 2), ∑ j : Fin (k + 1),
          (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (j : ℕ) * f.1 ((t ∘ Fin.succAbove i) ∘ Fin.succAbove j)) =
        ∑ p : Fin (k + 2) × Fin (k + 1),
          (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * f.1 (t ∘ Fin.succAbove p.1 ∘ Fin.succAbove p.2)) :=
      (Fintype.sum_prod_type (fun p : Fin (k + 2) × Fin (k + 1) =>
        (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * f.1 (t ∘ Fin.succAbove p.1 ∘ Fin.succAbove p.2)))).symm
    rw [hsplit]
    let S1 : Finset (Fin (k + 2) × Fin (k + 1)) :=
      Finset.univ.filter (fun p => p.1 ≤ p.2.castSucc)
    let S2 : Finset (Fin (k + 2) × Fin (k + 1)) :=
      Finset.univ.filter (fun p => ¬ (p.1 ≤ p.2.castSucc))
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (k + 2) × Fin (k + 1) => p.1 ≤ p.2.castSucc)]
    have hneg :
        ∑ p ∈ S1, (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * f.1 (t ∘ Fin.succAbove p.1 ∘ Fin.succAbove p.2)) =
        - ∑ p ∈ S2, (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * f.1 (t ∘ Fin.succAbove p.1 ∘ Fin.succAbove p.2)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (p.2.succ, ⟨p.1.1, by
          have hp := (Finset.mem_filter.mp ‹_›).2
          have h1 : p.1.1 ≤ p.2.1 := hp
          have h2 : p.2.1 < k + 1 := p.2.2
          omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢
        have hp' : p.1.1 ≤ p.2.1 := hp
        change p.1.1 < p.2.1 + 1
        omega
      · intro p1 hp1 p2 hp2 hEq
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at hEq
        ext <;> omega
      · intro q hq
        simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
        have hqgt : q.2.1 < q.1.1 := hq
        have hqpos : 0 < q.1.1 := by omega
        refine ⟨(q.2.castSucc, ⟨q.1.1 - 1, by omega⟩), ?_, ?_⟩
        · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          change q.2.1 ≤ q.1.1 - 1
          omega
        · ext
          · change q.1.1 - 1 + 1 = q.1.1; omega
          · rfl
      · intro p hp
        simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp_le : p.1.1 ≤ p.2.1 := hp
        let i' : Fin (k + 1) := ⟨p.1.1, by have := p.2.2; omega⟩
        have hcomp : Fin.succAbove p.1 ∘ Fin.succAbove p.2 =
            Fin.succAbove p.2.succ ∘ Fin.succAbove i' := by
          ext x
          simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, i']
          by_cases hx1 : x.1 < p.1.1
          · have hx2 : x.1 < p.2.1 := by omega
            have hx3 : x.1 < p.2.1 + 1 := by omega
            simp [hx1, hx2, hx3]
          · by_cases hx2 : x.1 < p.2.1
            · have hx3 : x.1 + 1 < p.2.1 + 1 := by omega
              simp [hx1, hx2, hx3]
            · have hx3 : ¬ x.1 + 1 < p.2.1 + 1 := by omega
              have hx4 : ¬ x.1 + 1 < p.1.1 := by omega
              simp [hx1, hx2, hx3, hx4]
        rw [hcomp]
        change (-1 : ℝ) ^ p.1.1 * ((-1 : ℝ) ^ p.2.1 * f.1 (t ∘ Fin.succAbove p.2.succ ∘ Fin.succAbove i')) =
          -((-1 : ℝ) ^ (p.2.1 + 1) * ((-1 : ℝ) ^ p.1.1 * f.1 (t ∘ Fin.succAbove p.2.succ ∘ Fin.succAbove i')))
        rw [pow_succ]; ring
    linarith
  · rfl

/-- Raw weighted adjoint (for `w = 1`, this is the simplicial boundary operator `∂`). -/
def rawWeightedAdjoint (w : V → ℝ) {k : ℕ} (f : (Fin (k + 1) → V) → ℝ) (t : Fin k → V) : ℝ :=
  ∑ v : V, w v * f (Fin.cons v t)

/-- Weighted adjoint operator `d*_w : Alt K (k + 1) →ₗ[ℝ] Alt K k`. -/
def weightedAdjoint (K : SimpComplex V) (w : V → ℝ) (k : ℕ) :
    Alt K (k + 1) →ₗ[ℝ] Alt K k where
  toFun f :=
    ⟨rawWeightedAdjoint w f.1,
     ⟨fun t ht => by
        unfold rawWeightedAdjoint
        refine Finset.sum_eq_zero (fun v _ => ?_)
        have hnot : ¬ K.mem (Finset.univ.image (Fin.cons v t)) := by
          intro hmem
          apply ht
          refine K.down ?_ hmem
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, rfl⟩
        simp [alt_support f hnot],
      fun t σ => by
        unfold rawWeightedAdjoint
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [cons_comp_liftPermSucc, alt_perm f, sign_liftPermSucc]
        ring⟩⟩
  map_add' f g := by
    ext t
    simp [rawWeightedAdjoint, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext t
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      rawWeightedAdjoint, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring

lemma weightedAdjoint_apply (K : SimpComplex V) (w : V → ℝ) (k : ℕ) (f : Alt K (k + 1))
    (t : Fin k → V) :
    (weightedAdjoint K w k f).1 t = rawWeightedAdjoint w f.1 t := rfl

/-- `d*_w ∘ d*_w = 0`. -/
lemma weightedAdjoint_comp_weightedAdjoint (K : SimpComplex V) (w : V → ℝ) (k : ℕ)
    (f : Alt K (k + 2)) :
    weightedAdjoint K w k (weightedAdjoint K w (k + 1) f) = 0 := by
  ext t
  simp only [weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero, Pi.zero_apply,
    rawWeightedAdjoint, Finset.mul_sum]
  have hswap :
      ∑ u : V, ∑ v : V, w u * (w v * f.1 (Fin.cons v (Fin.cons u t))) =
      - ∑ u : V, ∑ v : V, w u * (w v * f.1 (Fin.cons v (Fin.cons u t))) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hcomp : Fin.cons u (Fin.cons v t) =
        (Fin.cons v (Fin.cons u t)) ∘ Equiv.swap (0 : Fin (k + 2)) 1 := by
      ext x
      refine Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) x
      · simp [Equiv.swap_apply_left]
      · simp [Equiv.swap_apply_right]
      · intro j
        have h0 : j.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
        have h1 : j.succ.succ ≠ (1 : Fin (k + 2)) := by
          intro h
          have : j.1 + 2 = 1 := congrArg Fin.val h
          omega
        simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
    have hne01 : (0 : Fin (k + 2)) ≠ 1 := Fin.zero_ne_one
    rw [hcomp, alt_perm f, Equiv.Perm.sign_swap hne01]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    ring
  linarith

/-- Augmented simplicial boundary operator `∂ : Alt K (k + 1) →ₗ[ℝ] Alt K k`. -/
def boundary (K : SimpComplex V) (k : ℕ) : Alt K (k + 1) →ₗ[ℝ] Alt K k :=
  weightedAdjoint K (fun _ => 1) k

lemma boundary_comp_boundary (K : SimpComplex V) (k : ℕ) (f : Alt K (k + 2)) :
    boundary K k (boundary K (k + 1) f) = 0 :=
  weightedAdjoint_comp_weightedAdjoint K (fun _ => 1) k f

/-- Weighted inner product on alternating functions of cardinality `k`. -/
def wInner (w : V → ℝ) {k : ℕ} (f g : (Fin k → V) → ℝ) : ℝ :=
  ∑ t : Fin k → V, (∏ i : Fin k, w (t i)) * f t * g t

omit [DecidableEq V] in
lemma wInner_symm (w : V → ℝ) {k : ℕ} (f g : (Fin k → V) → ℝ) :
    wInner w f g = wInner w g f := by
  unfold wInner
  refine Finset.sum_congr rfl (fun t _ => by ring)

omit [DecidableEq V] in
lemma wInner_self_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {k : ℕ} (f : (Fin k → V) → ℝ) :
    0 ≤ wInner w f f := by
  unfold wInner
  refine Finset.sum_nonneg (fun t _ => ?_)
  have hprod : 0 ≤ ∏ i : Fin k, w (t i) := Finset.prod_nonneg (fun i _ => hw (t i))
  have hsq : 0 ≤ f t * f t := mul_self_nonneg (f t)
  nlinarith

omit [DecidableEq V] in
lemma wInner_self_eq_zero_iff {w : V → ℝ} (hw : ∀ v, 0 < w v) {k : ℕ}
    {f : (Fin k → V) → ℝ} : wInner w f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    ext t
    have hnn : ∀ s : Fin k → V, 0 ≤ (∏ i : Fin k, w (s i)) * f s * f s := by
      intro s
      have hprod : 0 ≤ ∏ i : Fin k, w (s i) := Finset.prod_nonneg (fun i _ => le_of_lt (hw (s i)))
      have hsq : 0 ≤ f s * f s := mul_self_nonneg (f s)
      nlinarith
    have ht0 : (∏ i : Fin k, w (t i)) * f t * f t = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hnn s)).mp h0 t (Finset.mem_univ t)
    have hprod_pos : 0 < ∏ i : Fin k, w (t i) :=
      Finset.prod_pos (fun i _ => hw (t i))
    have hsq0 : f t * f t = 0 := by
      have hmul : (∏ i : Fin k, w (t i)) * (f t * f t) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hprod_pos)
    exact mul_self_eq_zero.mp hsq0
  · rintro rfl
    simp [wInner]

/-- Weighted adjoint identity: `⟪d f, h⟫_w = (k + 1) * ⟪f, d*_w h⟫_w`. -/
lemma wInner_coboundary (K : SimpComplex V) (w : V → ℝ) (k : ℕ)
    (f : Alt K k) (h : Alt K (k + 1)) :
    wInner w (coboundary K k f).1 h.1 =
      ((k + 1 : ℕ) : ℝ) * wInner w f.1 (weightedAdjoint K w k h).1 := by
  unfold wInner
  have hstep1 :
      ∑ t : Fin (k + 1) → V, (∏ j : Fin (k + 1), w (t j)) * (coboundary K k f).1 t * h.1 t =
      ∑ t : Fin (k + 1) → V, ∑ i : Fin (k + 1),
        (∏ j : Fin (k + 1), w (t j)) * ((-1 : ℝ) ^ (i : ℕ) * f.1 (t ∘ Fin.succAbove i)) * h.1 t := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    change (∏ j : Fin (k + 1), w (t j)) *
        (if K.mem (Finset.univ.image t) then rawCoboundary f.1 t else 0) * h.1 t = _
    by_cases ht : K.mem (Finset.univ.image t)
    · simp only [ht, ↓reduceIte, rawCoboundary, Finset.mul_sum, Finset.sum_mul]
    · simp only [ht, ↓reduceIte, alt_support h ht, mul_zero, Finset.sum_const_zero]
  rw [hstep1, Finset.sum_comm]
  have hterm : ∀ i : Fin (k + 1),
      ∑ t : Fin (k + 1) → V,
        (∏ j : Fin (k + 1), w (t j)) * ((-1 : ℝ) ^ (i : ℕ) * f.1 (t ∘ Fin.succAbove i)) * h.1 t =
      ∑ s : Fin k → V, (∏ j : Fin k, w (s j)) * f.1 s * (weightedAdjoint K w k h).1 s := by
    intro i
    let e : V × (Fin k → V) ≃ (Fin (k + 1) → V) := finInsertEquiv i
    rw [← Fintype.sum_equiv e
      (fun p => (∏ j : Fin (k + 1), w (e p j)) * ((-1 : ℝ) ^ (i : ℕ) * f.1 (e p ∘ Fin.succAbove i)) * h.1 (e p))
      (fun t => (∏ j : Fin (k + 1), w (t j)) * ((-1 : ℝ) ^ (i : ℕ) * f.1 (t ∘ Fin.succAbove i)) * h.1 t)
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp only [weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, rawWeightedAdjoint, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have he_eq : e (v, s) = Fin.insertNth (α := fun _ => V) i v s := rfl
    rw [he_eq]
    have hcomp : Fin.insertNth (α := fun _ => V) i v s ∘ Fin.succAbove i = s := by
      ext j; exact Fin.insertNth_apply_succAbove (α := fun _ => V) i v s j
    have hprod : ∏ j : Fin (k + 1), w (Fin.insertNth (α := fun _ => V) i v s j) = w v * ∏ j : Fin k, w (s j) := by
      rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same (α := fun _ => V)]
      congr 1
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Fin.insertNth_apply_succAbove (α := fun _ => V)]
    rw [hcomp, hprod, alt_insertNth h i v s]
    have hsign : (-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ) = 1 := by
      rw [← mul_pow]; norm_num
    calc
      w v * (∏ j : Fin k, w (s j)) * ((-1 : ℝ) ^ (i : ℕ) * f.1 s) *
          ((-1 : ℝ) ^ (i : ℕ) * h.1 (Fin.cons v s))
          = (∏ j : Fin k, w (s j)) * f.1 s * (w v * h.1 (Fin.cons v s)) *
            ((-1 : ℝ) ^ (i : ℕ) * (-1 : ℝ) ^ (i : ℕ)) := by ring
      _ = (∏ j : Fin k, w (s j)) * f.1 s * (w v * h.1 (Fin.cons v s)) := by rw [hsign, mul_one]
  simp [hterm]

/-- Weighted Hodge identity on the full simplex `Δ(V)`:
`(d_Δ (d*_w f) + d*_w (d_Δ f)) t = (∑ v, w v) * f t`. -/
lemma hodge_identity_fullSimplex (w : V → ℝ) (k : ℕ) (f : Alt (fullSimplex V) (k + 1)) :
    (coboundary (fullSimplex V) k (weightedAdjoint (fullSimplex V) w k f) +
      weightedAdjoint (fullSimplex V) w (k + 1) (coboundary (fullSimplex V) (k + 1) f)).1 =
    (∑ v : V, w v) • f.1 := by
  ext t
  change (coboundary (fullSimplex V) k (weightedAdjoint (fullSimplex V) w k f)).1 t +
      (weightedAdjoint (fullSimplex V) w (k + 1) (coboundary (fullSimplex V) (k + 1) f)).1 t =
      (∑ v : V, w v) * f.1 t
  rw [coboundary_apply, weightedAdjoint_apply]
  have hmem1 : (fullSimplex V).mem (Finset.univ.image t) := trivial
  simp only [hmem1, ↓reduceIte, rawCoboundary, rawWeightedAdjoint]
  simp_rw [weightedAdjoint_apply, coboundary_apply]
  have hmem2 : ∀ v : V, (fullSimplex V).mem (Finset.univ.image (Fin.cons v t)) := fun _ => trivial
  simp only [hmem2, ↓reduceIte, rawCoboundary, rawWeightedAdjoint]
  have h1 :
      ∑ v : V, w v * ∑ j : Fin (k + 2), (-1 : ℝ) ^ (j : ℕ) * f.1 (Fin.cons v t ∘ Fin.succAbove j) =
      (∑ v : V, w v) * f.1 t -
      ∑ v : V, w v * ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * f.1 (Fin.cons v (t ∘ Fin.succAbove i)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Fin.sum_univ_succ]
    have h0 : Fin.cons v t ∘ Fin.succAbove (0 : Fin (k + 2)) = t := by
      ext i; simp [Fin.succAbove_zero]
    have hsucc : ∀ i : Fin (k + 1),
        Fin.cons v t ∘ Fin.succAbove i.succ = Fin.cons v (t ∘ Fin.succAbove i) := by
      intro i; ext j
      refine Fin.cases ?_ ?_ j
      · simp [Fin.succAbove_ne_zero_zero]
      · intro r; simp
    simp only [Fin.val_zero, pow_zero, one_mul, h0, Fin.val_succ, pow_succ, hsucc]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    have hneg :
        ∑ i : Fin (k + 1), w v * ((-1 : ℝ) ^ (i : ℕ) * -1 * f.1 (Fin.cons v (t ∘ Fin.succAbove i))) =
        - ∑ i : Fin (k + 1), w v * ((-1 : ℝ) ^ (i : ℕ) * f.1 (Fin.cons v (t ∘ Fin.succAbove i))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => by ring)
    linarith
  have h2 :
      ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * ∑ v : V, w v * f.1 (Fin.cons v (t ∘ Fin.succAbove i)) =
      ∑ v : V, w v * ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * f.1 (Fin.cons v (t ∘ Fin.succAbove i)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun i _ => by ring))
  linarith

/-- Raw cone/join operator prepending vertex `u`. -/
def rawJoin1 (u : V) {k : ℕ} (c : (Fin k → V) → ℝ) (t : Fin (k + 1) → V) : ℝ :=
  ∑ i : Fin (k + 1), if t i = u then (-1 : ℝ) ^ (i : ℕ) * c (t ∘ Fin.succAbove i) else 0

omit [Fintype V] in
lemma rawJoin1_perm (u : V) {k : ℕ} {c : (Fin k → V) → ℝ}
    (hc : ∀ (s : Fin k → V) (σ : Equiv.Perm (Fin k)), c (s ∘ σ) = (Equiv.Perm.sign σ : ℝ) * c s)
    (t : Fin (k + 1) → V) (σ : Equiv.Perm (Fin (k + 1))) :
    rawJoin1 u c (t ∘ σ) = (Equiv.Perm.sign σ : ℝ) * rawJoin1 u c t := by
  refine alt_of_adj_swap (f := rawJoin1 u c) ?_ t σ
  intro s a b hab_val
  let sw : Equiv.Perm (Fin (k + 1)) := Equiv.swap a b
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; omega
  have hswap_a : (s ∘ sw) ∘ Fin.succAbove a = s ∘ Fin.succAbove b := by
    rw [Function.comp_assoc, swap_adj_succAbove_left hab_val]
  have hswap_b : (s ∘ sw) ∘ Fin.succAbove b = s ∘ Fin.succAbove a := by
    rw [Function.comp_assoc, swap_adj_succAbove_right hab_val]
  unfold rawJoin1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun i _ => sw i) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => sw.injective h)
    (fun i _ => ⟨sw i, Finset.mem_univ _, by simp [sw]⟩) ?_
  intro i _
  by_cases hia : i = a
  · rw [hia]
    have hsw : sw a = b := Equiv.swap_apply_left a b
    rw [hsw, Function.comp_apply, hsw, hswap_a]
    split_ifs
    · rw [hab_val, pow_succ]; ring
    · simp
  · by_cases hib : i = b
    · rw [hib]
      have hsw : sw b = a := Equiv.swap_apply_right a b
      rw [hsw, Function.comp_apply, hsw, hswap_b]
      split_ifs
      · rw [hab_val, pow_succ]; ring
      · simp
    · have hsw : sw i = i := Equiv.swap_apply_of_ne_of_ne hia hib
      rw [hsw, Function.comp_apply, hsw]
      split_ifs
      · rcases Fin.exists_succAbove_eq (Ne.symm hia) with ⟨ja, hja⟩
        rcases Fin.exists_succAbove_eq (Ne.symm hib) with ⟨jb, hjb⟩
        have hjab : ja ≠ jb := fun h => hab (hja ▸ hjb ▸ congrArg (Fin.succAbove i) h)
        have hcomp : (s ∘ sw) ∘ Fin.succAbove i = (s ∘ Fin.succAbove i) ∘ Equiv.swap ja jb := by
          ext j
          simp only [Function.comp_apply, Equiv.swap_apply_def, sw]
          by_cases h1 : j = ja
          · subst h1; simp [hja, hjb]
          · by_cases h2 : j = jb
            · subst h2; simp [h1, hja, hjb, hab.symm]
            · have hne1 : Fin.succAbove i j ≠ a :=
                fun h => h1 (Fin.succAbove_right_injective (h.trans hja.symm))
              have hne2 : Fin.succAbove i j ≠ b :=
                fun h => h2 (Fin.succAbove_right_injective (h.trans hjb.symm))
              simp [h1, h2, hne1, hne2]
        rw [hcomp, hc, Equiv.Perm.sign_swap hjab]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        ring
      · simp

/-- Unconditional cone boundary identity at cardinality `0`: `∂(join1 u c) = c`. -/
lemma rawBoundary_rawJoin1_zero (u : V) (c : (Fin 0 → V) → ℝ) (t : Fin 0 → V) :
    rawWeightedAdjoint (fun _ => 1) (rawJoin1 u c) t = c t := by
  unfold rawWeightedAdjoint rawJoin1
  have hterm : ∀ v : V,
      1 * (∑ i : Fin 1, if Fin.cons (α := fun _ => V) v t i = u then
        (-1 : ℝ) ^ (i : ℕ) * c (Fin.cons (α := fun _ => V) v t ∘ Fin.succAbove i) else 0) =
      if v = u then c t else 0 := by
    intro v
    rw [one_mul, Fin.sum_univ_one]
    have hcomp : Fin.cons (α := fun _ => V) v t ∘ Fin.succAbove (0 : Fin 1) = t := by
      ext i; exact i.elim0
    rw [hcomp]
    simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ u]
  simp only [Finset.mem_univ, ↓reduceIte]

/-- Unconditional cone boundary identity at cardinality `k + 1`:
`∂(join1 u c) + join1 u (∂ c) = c`. -/
lemma rawBoundary_rawJoin1_succ (u : V) {k : ℕ} (c : (Fin (k + 1) → V) → ℝ)
    (t : Fin (k + 1) → V) :
    rawWeightedAdjoint (fun _ => 1) (rawJoin1 u c) t +
      rawJoin1 u (rawWeightedAdjoint (fun _ => 1) c) t = c t := by
  unfold rawWeightedAdjoint rawJoin1
  simp only [one_mul]
  have h1 :
      ∑ v : V, ∑ j : Fin (k + 2),
        (if Fin.cons (α := fun _ => V) v t j = u then (-1 : ℝ) ^ (j : ℕ) * c (Fin.cons v t ∘ Fin.succAbove j) else 0) =
      c t - ∑ i : Fin (k + 1),
        (if t i = u then (-1 : ℝ) ^ (i : ℕ) * ∑ v : V, c (Fin.cons v (t ∘ Fin.succAbove i)) else 0) := by
    have hsplit : ∀ v : V,
        ∑ j : Fin (k + 2),
          (if Fin.cons (α := fun _ => V) v t j = u then (-1 : ℝ) ^ (j : ℕ) * c (Fin.cons v t ∘ Fin.succAbove j) else 0) =
        (if v = u then c t else 0) -
        ∑ i : Fin (k + 1),
          (if t i = u then (-1 : ℝ) ^ (i : ℕ) * c (Fin.cons v (t ∘ Fin.succAbove i)) else 0) := by
      intro v
      rw [Fin.sum_univ_succ]
      have h0 : Fin.cons (α := fun _ => V) v t ∘ Fin.succAbove (0 : Fin (k + 2)) = t := by
        ext i; simp [Fin.succAbove_zero]
      have hsucc : ∀ i : Fin (k + 1),
          Fin.cons (α := fun _ => V) v t ∘ Fin.succAbove i.succ = Fin.cons v (t ∘ Fin.succAbove i) := by
        intro i; ext j
        refine Fin.cases ?_ ?_ j
        · simp [Fin.succAbove_ne_zero_zero]
        · intro r; simp
      simp only [Fin.cons_zero, Fin.val_zero, pow_zero, one_mul, h0, Fin.cons_succ, Fin.val_succ,
        pow_succ, hsucc]
      have hneg :
          ∑ i : Fin (k + 1),
            (if t i = u then (-1 : ℝ) ^ (i : ℕ) * -1 * c (Fin.cons v (t ∘ Fin.succAbove i)) else 0) =
          - ∑ i : Fin (k + 1),
            (if t i = u then (-1 : ℝ) ^ (i : ℕ) * c (Fin.cons v (t ∘ Fin.succAbove i)) else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)
      linarith
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ u (fun _ => c t)]
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs
    · rw [Finset.mul_sum]
    · simp only [Finset.sum_const_zero]
  linarith

end AlternatingChains

section HomologyAndEta

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cycle predicate at face cardinality `k` (for `k = 0`, every chain is a cycle). -/
def IsCycle (K : SimpComplex V) : (k : ℕ) → Alt K k → Prop
  | 0, _ => True
  | m + 1, z => boundary K m z = 0

/-- Boundary predicate at face cardinality `k`. -/
def IsBoundary (K : SimpComplex V) (k : ℕ) (z : Alt K k) : Prop :=
  ∃ b : Alt K (k + 1), boundary K k b = z

/-- Nonvanishing reduced homology in degree `k - 1` (face cardinality `k`). -/
def HasNonzeroHomology (K : SimpComplex V) (k : ℕ) : Prop :=
  ∃ z : Alt K k, IsCycle K k z ∧ ¬ IsBoundary K k z

/-- Homological connectivity `η(K) = min { k : ℕ | H̃_{k-1}(K) ≠ 0 } ∈ ℕ∞`. -/
def complexEta (K : SimpComplex V) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ k : ℕ, n = (k : ℕ∞) ∧ HasNonzeroHomology K k }

/-- Homological connectivity `η(G) = η(K(G))` of a finite simple graph `G`. -/
def graphEta (G : SimpleGraph V) : ℕ∞ :=
  complexEta (indepComplex G)

lemma complexEta_le_of_hasNonzeroHomology {K : SimpComplex V} {k : ℕ}
    (h : HasNonzeroHomology K k) : complexEta K ≤ k :=
  sInf_le ⟨k, rfl, h⟩

lemma isBoundary_of_lt_complexEta {K : SimpComplex V} {k : ℕ}
    (hlt : (k : ℕ∞) < complexEta K) {z : Alt K k} (hz : IsCycle K k z) :
    IsBoundary K k z := by
  by_contra hnb
  have hle : complexEta K ≤ k := complexEta_le_of_hasNonzeroHomology ⟨z, hz, hnb⟩
  exact not_lt_of_ge hle hlt

lemma exists_hasNonzeroHomology_of_complexEta_eq {K : SimpComplex V} {k : ℕ}
    (hk : complexEta K = (k : ℕ∞)) : HasNonzeroHomology K k := by
  let S : Set ℕ∞ := { n : ℕ∞ | ∃ m : ℕ, n = (m : ℕ∞) ∧ HasNonzeroHomology K m }
  let T : Set ℕ := { m : ℕ | HasNonzeroHomology K m }
  have hTne : T.Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    have hSE : S = ∅ := by
      ext n; simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨m, _, hm⟩
      have : m ∈ T := hm
      rw [hE] at this
      exact this
    have htop : complexEta K = ⊤ := by
      unfold complexEta
      change sInf S = ⊤
      rw [hSE, sInf_empty]
    rw [hk] at htop
    exact ENat.natCast_ne_top k htop
  have hm : sInf T ∈ T := Nat.sInf_mem hTne
  have hinf_eq : complexEta K = ((sInf T : ℕ) : ℕ∞) := by
    unfold complexEta
    change sInf S = ((sInf T : ℕ) : ℕ∞)
    apply le_antisymm
    · exact sInf_le ⟨sInf T, rfl, hm⟩
    · refine le_sInf ?_
      rintro _ ⟨m, rfl, hhom⟩
      exact Nat.cast_le.mpr (Nat.sInf_le hhom)
  have hkm : (k : ℕ∞) = ((sInf T : ℕ) : ℕ∞) := hk.symm.trans hinf_eq
  have : k = sInf T := Nat.cast_injective hkm
  rw [this]
  exact hm

lemma graphEta_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : graphEta G = 0 := by
  apply le_antisymm _ zero_le
  apply complexEta_le_of_hasNonzeroHomology (k := 0)
  let z : Alt (indepComplex G) 0 :=
    ⟨fun _ => 1,
     ⟨fun t ht => by
        exfalso
        apply ht
        have hempty : Finset.univ.image t = ∅ := by
          ext x; exact (IsEmpty.false x).elim
        rw [hempty]
        exact (indepComplex G).empty_mem,
      fun t σ => by
        have h1 : σ = 1 := Subsingleton.elim σ 1
        simp [h1]⟩⟩
  refine ⟨z, trivial, ?_⟩
  rintro ⟨b, hb⟩
  have h0 := congrArg (fun x : Alt (indepComplex G) 0 => x.1 Fin.elim0) hb
  simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, rawWeightedAdjoint,
    Finset.univ_eq_empty, Finset.sum_empty, z] at h0
  norm_num at h0

lemma one_le_graphEta_of_nonempty [Nonempty V] (G : SimpleGraph V) : (1 : ℕ∞) ≤ graphEta G := by
  refine le_sInf ?_
  rintro _ ⟨k, rfl, z, hz_cyc, hz_nb⟩
  cases k with
  | zero =>
    exfalso
    apply hz_nb
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let c : ℝ := z.1 Fin.elim0
    let b : Alt (indepComplex G) 1 :=
      ⟨fun t => if t 0 = v₀ then c else 0,
       ⟨fun t ht => by
          exfalso
          apply ht
          intro u hu w hw hadj
          rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
          have : i = j := Subsingleton.elim i j
          subst this
          exact G.loopless.irrefl _ hadj,
        fun t σ => by
          have h1 : σ = 1 := Subsingleton.elim σ 1
          simp [h1]⟩⟩
    refine ⟨b, ?_⟩
    ext t
    have ht : t = Fin.elim0 := Subsingleton.elim t Fin.elim0
    subst ht
    simp [boundary, weightedAdjoint, rawWeightedAdjoint, b, c]
  | succ m =>
    exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le m))

lemma graphEta_eq_top_of_isolated {G : SimpleGraph V} {v₀ : V}
    (hiso : ∀ u : V, ¬ G.Adj v₀ u) : graphEta G = ⊤ := by
  unfold graphEta complexEta
  rw [sInf_eq_top]
  rintro _ ⟨k, rfl, z, hz_cyc, hz_nb⟩
  exfalso
  apply hz_nb
  let b : Alt (indepComplex G) (k + 1) :=
    ⟨rawJoin1 v₀ z.1,
     ⟨fun t ht => by
        unfold rawJoin1
        refine Finset.sum_eq_zero (fun i _ => ?_)
        split_ifs with hti
        · have hnot : ¬ (indepComplex G).mem (Finset.univ.image (t ∘ Fin.succAbove i)) := by
            intro hmem
            apply ht
            intro x hx y hy hadj
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
            by_cases ha : a = i
            · subst ha; rw [hti] at hadj; exact hiso _ hadj
            · by_cases hb : b = i
              · subst hb; rw [hti] at hadj; exact hiso _ (G.adj_symm hadj)
              · rcases Fin.exists_succAbove_eq ha with ⟨a', rfl⟩
                rcases Fin.exists_succAbove_eq hb with ⟨b', rfl⟩
                exact hmem _ (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩)
                  _ (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, rfl⟩) hadj
          simp [alt_support z hnot]
        · rfl,
      fun t σ => rawJoin1_perm v₀ z.2.2 t σ⟩⟩
  refine ⟨b, ?_⟩
  ext t
  cases k with
  | zero =>
    exact rawBoundary_rawJoin1_zero v₀ z.1 t
  | succ m =>
    have hcone := rawBoundary_rawJoin1_succ v₀ z.1 t
    have hz0 : rawWeightedAdjoint (fun _ => 1) z.1 = 0 := by
      ext s
      exact congrArg (fun f : Alt (indepComplex G) m => f.1 s) hz_cyc
    have hjoin0 : rawJoin1 v₀ (rawWeightedAdjoint (fun _ => 1) z.1) t = 0 := by
      rw [hz0]; simp [rawJoin1]
    change rawWeightedAdjoint (fun _ => 1) (rawJoin1 v₀ z.1) t = z.1 t
    linarith

/-- Isomorphic simplicial complexes have identical homological connectivity. -/
lemma complexEta_equiv {W : Type*} [Fintype W] [DecidableEq W]
    {K₁ : SimpComplex V} {K₂ : SimpComplex W} (e : V ≃ W)
    (he : ∀ s : Finset V, K₁.mem s ↔ K₂.mem (s.image e)) :
    complexEta K₁ = complexEta K₂ := by
  have hhom : ∀ k : ℕ, HasNonzeroHomology K₁ k ↔ HasNonzeroHomology K₂ k := by
    intro k
    let mapAlt : ∀ m, Alt K₁ m → Alt K₂ m := fun m f =>
      ⟨fun t => f.1 (e.symm ∘ t),
       ⟨fun t ht => by
          apply alt_support f
          intro hmem
          apply ht
          have hmem2 := (he _).mp hmem
          have himg : (Finset.univ.image (e.symm ∘ t)).image e = Finset.univ.image t := by
            ext w
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
            constructor
            · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (e.apply_symm_apply _).symm⟩
            · rintro ⟨i, rfl⟩; exact ⟨e.symm (t i), ⟨i, rfl⟩, e.apply_symm_apply _⟩
          exact himg ▸ hmem2,
        fun t σ => alt_perm f (e.symm ∘ t) σ⟩⟩
    let invAlt : ∀ m, Alt K₂ m → Alt K₁ m := fun m g =>
      ⟨fun t => g.1 (e ∘ t),
       ⟨fun t ht => by
          apply alt_support g
          intro hmem
          apply ht
          have himg : Finset.univ.image (e ∘ t) = (Finset.univ.image t).image e := by
            ext w
            simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
            exact ⟨fun ⟨i, hi⟩ => ⟨t i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
          exact (he _).mpr (himg ▸ hmem),
        fun t σ => alt_perm g (e ∘ t) σ⟩⟩
    have hmap_bd : ∀ m (f : Alt K₁ (m + 1)),
        boundary K₂ m (mapAlt (m + 1) f) = mapAlt m (boundary K₁ m f) := by
      intro m f
      ext t
      simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, rawWeightedAdjoint,
        mapAlt, one_mul]
      rw [← Fintype.sum_equiv e.symm (fun w => f.1 (e.symm ∘ Fin.cons w t))
        (fun v => f.1 (Fin.cons v (e.symm ∘ t)))]
      intro w
      exact congrArg f.1 (funext (fun i => Fin.cases rfl (fun _ => rfl) i))
    have hinv_bd : ∀ m (g : Alt K₂ (m + 1)),
        boundary K₁ m (invAlt (m + 1) g) = invAlt m (boundary K₂ m g) := by
      intro m g
      ext t
      simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, rawWeightedAdjoint,
        invAlt, one_mul]
      rw [← Fintype.sum_equiv e (fun v => g.1 (e ∘ Fin.cons v t))
        (fun w => g.1 (Fin.cons w (e ∘ t)))]
      intro v
      exact congrArg g.1 (funext (fun i => Fin.cases rfl (fun _ => rfl) i))
    have hinv_map : ∀ m (f : Alt K₁ m), invAlt m (mapAlt m f) = f := by
      intro m f; ext t; simp [mapAlt, invAlt, Function.comp_def]
    have hmap_inv : ∀ m (g : Alt K₂ m), mapAlt m (invAlt m g) = g := by
      intro m g; ext t; simp [mapAlt, invAlt, Function.comp_def]
    constructor
    · rintro ⟨z, hcyc, hnb⟩
      refine ⟨mapAlt k z, ?_, ?_⟩
      · cases k with
        | zero => trivial
        | succ m =>
          change boundary K₂ m (mapAlt (m + 1) z) = 0
          rw [hmap_bd, hcyc]
          ext t; rfl
      · rintro ⟨b, hb⟩
        apply hnb
        refine ⟨invAlt (k + 1) b, ?_⟩
        rw [hinv_bd, hb, hinv_map]
    · rintro ⟨z, hcyc, hnb⟩
      refine ⟨invAlt k z, ?_, ?_⟩
      · cases k with
        | zero => trivial
        | succ m =>
          change boundary K₁ m (invAlt (m + 1) z) = 0
          rw [hinv_bd, hcyc]
          ext t; rfl
      · rintro ⟨b, hb⟩
        apply hnb
        refine ⟨mapAlt (k + 1) b, ?_⟩
        rw [hmap_bd, hb, hmap_inv]
  unfold complexEta
  congr 1
  ext n
  simp [hhom]

/-- Graph isomorphism preserves `graphEta`. -/
lemma graphEta_congr {W : Type*} [Fintype W] [DecidableEq W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : G₁ ≃g G₂) :
    graphEta G₁ = graphEta G₂ := by
  refine complexEta_equiv e.toEquiv (fun s => ?_)
  constructor
  · intro hs x hx y hy hadj
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    exact hs u hu v hv ((e.map_rel_iff).mp hadj)
  · intro hs u hu v hv hadj
    exact hs (e u) (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      (e v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩) ((e.map_rel_iff).mpr hadj)

/-- Restriction of `K(G)` to faces contained in `S : Finset V` has the same `η` as the induced
subgraph on `{ v : V // v ∈ S }`. -/
lemma complexEta_restrict_eq_induce (G : SimpleGraph V) (S : Finset V) :
    complexEta ((indepComplex G).restrict S) =
      graphEta (G.induce { v : V | v ∈ S }) := by
  let K₁ := (indepComplex G).restrict S
  let K₂ := indepComplex (G.induce { v : V | v ∈ S })
  have hhom : ∀ k : ℕ, HasNonzeroHomology K₁ k ↔ HasNonzeroHomology K₂ k := by
    intro k
    let toSub : ∀ m, Alt K₁ m → Alt K₂ m := fun m f =>
      ⟨fun t => f.1 (fun i => (t i).1),
       ⟨fun t ht => by
          apply alt_support f
          intro ⟨hind, _⟩
          apply ht
          intro x hx y hy hadj
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          exact hind _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
            _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hadj,
        fun t σ => alt_perm f (fun i => (t i).1) σ⟩⟩
    let ofSub : ∀ m, Alt K₂ m → Alt K₁ m := fun m g =>
      ⟨fun t => if h : ∀ i, t i ∈ S then g.1 (fun i => ⟨t i, h i⟩) else 0,
       ⟨fun t ht => by
          change (if h : ∀ i, t i ∈ S then g.1 (fun i => ⟨t i, h i⟩) else 0) = 0
          split_ifs with hS
          · apply alt_support g
            intro hind
            apply ht
            refine ⟨?_, ?_⟩
            · intro u hu v hv hadj
              rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
              rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
              exact hind ⟨t i, hS i⟩ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
                ⟨t j, hS j⟩ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩) hadj
            · intro u hu
              rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩
              exact hS i
          · rfl,
        fun t σ => by
          change (if h : ∀ i, (t ∘ σ) i ∈ S then g.1 (fun i => ⟨(t ∘ σ) i, h i⟩) else 0) =
            (Equiv.Perm.sign σ : ℝ) * (if h : ∀ i, t i ∈ S then g.1 (fun i => ⟨t i, h i⟩) else 0)
          by_cases hS : ∀ i, t i ∈ S
          · have hSσ : ∀ i, (t ∘ σ) i ∈ S := fun i => hS (σ i)
            split_ifs
            exact alt_perm g (fun i => ⟨t i, hS i⟩) σ
          · have hSσ : ¬ ∀ i, (t ∘ σ) i ∈ S := by
              intro h; apply hS; intro i; simpa using h (σ.symm i)
            split_ifs
            ring⟩⟩
    have hto_bd : ∀ m (f : Alt K₁ (m + 1)),
        boundary K₂ m (toSub (m + 1) f) = toSub m (boundary K₁ m f) := by
      intro m f
      ext t
      simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, rawWeightedAdjoint,
        toSub, one_mul]
      have hzero : ∀ v : V, v ∉ S → f.1 (Fin.cons v (fun i => (t i).1)) = 0 := by
        intro v hv
        apply alt_support f
        intro ⟨_, hsub⟩
        exact hv (hsub (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩))
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => hzero v hv)]
      rw [← Finset.sum_attach S]
      refine Finset.sum_bij (fun x _ => ⟨x.1, x.2⟩) (fun _ _ => Finset.mem_attach _ _)
        (fun a _ b _ h => by cases a; cases b; simpa using h)
        (fun x _ => ⟨⟨x.1, x.2⟩, Finset.mem_univ _, rfl⟩) ?_
      intro x _
      exact congrArg f.1 (funext (fun i => Fin.cases rfl (fun _ => rfl) i))
    have hof_bd : ∀ m (g : Alt K₂ (m + 1)),
        boundary K₁ m (ofSub (m + 1) g) = ofSub m (boundary K₂ m g) := by
      intro m g
      ext t
      simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, rawWeightedAdjoint,
        ofSub, one_mul]
      split_ifs with hS
      · have hstep : ∀ v : V,
            (if h : ∀ i : Fin (m + 1), Fin.cons (α := fun _ => V) v t i ∈ S then
              g.1 (fun i => ⟨Fin.cons (α := fun _ => V) v t i, h i⟩) else 0) =
            (if hv : v ∈ S then g.1 (Fin.cons ⟨v, hv⟩ (fun i => ⟨t i, hS i⟩)) else 0) := by
          intro v
          by_cases hv : v ∈ S
          · have hall : ∀ i : Fin (m + 1), Fin.cons (α := fun _ => V) v t i ∈ S := fun i =>
              Fin.cases hv (fun j => hS j) i
            split_ifs
            exact congrArg g.1 (funext (fun i => Fin.cases rfl (fun _ => rfl) i))
          · have hnall : ¬ ∀ i : Fin (m + 1), Fin.cons (α := fun _ => V) v t i ∈ S := fun h => hv (h 0)
            split_ifs
            rfl
        simp_rw [hstep]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv => by simp only [hv, ↓reduceDIte])]
        rw [← Finset.sum_attach S]
        refine Finset.sum_bij (fun (x : { v : V // v ∈ S }) _ => (⟨x.1, x.2⟩ : { v : V // v ∈ { v : V | v ∈ S } }))
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => by cases a; cases b; simpa using h)
          (fun x _ => ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩) ?_
        intro x _
        simp only [x.2, ↓reduceDIte]
      · refine Finset.sum_eq_zero (fun v _ => ?_)
        have hnall : ¬ ∀ i : Fin (m + 1), Fin.cons (α := fun _ => V) v t i ∈ S := by
          intro h; apply hS; intro j; exact h j.succ
        split_ifs
        rfl
    have hof_to : ∀ m (f : Alt K₁ m), ofSub m (toSub m f) = f := by
      intro m f
      ext t
      simp only [ofSub, toSub]
      split_ifs with hS
      · rfl
      · symm
        apply alt_support f
        intro ⟨_, hsub⟩
        apply hS
        intro i
        exact hsub (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    have hto_of : ∀ m (g : Alt K₂ m), toSub m (ofSub m g) = g := by
      intro m g
      ext t
      have hS : ∀ i, (t i).1 ∈ S := fun i => (t i).2
      simp [toSub, ofSub, hS]
    constructor
    · rintro ⟨z, hcyc, hnb⟩
      refine ⟨toSub k z, ?_, ?_⟩
      · cases k with
        | zero => trivial
        | succ m =>
          change boundary K₂ m (toSub (m + 1) z) = 0
          rw [hto_bd, hcyc]; ext t; rfl
      · rintro ⟨b, hb⟩
        apply hnb
        refine ⟨ofSub (k + 1) b, ?_⟩
        rw [hof_bd, hb, hof_to]
    · rintro ⟨z, hcyc, hnb⟩
      refine ⟨ofSub k z, ?_, ?_⟩
      · cases k with
        | zero => trivial
        | succ m =>
          change boundary K₁ m (ofSub (m + 1) z) = 0
          rw [hof_bd, hcyc]; ext t
          change (if h : ∀ i, t i ∈ S then (0 : Alt K₂ m).1 (fun i => ⟨t i, h i⟩) else 0) = 0
          split_ifs <;> rfl
      · rintro ⟨b, hb⟩
        apply hnb
        refine ⟨toSub (k + 1) b, ?_⟩
        rw [hto_bd, hb, hto_of]
  unfold graphEta complexEta
  congr 1
  ext n
  exact exists_congr (fun k => and_congr_right (fun _ => hhom k))

end HomologyAndEta

section Lemma21Transversal

variable {V P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]

/-- Pushforward chain map `π : Alt K(G) k →ₗ[ℝ] Alt Δ(P) k` along class labels `cls : V → P`. -/
def pushforward (G : SimpleGraph V) (cls : V → P) (k : ℕ) :
    Alt (indepComplex G) k →ₗ[ℝ] Alt (fullSimplex P) k where
  toFun c :=
    ⟨fun q => ∑ t : Fin k → V, if cls ∘ t = q then c.1 t else 0,
     ⟨fun _ h => (h trivial).elim,
      fun q σ => by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun t _ => t ∘ σ.symm) (fun _ _ => Finset.mem_univ _)
          (fun t1 _ t2 _ h => by
            ext i
            have := congrFun h (σ i)
            simpa using this)
          (fun t _ => ⟨t ∘ σ, Finset.mem_univ _, by ext i; simp⟩) ?_
        intro t _
        have heq : (cls ∘ t = q ∘ σ) ↔ (cls ∘ (t ∘ σ.symm) = q) := by
          constructor
          · intro h; ext i; have := congrFun h (σ.symm i); simpa using this
          · intro h; ext i; have := congrFun h (σ i); simpa using this
        by_cases h : cls ∘ t = q ∘ σ
        · have h' := heq.mp h
          simp only [h, h', ↓reduceIte]
          have hcomp : t = (t ∘ σ.symm) ∘ σ := by ext i; simp
          conv_lhs => rw [hcomp]
          exact alt_perm c (t ∘ σ.symm) σ
        · have h' : ¬ (cls ∘ (t ∘ σ.symm) = q) := fun hc => h (heq.mpr hc)
          simp [h, h']⟩⟩
  map_add' c1 c2 := by
    ext q
    simp only [Submodule.coe_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun t _ => by split_ifs <;> ring)
  map_smul' r c := by
    ext q
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => by split_ifs <;> ring)

/-- `π` is a chain map: `∂ (π c) = π (∂ c)`. -/
lemma boundary_pushforward (G : SimpleGraph V) (cls : V → P) (k : ℕ)
    (c : Alt (indepComplex G) (k + 1)) :
    boundary (fullSimplex P) k (pushforward G cls (k + 1) c) =
      pushforward G cls k (boundary (indepComplex G) k c) := by
  ext q
  simp only [boundary, weightedAdjoint, pushforward, LinearMap.coe_mk, AddHom.coe_mk,
    rawWeightedAdjoint, one_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ t : Fin (k + 1) → V,
      (∑ p : P, if cls ∘ t = Fin.cons p q then c.1 t else 0) =
      (if cls ∘ (t ∘ Fin.succ) = q then c.1 t else 0) := by
    intro t
    have hiff : ∀ p : P, (cls ∘ t = Fin.cons p q) ↔ (p = cls (t 0) ∧ cls ∘ (t ∘ Fin.succ) = q) := by
      intro p
      constructor
      · intro h
        refine ⟨(congrFun h 0).symm, ?_⟩
        ext i; exact congrFun h i.succ
      · rintro ⟨rfl, htail⟩
        ext i
        refine Fin.cases rfl (fun j => congrFun htail j) i
    by_cases htail : cls ∘ (t ∘ Fin.succ) = q
    · simp only [htail, ↓reduceIte]
      have hrew : ∀ p : P, (if cls ∘ t = Fin.cons p q then c.1 t else 0) =
          (if p = cls (t 0) then c.1 t else 0) := fun p => by simp [hiff, htail]
      simp_rw [hrew]
      rw [Finset.sum_ite_eq' Finset.univ (cls (t 0))]
      simp
    · simp only [htail, ↓reduceIte]
      refine Finset.sum_eq_zero (fun p _ => ?_)
      have hne : cls ∘ t ≠ Fin.cons p q := fun h => htail ((hiff p).mp h).2
      simp [hne]
  simp_rw [hinner]
  let e : V × (Fin k → V) ≃ (Fin (k + 1) → V) := finInsertEquiv (0 : Fin (k + 1))
  rw [← Fintype.sum_equiv e
    (fun p => if cls ∘ (e p ∘ Fin.succ) = q then c.1 (e p) else 0)
    (fun t => if cls ∘ (t ∘ Fin.succ) = q then c.1 t else 0)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  have hcomp : ∀ v : V, e (v, s) = Fin.cons v s := fun v => Fin.insertNth_zero (α := fun _ => V) v s
  have hsucc : ∀ v : V, (e (v, s) ∘ Fin.succ) = s := fun v => by
    rw [hcomp v]; ext i; simp
  simp_rw [hsucc, hcomp]
  split_ifs
  · rfl
  · simp

/-- Canonical oriented fundamental chain `[Q] ∈ Alt Δ(P) m` (equal to `0` if `Q.card ≠ m`). -/
def faceChain [LinearOrder P] (m : ℕ) (Q : Finset P) : Alt (fullSimplex P) m :=
  if hQ : Q.card = m then
    let emb : Fin m → P := fun i => (Q.orderEmbOfFin hQ) i
    ⟨fun q => if h : ∃ σ : Equiv.Perm (Fin m), q = emb ∘ σ then
        (Equiv.Perm.sign h.choose : ℝ) else 0,
     ⟨fun _ h => (h trivial).elim,
      fun q τ => by
        by_cases h : ∃ σ : Equiv.Perm (Fin m), q = emb ∘ σ
        · have hτ : ∃ σ : Equiv.Perm (Fin m), q ∘ τ = emb ∘ σ := by
            rcases h with ⟨σ, rfl⟩
            exact ⟨σ * τ, rfl⟩
          simp only [h, hτ, ↓reduceDIte]
          have huniq : hτ.choose = h.choose * τ := by
            have h1 : emb ∘ hτ.choose = emb ∘ (h.choose * τ) :=
              hτ.choose_spec.symm.trans (congrArg (· ∘ τ) h.choose_spec)
            exact Equiv.ext (fun i => (Q.orderEmbOfFin hQ).injective (congrFun h1 i))
          rw [huniq, Equiv.Perm.sign_mul]
          push_cast
          ring
        · have hτ : ¬ ∃ σ : Equiv.Perm (Fin m), q ∘ τ = emb ∘ σ := by
            rintro ⟨σ, hσ⟩
            apply h
            refine ⟨σ * τ.symm, ?_⟩
            ext i
            have := congrFun hσ (τ.symm i)
            simpa using this
          simp only [h, hτ, ↓reduceDIte, mul_zero]⟩⟩
  else 0

omit [Fintype P] in
lemma faceChain_apply_emb [LinearOrder P] {m : ℕ} {Q : Finset P} (hQ : Q.card = m) :
    (faceChain m Q).1 (fun i => Q.orderEmbOfFin hQ i) = 1 := by
  simp only [faceChain, hQ, ↓reduceDIte]
  have h : ∃ σ : Equiv.Perm (Fin m), (fun i => Q.orderEmbOfFin hQ i) =
      (fun i => Q.orderEmbOfFin hQ i) ∘ σ := ⟨1, rfl⟩
  simp only [h, ↓reduceDIte]
  have h1 : h.choose = 1 :=
    Equiv.ext (fun i => (Q.orderEmbOfFin hQ).injective (congrFun h.choose_spec i).symm)
  rw [h1]; simp

omit [Fintype P] in
lemma faceChain_support [LinearOrder P] {m : ℕ} {Q : Finset P} {q : Fin m → P}
    (hq : (faceChain m Q).1 q ≠ 0) : Q.card = m ∧ Finset.univ.image q = Q := by
  by_cases hQ : Q.card = m
  · refine ⟨hQ, ?_⟩
    simp only [faceChain, hQ, ↓reduceDIte] at hq
    split_ifs at hq with h
    · rcases h with ⟨σ, rfl⟩
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.orderEmbOfFin_mem Q hQ (σ i)
      · intro hp
        have hrange : Set.range (Q.orderEmbOfFin hQ) = (Q : Set P) :=
          Finset.range_orderEmbOfFin Q hQ
        have : p ∈ Set.range (Q.orderEmbOfFin hQ) := hrange.symm ▸ hp
        rcases this with ⟨j, rfl⟩
        exact ⟨σ.symm j, by simp⟩
    · exact (hq rfl).elim
  · exfalso
    simp [faceChain, hQ] at hq

omit [Fintype P] in
lemma eq_smul_faceChain_of_support [LinearOrder P] {m : ℕ} {Q : Finset P} (hQ : Q.card = m)
    (c : Alt (fullSimplex P) m)
    (hsupp : ∀ q, c.1 q ≠ 0 → Finset.univ.image q ⊆ Q) :
    c = (c.1 (fun i => Q.orderEmbOfFin hQ i)) • faceChain m Q := by
  ext q
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
  let emb : Fin m → P := fun i => Q.orderEmbOfFin hQ i
  by_cases h : ∃ σ : Equiv.Perm (Fin m), q = emb ∘ σ
  · rcases h with ⟨σ, rfl⟩
    rw [alt_perm c emb σ, alt_perm (faceChain m Q) emb σ, faceChain_apply_emb hQ]
    ring
  · have hfc0 : (faceChain m Q).1 q = 0 := by
      simp only [faceChain, hQ, ↓reduceDIte]
      exact dite_eq_right_iff.mpr (fun hc => (h hc).elim)
    rw [hfc0, mul_zero]
    by_contra hne
    apply h
    have hinj : Function.Injective q := fun i j hij => by
      by_contra hneq
      exact hne (alt_eq_zero_of_eq c hneq hij)
    have hsub : Finset.univ.image q ⊆ Q := hsupp q hne
    have hcard : (Finset.univ.image q).card = Q.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hQ]
    have himg : Finset.univ.image q = Q := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    have hmem : ∀ i, q i ∈ Set.range emb := by
      intro i
      have : q i ∈ Q := himg ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hrange : Set.range (Q.orderEmbOfFin hQ) = (Q : Set P) :=
        Finset.range_orderEmbOfFin Q hQ
      exact hrange.symm ▸ this
    let f : Fin m → Fin m := fun i => (hmem i).choose
    have hf_spec : ∀ i, emb (f i) = q i := fun i => (hmem i).choose_spec
    have hfinj : Function.Injective f := fun i j hij => hinj (by rw [← hf_spec i, ← hf_spec j, hij])
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), by ext i; exact (hf_spec i).symm⟩

omit [Fintype P] in
/-- Strictly monotone order-embedding identity for erasing the `i`-th element of `Q`. -/
lemma orderEmbOfFin_erase [LinearOrder P] {Q : Finset P} {m : ℕ} (hm : Q.card = m + 1)
    (i : Fin (m + 1)) (her : (Q.erase (Q.orderEmbOfFin hm i)).card = m) (j : Fin m) :
    (Q.erase (Q.orderEmbOfFin hm i)).orderEmbOfFin her j = Q.orderEmbOfFin hm (Fin.succAbove i j) := by
  let p0 := Q.orderEmbOfFin hm i
  let f1 : Fin m → P := fun r => (Q.erase p0).orderEmbOfFin her r
  let f2 : Fin m → P := fun r => Q.orderEmbOfFin hm (Fin.succAbove i r)
  have hf1 : StrictMono f1 := (Q.erase p0).orderEmbOfFin her |>.strictMono
  have hf2 : StrictMono f2 := (Q.orderEmbOfFin hm).strictMono.comp (Fin.succAboveOrderEmb i).strictMono
  have hr1 : Set.range f1 = ((Q.erase p0 : Finset P) : Set P) :=
    Finset.range_orderEmbOfFin (Q.erase p0) her
  have hr2 : Set.range f2 = ((Q.erase p0 : Finset P) : Set P) := by
    ext x
    simp only [Set.mem_range, f2, Finset.mem_coe, Finset.mem_erase]
    constructor
    · rintro ⟨r, rfl⟩
      refine ⟨?_, Finset.orderEmbOfFin_mem Q hm _⟩
      intro hEq
      exact Fin.succAbove_ne i r ((Q.orderEmbOfFin hm).injective hEq)
    · rintro ⟨hne, hxQ⟩
      have hrg : Set.range (Q.orderEmbOfFin hm) = (Q : Set P) := Finset.range_orderEmbOfFin Q hm
      rcases (Set.ext_iff.mp hrg x).mpr hxQ with ⟨a, rfl⟩
      have hai : a ≠ i := fun h => hne (by rw [h])
      rcases Fin.exists_succAbove_eq hai with ⟨r, rfl⟩
      exact ⟨r, rfl⟩
  have hEq : f1 = f2 := (StrictMono.range_inj_of_wellFoundedLT hf1 hf2).mp (hr1.trans hr2.symm)
  exact congrFun hEq j

lemma boundary_faceChain_ne_zero [LinearOrder P] {Q : Finset P} {m : ℕ} (hm : Q.card = m + 1) :
    boundary (fullSimplex P) m (faceChain (m + 1) Q) ≠ 0 := by
  intro h0
  let emb : Fin (m + 1) → P := fun i => Q.orderEmbOfFin hm i
  let tail : Fin m → P := fun i => emb i.succ
  have heval := congrArg (fun c : Alt (fullSimplex P) m => c.1 tail) h0
  have hval1 : (boundary (fullSimplex P) m (faceChain (m + 1) Q)).1 tail = 1 := by
    simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, rawWeightedAdjoint, one_mul]
    have hterm : ∀ p : P, (faceChain (m + 1) Q).1 (Fin.cons p tail) =
        if p = emb 0 then 1 else 0 := by
      intro p
      by_cases hp : p = emb 0
      · rw [hp]
        have hcons : Fin.cons (emb 0) tail = emb := by
          ext i; refine Fin.cases rfl (fun _ => rfl) i
        simp only [↓reduceIte, hcons]
        exact faceChain_apply_emb hm
      · simp only [hp, ↓reduceIte]
        by_contra hne
        have himg := (faceChain_support hne).2
        have hpQ : p ∈ Q := himg ▸ Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
        have hrange : Set.range (Q.orderEmbOfFin hm) = (Q : Set P) := Finset.range_orderEmbOfFin Q hm
        rcases (Set.ext_iff.mp hrange p).mpr hpQ with ⟨i, hi⟩
        cases i using Fin.cases with
        | zero => exact hp hi.symm
        | succ j =>
          have hdup : Fin.cons (α := fun _ => P) p tail 0 = Fin.cons (α := fun _ => P) p tail j.succ := by
            simp [tail, emb, hi]
          exact hne (alt_eq_zero_of_eq (faceChain (m + 1) Q) (Fin.succ_ne_zero j).symm hdup)
    simp_rw [hterm]
    rw [Finset.sum_ite_eq' Finset.univ (emb 0)]
    simp
  rw [hval1] at heval
  norm_num at heval

lemma boundary_faceChain_eq [LinearOrder P] {Q : Finset P} {m : ℕ} (hm : Q.card = m + 1) :
    boundary (fullSimplex P) m (faceChain (m + 1) Q) =
      ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) • faceChain m (Q.erase (Q.orderEmbOfFin hm i)) := by
  ext q
  simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, rawWeightedAdjoint, one_mul,
    Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let emb : Fin (m + 1) → P := fun i => Q.orderEmbOfFin hm i
  by_cases hinj : Function.Injective q
  · by_cases hsub : Finset.univ.image q ⊆ Q
    · have hcard_sdiff : (Q \ Finset.univ.image q).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ hinj, Finset.card_fin, hm]
        omega
      rcases Finset.card_eq_one.mp hcard_sdiff with ⟨p₀, hp₀⟩
      have hp₀_mem : p₀ ∈ Q \ Finset.univ.image q := hp₀ ▸ Finset.mem_singleton_self p₀
      have hp₀Q : p₀ ∈ Q := (Finset.mem_sdiff.mp hp₀_mem).1
      have hp₀q : p₀ ∉ Finset.univ.image q := (Finset.mem_sdiff.mp hp₀_mem).2
      have himg_eq : Finset.univ.image q = Q.erase p₀ := by
        ext x
        constructor
        · intro hx
          exact Finset.mem_erase.mpr ⟨fun hEq => hp₀q (hEq ▸ hx), hsub hx⟩
        · intro hx
          rcases Finset.mem_erase.mp hx with ⟨hne, hxQ⟩
          by_contra hxq
          have : x ∈ Q \ Finset.univ.image q := Finset.mem_sdiff.mpr ⟨hxQ, hxq⟩
          rw [hp₀, Finset.mem_singleton] at this
          exact hne this
      have hrange : Set.range (Q.orderEmbOfFin hm) = (Q : Set P) := Finset.range_orderEmbOfFin Q hm
      rcases (Set.ext_iff.mp hrange p₀).mpr hp₀Q with ⟨i₀, hi₀⟩
      have hlhs : (∑ p : P, (faceChain (m + 1) Q).1 (Fin.cons p q)) =
          (faceChain (m + 1) Q).1 (Fin.cons p₀ q) := by
        rw [Finset.sum_eq_single p₀]
        · intro p _ hpne
          by_contra hne
          have hsupp := (faceChain_support hne).2
          have hp₀_in : p₀ ∈ Finset.univ.image (Fin.cons p q) := hsupp.symm ▸ hp₀Q
          rcases Finset.mem_image.mp hp₀_in with ⟨j, _, hj⟩
          cases j using Fin.cases with
          | zero => exact hpne hj
          | succ r => exact hp₀q (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hj⟩)
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hrhs :
          (∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * (faceChain m (Q.erase (emb i))).1 q) =
          (-1 : ℝ) ^ (i₀ : ℕ) * (faceChain m (Q.erase (emb i₀))).1 q := by
        rw [Finset.sum_eq_single i₀]
        · intro i _ hine
          have hzero : (faceChain m (Q.erase (emb i))).1 q = 0 := by
            by_contra hne
            have himg2 := (faceChain_support hne).2
            have : p₀ ∈ Q.erase (emb i) := Finset.mem_erase.mpr
              ⟨fun hEq => hine ((Q.orderEmbOfFin hm).injective (hEq.symm.trans hi₀.symm)), hp₀Q⟩
            exact hp₀q (himg2 ▸ this)
          rw [hzero, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hlhs, hrhs]
      have her : (Q.erase (emb i₀)).card = m := by
        rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q hm i₀), hm]; omega
      have hq_perm : ∃ σ : Equiv.Perm (Fin m), q = (emb ∘ Fin.succAbove i₀) ∘ σ := by
        have hmem : ∀ j, q j ∈ Set.range (emb ∘ Fin.succAbove i₀) := by
          intro j
          have hqj : q j ∈ Q.erase (emb i₀) := by
            change q j ∈ Q.erase (Q.orderEmbOfFin hm i₀)
            rw [hi₀, ← himg_eq]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          have hrg := Finset.range_orderEmbOfFin (Q.erase (emb i₀)) her
          have hqj_set : q j ∈ ((Q.erase (emb i₀) : Finset P) : Set P) := hqj
          rw [← hrg] at hqj_set
          rcases hqj_set with ⟨r, hr⟩
          exact ⟨r, by change (Q.orderEmbOfFin hm) (i₀.succAbove r) = q j; rw [← orderEmbOfFin_erase hm i₀ her r]; exact hr⟩
        let f : Fin m → Fin m := fun j => (hmem j).choose
        have hf_spec : ∀ j, emb (Fin.succAbove i₀ (f j)) = q j := fun j => (hmem j).choose_spec
        have hfinj : Function.Injective f := fun j1 j2 h => hinj (by rw [← hf_spec j1, ← hf_spec j2, h])
        exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), by ext j; exact (hf_spec j).symm⟩
      rcases hq_perm with ⟨σ, rfl⟩
      have hcons_eq : Fin.cons p₀ ((emb ∘ Fin.succAbove i₀) ∘ σ) =
          (Fin.cons (emb i₀) (emb ∘ Fin.succAbove i₀)) ∘ liftPermSucc σ := by
        rw [← hi₀, cons_comp_liftPermSucc]
      rw [hcons_eq, alt_perm (faceChain (m + 1) Q), sign_liftPermSucc]
      have hins : Fin.insertNth (α := fun _ => P) i₀ (emb i₀) (emb ∘ Fin.succAbove i₀) = emb := by
        ext j
        by_cases hj : j = i₀
        · rw [hj, Fin.insertNth_apply_same (α := fun _ => P)]
        · rcases Fin.exists_succAbove_eq hj with ⟨r, rfl⟩
          exact Fin.insertNth_apply_succAbove (α := fun _ => P) _ _ _ _
      have hface_cons :
          (faceChain (m + 1) Q).1 (Fin.cons (emb i₀) (emb ∘ Fin.succAbove i₀)) = (-1 : ℝ) ^ (i₀ : ℕ) := by
        have h := alt_insertNth (faceChain (m + 1) Q) i₀ (emb i₀) (emb ∘ Fin.succAbove i₀)
        rw [hins, faceChain_apply_emb hm] at h
        have hsq : (-1 : ℝ) ^ (i₀ : ℕ) * (-1 : ℝ) ^ (i₀ : ℕ) = 1 := by rw [← mul_pow]; norm_num
        calc
          (faceChain (m + 1) Q).1 (Fin.cons (emb i₀) (emb ∘ Fin.succAbove i₀))
              = ((-1 : ℝ) ^ (i₀ : ℕ) * (-1 : ℝ) ^ (i₀ : ℕ)) *
                  (faceChain (m + 1) Q).1 (Fin.cons (emb i₀) (emb ∘ Fin.succAbove i₀)) := by
                rw [hsq, one_mul]
          _ = (-1 : ℝ) ^ (i₀ : ℕ) *
                ((-1 : ℝ) ^ (i₀ : ℕ) * (faceChain (m + 1) Q).1 (Fin.cons (emb i₀) (emb ∘ Fin.succAbove i₀))) := by
                ring
          _ = (-1 : ℝ) ^ (i₀ : ℕ) := by rw [← h, mul_one]
      have hemb_eq : emb ∘ Fin.succAbove i₀ = fun j => (Q.erase (emb i₀)).orderEmbOfFin her j := by
        ext j; exact (orderEmbOfFin_erase hm i₀ her j).symm
      rw [hface_cons, hemb_eq, alt_perm (faceChain m (Q.erase (emb i₀))), faceChain_apply_emb her]
      ring
    · have hlhs0 : ∑ p : P, (faceChain (m + 1) Q).1 (Fin.cons p q) = 0 := by
        refine Finset.sum_eq_zero (fun p _ => ?_)
        by_contra hne
        have hsupp := (faceChain_support hne).2
        apply hsub
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact hsupp ▸ Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, rfl⟩
      have hrhs0 : ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * (faceChain m (Q.erase (emb i))).1 q = 0 := by
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have h0 : (faceChain m (Q.erase (emb i))).1 q = 0 := by
          by_contra hne
          apply hsub
          rw [(faceChain_support hne).2]
          exact Finset.erase_subset _ _
        rw [h0, mul_zero]
      rw [hlhs0, hrhs0]
  · have hlhs0 : ∑ p : P, (faceChain (m + 1) Q).1 (Fin.cons p q) = 0 := by
      refine Finset.sum_eq_zero (fun p _ => ?_)
      apply alt_eq_zero_of_not_inj (faceChain (m + 1) Q)
      intro hci
      apply hinj
      intro j1 j2 hEq
      exact Fin.succ_injective _ (hci (by simpa using hEq))
    have hrhs0 : ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * (faceChain m (Q.erase (emb i))).1 q = 0 := by
      refine Finset.sum_eq_zero (fun i _ => ?_)
      rw [alt_eq_zero_of_not_inj _ hinj, mul_zero]
    rw [hlhs0, hrhs0]

/-- Lemma 2.1 (Topological transversal criterion): if `η(G[Q]) ≥ |Q|` for every `Q ⊆ P`,
then `G` contains an independent set meeting every class in `P`. -/
theorem topological_transversal (G : SimpleGraph V) (cls : V → P)
    (hη : ∀ Q : Finset P, (Q.card : ℕ∞) ≤ graphEta (G.induce { v : V | cls v ∈ Q })) :
    ∃ I : Finset V, (∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w) ∧ ∀ p : P, ∃ v ∈ I, cls v = p := by
  let _ : LinearOrder P := LinearOrder.lift' (Fintype.equivFin P) (Fintype.equivFin P).injective
  -- Construct `φ : ∀ m, Finset P → Alt K(G) m` for `m ≤ n` by induction on `n`.
  have hbuild : ∀ (n : ℕ), ∃ φ : ∀ m : ℕ, Finset P → Alt (indepComplex G) m,
      (∀ m ≤ n, ∀ Q : Finset P, Q.card = m → ∀ t, (φ m Q).1 t ≠ 0 → ∀ i, cls (t i) ∈ Q) ∧
      (∀ m ≤ n, ∀ Q : Finset P, Q.card = m → pushforward G cls m (φ m Q) = faceChain m Q) ∧
      (∀ m : ℕ, m + 1 ≤ n → ∀ (Q : Finset P) (hm : Q.card = m + 1),
        boundary (indepComplex G) m (φ (m + 1) Q) =
          ∑ i : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) • φ m (Q.erase (Q.orderEmbOfFin hm i))) := by
    intro n
    induction n with
    | zero =>
      let φ0 : ∀ m : ℕ, Finset P → Alt (indepComplex G) m := fun m _ =>
        match m with
        | 0 => ⟨fun _ => 1,
            ⟨fun t ht => by
                exfalso; apply ht
                have : Finset.univ.image t = ∅ := by ext x; simp
                rw [this]; exact (indepComplex G).empty_mem,
             fun t σ => by have h1 : σ = 1 := Subsingleton.elim σ 1; simp [h1]⟩⟩
        | _ + 1 => 0
      refine ⟨φ0, ?_, ?_, ?_⟩
      · intro m hm Q _ t _ i
        have h0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst h0; exact i.elim0
      · intro m hm Q hQ
        have h0 : m = 0 := Nat.eq_zero_of_le_zero hm
        subst h0
        ext q
        simp only [pushforward, LinearMap.coe_mk, AddHom.coe_mk, φ0]
        have hq : q = fun i => Q.orderEmbOfFin hQ i := Subsingleton.elim _ _
        rw [hq, faceChain_apply_emb hQ]
        have huniq : ∀ t : Fin 0 → V, cls ∘ t = (fun i => Q.orderEmbOfFin hQ i) :=
          fun _ => Subsingleton.elim _ _
        simp [huniq]
      · intro m hm; omega
    | succ n ih =>
      rcases ih with ⟨φ_prev, hsupp_prev, hpi_prev, hbd_prev⟩
      have hstep : ∀ (Q : Finset P) (hQ : Q.card = n + 1),
          ∃ c : Alt (indepComplex G) (n + 1),
            (∀ t, c.1 t ≠ 0 → ∀ i, cls (t i) ∈ Q) ∧
            boundary (indepComplex G) n c =
              ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) • φ_prev n (Q.erase (Q.orderEmbOfFin hQ i)) := by
        intro Q hQ
        let S : Finset V := Finset.univ.filter (fun v => cls v ∈ Q)
        let KS := (indepComplex G).restrict S
        let face_i : Fin (n + 1) → Alt (indepComplex G) n :=
          fun i => φ_prev n (Q.erase (Q.orderEmbOfFin hQ i))
        have hcard_er : ∀ i : Fin (n + 1), (Q.erase (Q.orderEmbOfFin hQ i)).card = n := fun i => by
          rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q hQ i), hQ]; omega
        let z : Alt KS n :=
          ⟨fun t => ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * (face_i i).1 t,
           ⟨fun t ht => by
              refine Finset.sum_eq_zero (fun i _ => ?_)
              by_cases hind : (indepComplex G).mem (Finset.univ.image t)
              · have hnsub : ¬ (Finset.univ.image t ⊆ S) := fun hs => ht ⟨hind, hs⟩
                have hzero : (face_i i).1 t = 0 := by
                  by_contra hne
                  apply hnsub
                  intro v hv
                  rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    Finset.mem_of_mem_erase (hsupp_prev n le_rfl _ (hcard_er i) t hne j)⟩
                rw [hzero, mul_zero]
              · rw [alt_support (face_i i) hind, mul_zero],
            fun t σ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [alt_perm (face_i i) t σ]
              ring⟩⟩
        have hz_cyc : IsCycle KS n z := by
          cases n with
          | zero => trivial
          | succ m =>
            ext t
            simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk,
              rawWeightedAdjoint, one_mul, Submodule.coe_zero, Pi.zero_apply, z]
            rw [Finset.sum_comm]
            have hinner : ∀ i : Fin (m + 2),
                (∑ v : V, (-1 : ℝ) ^ (i : ℕ) * (face_i i).1 (Fin.cons v t)) =
                (-1 : ℝ) ^ (i : ℕ) * (boundary (indepComplex G) m (face_i i)).1 t := by
              intro i
              rw [← Finset.mul_sum]
              simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk,
                rawWeightedAdjoint, one_mul]
            simp_rw [hinner]
            have hexp : ∀ i : Fin (m + 2),
                (boundary (indepComplex G) m (face_i i)).1 t =
                ∑ j : Fin (m + 1), (-1 : ℝ) ^ (j : ℕ) *
                  (φ_prev m ((Q.erase (Q.orderEmbOfFin hQ i)).erase
                    (Q.orderEmbOfFin hQ (Fin.succAbove i j)))).1 t := by
              intro i
              rw [hbd_prev m le_rfl (Q.erase (Q.orderEmbOfFin hQ i)) (hcard_er i)]
              simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [orderEmbOfFin_erase hQ i (hcard_er i) j]
            simp_rw [hexp, Finset.mul_sum]
            let val2 : Fin (m + 2) → Fin (m + 1) → ℝ := fun i j =>
              (φ_prev m ((Q.erase (Q.orderEmbOfFin hQ i)).erase
                (Q.orderEmbOfFin hQ (Fin.succAbove i j)))).1 t
            have hprod :
                ∑ i : Fin (m + 2), ∑ j : Fin (m + 1), (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (j : ℕ) * val2 i j) =
                ∑ p : Fin (m + 2) × Fin (m + 1), (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * val2 p.1 p.2) :=
              (Fintype.sum_prod_type (fun p : Fin (m + 2) × Fin (m + 1) =>
                (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * val2 p.1 p.2))).symm
            change ∑ i : Fin (m + 2), ∑ j : Fin (m + 1),
              (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (j : ℕ) * val2 i j) = 0
            rw [hprod]
            let S1 : Finset (Fin (m + 2) × Fin (m + 1)) :=
              Finset.univ.filter (fun p => p.1 ≤ p.2.castSucc)
            let S2 : Finset (Fin (m + 2) × Fin (m + 1)) :=
              Finset.univ.filter (fun p => ¬ (p.1 ≤ p.2.castSucc))
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun p : Fin (m + 2) × Fin (m + 1) => p.1 ≤ p.2.castSucc)]
            have hneg :
                ∑ p ∈ S1, (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * val2 p.1 p.2) =
                - ∑ p ∈ S2, (-1 : ℝ) ^ (p.1 : ℕ) * ((-1 : ℝ) ^ (p.2 : ℕ) * val2 p.1 p.2) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_bij (fun p _ => (p.2.succ, ⟨p.1.1, by
                  have hp := (Finset.mem_filter.mp ‹_›).2
                  have h1 : p.1.1 ≤ p.2.1 := hp
                  have h2 : p.2.1 < m + 1 := p.2.2
                  omega⟩)) ?_ ?_ ?_ ?_
              · intro p hp
                simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢
                have hp' : p.1.1 ≤ p.2.1 := hp
                change p.1.1 < p.2.1 + 1; omega
              · intro p1 _ p2 _ hEq
                simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at hEq
                ext <;> omega
              · intro q hq
                simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
                have hqgt : q.2.1 < q.1.1 := hq
                refine ⟨(q.2.castSucc, ⟨q.1.1 - 1, by omega⟩), ?_, ?_⟩
                · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
                  change q.2.1 ≤ q.1.1 - 1; omega
                · ext
                  · change q.1.1 - 1 + 1 = q.1.1; omega
                  · rfl
              · intro p hp
                simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
                let i' : Fin (m + 1) := ⟨p.1.1, by have : p.1.1 ≤ p.2.1 := hp; omega⟩
                have hval_eq : val2 p.1 p.2 = val2 p.2.succ i' := by
                  dsimp only [val2]
                  have h1 : Fin.succAbove p.1 p.2 = p.2.succ := by
                    ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
                    have hnl : ¬ p.2.1 < p.1.1 := by have : p.1.1 ≤ p.2.1 := hp; omega
                    simp [hnl]
                  have h2 : Fin.succAbove p.2.succ i' = p.1 := by
                    ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, i']
                    have hlt : p.1.1 < p.2.1 + 1 := by have : p.1.1 ≤ p.2.1 := hp; omega
                    simp [hlt]
                  rw [h1, h2, Finset.erase_right_comm]
                rw [hval_eq]
                change (-1 : ℝ) ^ p.1.1 * ((-1 : ℝ) ^ p.2.1 * val2 p.2.succ i') =
                  -((-1 : ℝ) ^ (p.2.1 + 1) * ((-1 : ℝ) ^ p.1.1 * val2 p.2.succ i'))
                rw [pow_succ]; ring
            linarith
        have hlt : (n : ℕ∞) < complexEta KS := by
          have hEq : complexEta KS = graphEta (G.induce { v : V | cls v ∈ Q }) := by
            rw [complexEta_restrict_eq_induce G S]
            have hiso : G.induce { v : V | v ∈ S } ≃g G.induce { v : V | cls v ∈ Q } :=
              { toEquiv :=
                { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
                  invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
                map_rel_iff' := Iff.rfl }
            exact graphEta_congr hiso
          rw [hEq]
          have hge := hη Q
          rw [hQ] at hge
          exact lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hge
        rcases isBoundary_of_lt_complexEta hlt hz_cyc with ⟨b, hb⟩
        let c : Alt (indepComplex G) (n + 1) :=
          ⟨b.1, ⟨fun t ht => alt_support b (fun ⟨hind, _⟩ => ht hind), b.2.2⟩⟩
        refine ⟨c, ?_, ?_⟩
        · intro t ht i
          have hmem : KS.mem (Finset.univ.image t) := by
            by_contra hnot; exact ht (alt_support b hnot)
          have hv : t i ∈ S := hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          exact (Finset.mem_filter.mp hv).2
        · ext t
          have hbt := congrArg (fun x : Alt KS n => x.1 t) hb
          change (boundary KS n b).1 t = _
          simpa [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, z, face_i] using hbt
      let φ : ∀ m : ℕ, Finset P → Alt (indepComplex G) m := fun m Q =>
        if h : m = n + 1 then
          if hQ : Q.card = n + 1 then h ▸ (hstep Q hQ).choose else 0
        else φ_prev m Q
      have hφ_le : ∀ m ≤ n, ∀ Q : Finset P, φ m Q = φ_prev m Q := fun m hm Q => by
        have hne : m ≠ n + 1 := by omega
        simp [φ, hne]
      have hφ_top : ∀ (Q : Finset P) (hQ : Q.card = n + 1), φ (n + 1) Q = (hstep Q hQ).choose := by
        intro Q hQ; simp [φ, hQ]
      refine ⟨φ, ?_, ?_, ?_⟩
      · intro m hm Q hQ t ht i
        by_cases hmn : m ≤ n
        · rw [hφ_le m hmn Q] at ht; exact hsupp_prev m hmn Q hQ t ht i
        · have heq : m = n + 1 := by omega
          subst heq
          rw [hφ_top Q hQ] at ht
          exact (hstep Q hQ).choose_spec.1 t ht i
      · intro m hm Q hQ
        by_cases hmn : m ≤ n
        · rw [hφ_le m hmn Q]; exact hpi_prev m hmn Q hQ
        · have heq : m = n + 1 := by omega
          subst heq
          rw [hφ_top Q hQ]
          let cQ := (hstep Q hQ).choose
          have hsupp_pi : ∀ q, (pushforward G cls (n + 1) cQ).1 q ≠ 0 → Finset.univ.image q ⊆ Q := by
            intro q hq x hx
            rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            simp only [pushforward, LinearMap.coe_mk, AddHom.coe_mk] at hq
            have hex : ∃ t : Fin (n + 1) → V, cls ∘ t = q ∧ cQ.1 t ≠ 0 := by
              by_contra hall
              push Not at hall
              apply hq
              refine Finset.sum_eq_zero (fun t _ => ?_)
              split_ifs with hct
              · exact hall t hct
              · rfl
            rcases hex with ⟨t, hct, htne⟩
            have hqi : q i = cls (t i) := (congrFun hct i).symm
            exact hqi ▸ (hstep Q hQ).choose_spec.1 t htne i
          let lam : ℝ := (pushforward G cls (n + 1) cQ).1 (fun i => Q.orderEmbOfFin hQ i)
          have hpi_eq : pushforward G cls (n + 1) cQ = lam • faceChain (n + 1) Q :=
            eq_smul_faceChain_of_support hQ (pushforward G cls (n + 1) cQ) hsupp_pi
          have hbd_pi : boundary (fullSimplex P) n (pushforward G cls (n + 1) cQ) =
              boundary (fullSimplex P) n (faceChain (n + 1) Q) := by
            rw [boundary_pushforward, (hstep Q hQ).choose_spec.2, map_sum, boundary_faceChain_eq hQ]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_smul, hpi_prev n le_rfl (Q.erase (Q.orderEmbOfFin hQ i))
              (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q hQ i), hQ]; omega)]
          have hlam1 : lam = 1 := by
            have h1 : lam • boundary (fullSimplex P) n (faceChain (n + 1) Q) =
                boundary (fullSimplex P) n (faceChain (n + 1) Q) := by
              rw [← map_smul, ← hpi_eq]; exact hbd_pi
            have hsub0 : (lam - 1) • boundary (fullSimplex P) n (faceChain (n + 1) Q) = 0 := by
              rw [sub_eq_add_neg, add_smul, neg_smul, one_smul, h1, add_neg_cancel]
            rcases smul_eq_zero.mp hsub0 with h0 | hbd0
            · linarith
            · exact (boundary_faceChain_ne_zero hQ hbd0).elim
          rw [hpi_eq, hlam1, one_smul]
      · intro m hm Q hQ
        by_cases hmn : m + 1 ≤ n
        · rw [hφ_le (m + 1) hmn Q, hbd_prev m hmn Q hQ]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hφ_le m (by omega)]
        · have hmn_eq : m = n := by omega
          subst hmn_eq
          rw [hφ_top Q hQ, (hstep Q hQ).choose_spec.2]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [hφ_le m le_rfl]
  rcases hbuild (Fintype.card P) with ⟨φ, _, hpi, _⟩
  let cP : Alt (indepComplex G) (Fintype.card P) := φ (Fintype.card P) Finset.univ
  have huniv_card : (Finset.univ : Finset P).card = Fintype.card P := Finset.card_univ
  have hpiP := hpi (Fintype.card P) le_rfl Finset.univ huniv_card
  let embP : Fin (Fintype.card P) → P := fun i => (Finset.univ : Finset P).orderEmbOfFin huniv_card i
  have heval : (pushforward G cls (Fintype.card P) cP).1 embP = 1 := by
    rw [hpiP]; exact faceChain_apply_emb huniv_card
  have hex : ∃ t : Fin (Fintype.card P) → V, cls ∘ t = embP ∧ cP.1 t ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : (pushforward G cls (Fintype.card P) cP).1 embP = 0 := by
      simp only [pushforward, LinearMap.coe_mk, AddHom.coe_mk]
      refine Finset.sum_eq_zero (fun t _ => ?_)
      split_ifs with hct
      · exact hall t hct
      · rfl
    rw [h0] at heval
    norm_num at heval
  rcases hex with ⟨t, hct, htne⟩
  refine ⟨Finset.univ.image t, ?_, ?_⟩
  · by_contra hnot
    exact htne (alt_support cP hnot)
  · intro p
    have hrange := Finset.range_orderEmbOfFin (Finset.univ : Finset P) huniv_card
    have hp : p ∈ Set.range embP := hrange.symm ▸ Finset.mem_univ p
    rcases hp with ⟨i, hi⟩
    refine ⟨t i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    exact (congrFun hct i).trans hi

end Lemma21Transversal

section Lemma22Meshulam

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Delete a single edge `{u, v}` from `G`. -/
def deleteEdgeGraph (G : SimpleGraph V) (u v : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))
  symm := ⟨fun _ _ ⟨hadj, hne⟩ =>
    ⟨G.adj_symm hadj, fun h => hne (h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
      (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩⟩
  loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl x hadj⟩

/-- Explosion graph `G * e`: induced subgraph on vertices outside `N[u] ∪ N[v]`. -/
def explodeEdgeVerts (G : SimpleGraph V) (u v : V) : Finset V :=
  Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w)

def explodeEdgeGraph (G : SimpleGraph V) (u v : V) :
    SimpleGraph { w : V // w ∈ explodeEdgeVerts G u v } :=
  G.induce { w : V | w ∈ explodeEdgeVerts G u v }

/-- Double join `join2 u v c = join1 u (join1 v c)`. -/
def rawJoin2 (u v : V) {k : ℕ} (c : (Fin k → V) → ℝ) : (Fin (k + 2) → V) → ℝ :=
  rawJoin1 u (rawJoin1 v c)

omit [Fintype V] in
lemma rawJoin2_perm (u v : V) {k : ℕ} {c : (Fin k → V) → ℝ}
    (hc : ∀ (s : Fin k → V) (σ : Equiv.Perm (Fin k)), c (s ∘ σ) = (Equiv.Perm.sign σ : ℝ) * c s)
    (t : Fin (k + 2) → V) (σ : Equiv.Perm (Fin (k + 2))) :
    rawJoin2 u v c (t ∘ σ) = (Equiv.Perm.sign σ : ℝ) * rawJoin2 u v c t :=
  rawJoin1_perm u (rawJoin1_perm v hc) t σ

omit [Fintype V] in
/-- When `u ≠ v`, evaluating `rawJoin2 u v (fun s => a (Fin.cons u (Fin.cons v s)))` at `t`
recovers `a t` whenever `u, v ∈ range t` (and `0` otherwise). -/
lemma rawJoin2_extract {K : SimpComplex V} {u v : V} (huv : u ≠ v) {k : ℕ}
    (a : Alt K (k + 2)) (t : Fin (k + 2) → V) :
    rawJoin2 u v (fun s => a.1 (Fin.cons u (Fin.cons v s))) t =
      if (∃ i, t i = u) ∧ (∃ j, t j = v) then a.1 t else 0 := by
  split_ifs with hcond
  · by_cases hinj : Function.Injective t
    · rcases hcond with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hij : i ≠ j := fun h => huv (hi.symm.trans (h ▸ hj))
      rcases Fin.exists_succAbove_eq hij.symm with ⟨j', hj'⟩
      unfold rawJoin2 rawJoin1
      rw [Finset.sum_eq_single i]
      · simp only [hi, ↓reduceIte]
        rw [Finset.sum_eq_single j']
        · have hj'_eq : (t ∘ Fin.succAbove i) j' = v := by
            change t (Fin.succAbove i j') = v; rw [hj', hj]
          simp only [hj'_eq, ↓reduceIte]
          have ht1 : Fin.insertNth (α := fun _ => V) i u (t ∘ Fin.succAbove i) = t := by
            ext x
            by_cases hxi : x = i
            · rw [hxi, Fin.insertNth_apply_same (α := fun _ => V), hi]
            · rcases Fin.exists_succAbove_eq hxi with ⟨r, rfl⟩
              exact Fin.insertNth_apply_succAbove (α := fun _ => V) _ _ _ _
          have ht2 : Fin.insertNth (α := fun _ => V) j' v ((t ∘ Fin.succAbove i) ∘ Fin.succAbove j') =
              t ∘ Fin.succAbove i := by
            ext x
            by_cases hxj : x = j'
            · rw [hxj, Fin.insertNth_apply_same (α := fun _ => V), hj'_eq]
            · rcases Fin.exists_succAbove_eq hxj with ⟨r, rfl⟩
              exact Fin.insertNth_apply_succAbove (α := fun _ => V) _ _ _ _
          have h1 := alt_insertNth a i u (t ∘ Fin.succAbove i)
          rw [ht1] at h1
          have h2 : a.1 (Fin.cons u (t ∘ Fin.succAbove i)) =
              (-1 : ℝ) ^ (j' : ℕ) * a.1 (Fin.cons u (Fin.cons v ((t ∘ Fin.succAbove i) ∘ Fin.succAbove j'))) := by
            have hcons :
                Fin.cons (α := fun _ => V) u
                  (Fin.insertNth (α := fun _ => V) j' v ((t ∘ Fin.succAbove i) ∘ Fin.succAbove j')) =
                Fin.insertNth (α := fun _ => V) j'.succ v
                  (Fin.cons (α := fun _ => V) u ((t ∘ Fin.succAbove i) ∘ Fin.succAbove j')) := by
              ext x
              refine Fin.cases ?_ ?_ x
              · have h0eq : (0 : Fin (k + 2)) = j'.succ.succAbove 0 := (Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j')).symm
                rw [Fin.cons_zero]
                conv_rhs => rw [h0eq]
                rw [Fin.insertNth_apply_succAbove (α := fun _ => V), Fin.cons_zero]
              · intro r
                by_cases hr : r = j'
                · rw [hr, Fin.cons_succ, Fin.insertNth_apply_same (α := fun _ => V),
                    Fin.insertNth_apply_same (α := fun _ => V)]
                · rcases Fin.exists_succAbove_eq hr with ⟨s, rfl⟩
                  rw [Fin.cons_succ, Fin.insertNth_apply_succAbove (α := fun _ => V),
                    ← fin_succAbove_succ_succ, Fin.insertNth_apply_succAbove (α := fun _ => V),
                    Fin.cons_succ]
            conv_lhs => rw [← ht2]
            rw [hcons, alt_insertNth a]
            have hsw : Fin.cons (α := fun _ => V) v (Fin.cons u ((t ∘ Fin.succAbove i) ∘ Fin.succAbove j')) =
                (Fin.cons (α := fun _ => V) u (Fin.cons v ((t ∘ Fin.succAbove i) ∘ Fin.succAbove j'))) ∘
                  Equiv.swap (0 : Fin (k + 2)) 1 := by
              ext x
              refine Fin.cases ?_ (fun r => Fin.cases ?_ ?_ r) x
              · simp [Equiv.swap_apply_left]
              · simp [Equiv.swap_apply_right]
              · intro s
                have h0 : s.succ.succ ≠ (0 : Fin (k + 2)) := Fin.succ_ne_zero _
                have h1' : s.succ.succ ≠ (1 : Fin (k + 2)) := by
                  intro h; have : s.1 + 2 = 1 := congrArg Fin.val h; omega
                simp [Equiv.swap_apply_of_ne_of_ne h0 h1']
            have hne01 : (0 : Fin (k + 2)) ≠ 1 := Fin.zero_ne_one
            rw [hsw, alt_perm a, Equiv.Perm.sign_swap hne01]
            simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Fin.val_succ, pow_succ]
            ring
          rw [h1, h2]
        · intro r _ hrne
          have hne : (t ∘ Fin.succAbove i) r ≠ v := fun h =>
            hrne (Fin.succAbove_right_injective (hinj (h.trans hj.symm) |>.trans hj'.symm))
          simp only [hne, ↓reduceIte]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro r _ hrne
        have hne : t r ≠ u := fun h => hrne (hinj (h.trans hi.symm))
        simp only [hne, ↓reduceIte]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [alt_eq_zero_of_not_inj a hinj]
      unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨i1, i2, htEq, hi12⟩
      have hperm := rawJoin2_perm u v (c := fun s => a.1 (Fin.cons u (Fin.cons v s)))
        (fun s σ => by
          rw [cons_comp_liftPermSucc, cons_comp_liftPermSucc, alt_perm a, sign_liftPermSucc,
            sign_liftPermSucc])
        t (Equiv.swap i1 i2)
      have hcomp : t ∘ Equiv.swap i1 i2 = t := by
        ext x; simp only [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h1 h2
        · subst h1; exact htEq.symm
        · subst h2; exact htEq
        · rfl
      rw [hcomp, Equiv.Perm.sign_swap hi12] at hperm
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hperm
      linarith
  · unfold rawJoin2 rawJoin1
    refine Finset.sum_eq_zero (fun i _ => ?_)
    split_ifs with hti
    · have hnv : ∀ j, t j ≠ v := fun j hj => hcond ⟨⟨i, hti⟩, ⟨j, hj⟩⟩
      have hsum0 : ∑ r : Fin (k + 1),
          (if (t ∘ Fin.succAbove i) r = v then
            (-1 : ℝ) ^ (r : ℕ) * a.1 (Fin.cons u (Fin.cons v ((t ∘ Fin.succAbove i) ∘ Fin.succAbove r)))
          else 0) = 0 :=
        Finset.sum_eq_zero (fun r _ => by simp only [Function.comp_apply, hnv (Fin.succAbove i r), ↓reduceIte])
      rw [hsum0, mul_zero]
    · rfl

omit [Fintype V] in
/-- Evaluating `rawJoin2 u v c` at `Fin.cons u (Fin.cons v r)` returns `c r` when `c` avoids `u, v`. -/
lemma rawJoin2_cons_cons {u v : V} (huv : u ≠ v) {k : ℕ} {c : (Fin k → V) → ℝ}
    (hav : ∀ s, c s ≠ 0 → (∀ i, s i ≠ u) ∧ (∀ i, s i ≠ v)) (r : Fin k → V) :
    rawJoin2 u v c (Fin.cons u (Fin.cons v r)) = c r := by
  unfold rawJoin2 rawJoin1
  rw [Finset.sum_eq_single (0 : Fin (k + 2))]
  · simp only [Fin.cons_zero, ↓reduceIte, Fin.val_zero, pow_zero, one_mul]
    have h0 : Fin.cons (α := fun _ => V) u (Fin.cons v r) ∘ Fin.succAbove (0 : Fin (k + 2)) =
        Fin.cons v r := by
      ext i; simp [Fin.succAbove_zero]
    rw [h0]
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · have h0' : Fin.cons (α := fun _ => V) v r ∘ Fin.succAbove (0 : Fin (k + 1)) = r := by
        ext i; simp [Fin.succAbove_zero]
      simp only [Fin.cons_zero, ↓reduceIte, Fin.val_zero, pow_zero, one_mul, h0']
    · intro j _ hj0
      split_ifs with hvj
      · rcases Fin.exists_succ_eq.mpr hj0 with ⟨j', rfl⟩
        have hkpos : 0 < k := Nat.pos_of_ne_zero (by intro hk0; subst hk0; exact j'.elim0)
        let z0 : Fin k := ⟨0, hkpos⟩
        have hzero : c (Fin.cons v r ∘ Fin.succAbove j'.succ) = 0 := by
          by_contra hne
          have hz0 : (Fin.cons (α := fun _ => V) v r ∘ Fin.succAbove j'.succ) z0 = v := by
            have hlt : z0.castSucc < j'.succ := by change 0 < j'.1 + 1; omega
            have hs0 : j'.succ.succAbove z0 = 0 := by
              ext; simp [Fin.succAbove, z0]
            change Fin.cons (α := fun _ => V) v r (j'.succ.succAbove z0) = v
            rw [hs0]; rfl
          exact (hav _ hne).2 z0 hz0
        rw [hzero, mul_zero]
      · rfl
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro i _ hi0
    split_ifs with hui
    · rcases Fin.exists_succ_eq.mpr hi0 with ⟨i', rfl⟩
      have hsum0 : ∑ j : Fin (k + 1),
          (if (Fin.cons u (Fin.cons v r) ∘ Fin.succAbove i'.succ) j = v then
            (-1 : ℝ) ^ (j : ℕ) * c ((Fin.cons u (Fin.cons v r) ∘ Fin.succAbove i'.succ) ∘ Fin.succAbove j)
          else 0) = 0 := by
        refine Finset.sum_eq_zero (fun j _ => ?_)
        split_ifs with hvj
        · have hjne : j ≠ 0 := by
            intro hj0; subst hj0
            have h0eq : (Fin.cons (α := fun _ => V) u (Fin.cons v r) ∘ Fin.succAbove i'.succ) 0 = u := by
              change Fin.cons (α := fun _ => V) u (Fin.cons v r) (i'.succ.succAbove 0) = u
              rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i')]; rfl
            exact huv (h0eq.symm.trans hvj)
          have hkpos : 0 < k := by
            rcases Fin.exists_succ_eq.mpr hjne with ⟨j', rfl⟩
            exact Nat.pos_of_ne_zero (by intro hk0; subst hk0; exact j'.elim0)
          let z0 : Fin k := ⟨0, hkpos⟩
          have hzero : c ((Fin.cons u (Fin.cons v r) ∘ Fin.succAbove i'.succ) ∘ Fin.succAbove j) = 0 := by
            by_contra hne
            have h0 : ((Fin.cons (α := fun _ => V) u (Fin.cons v r) ∘ Fin.succAbove i'.succ) ∘
                Fin.succAbove j) z0 = u := by
              have hjgt : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hjne (Fin.ext h))
              have hs1 : j.succAbove z0 = 0 := by ext; simp [Fin.succAbove, Fin.lt_def, z0, hjgt]
              have hs2 : i'.succ.succAbove (0 : Fin (k + 1)) = 0 := Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i')
              change Fin.cons (α := fun _ => V) u (Fin.cons v r) (i'.succ.succAbove (j.succAbove z0)) = u
              rw [hs1, hs2]; rfl
            exact (hav _ hne).1 z0 h0
          rw [hzero, mul_zero]
        · rfl
      rw [hsum0, mul_zero]
    · rfl
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma rawBoundary_rawJoin2_zero (u v : V) (c : (Fin 0 → V) → ℝ) (t : Fin 1 → V) :
    rawWeightedAdjoint (fun _ => 1) (rawJoin2 u v c) t = rawJoin1 v c t - rawJoin1 u c t := by
  have h1 := rawBoundary_rawJoin1_succ u (rawJoin1 v c) t
  have h2 : rawWeightedAdjoint (fun _ => 1) (rawJoin1 v c) = c := by
    ext s; exact rawBoundary_rawJoin1_zero v c s
  rw [h2] at h1
  change rawWeightedAdjoint (fun _ => 1) (rawJoin1 u (rawJoin1 v c)) t = _
  linarith

lemma rawBoundary_rawJoin2_succ (u v : V) {r : ℕ} (c : (Fin (r + 1) → V) → ℝ) (t : Fin (r + 2) → V) :
    rawWeightedAdjoint (fun _ => 1) (rawJoin2 u v c) t =
      rawJoin1 v c t - rawJoin1 u c t + rawJoin2 u v (rawWeightedAdjoint (fun _ => 1) c) t := by
  have h1 := rawBoundary_rawJoin1_succ u (rawJoin1 v c) t
  have h2 : rawWeightedAdjoint (fun _ => 1) (rawJoin1 v c) =
      fun s => c s - rawJoin1 v (rawWeightedAdjoint (fun _ => 1) c) s := by
    ext s; linarith [rawBoundary_rawJoin1_succ v c s]
  have h3 : rawJoin1 u (rawWeightedAdjoint (fun _ => 1) (rawJoin1 v c)) t =
      rawJoin1 u c t - rawJoin2 u v (rawWeightedAdjoint (fun _ => 1) c) t := by
    rw [h2]
    unfold rawJoin2 rawJoin1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => by split_ifs <;> ring)
  change rawWeightedAdjoint (fun _ => 1) (rawJoin1 u (rawJoin1 v c)) t = _
  linarith

/-- Lemma 2.2 (Meshulam's edge inequality): for every edge `uv ∈ E(G)`,
`η(G) ≥ min(η(G - e), 1 + η(G * e))`. -/
theorem meshulam_edge_ineq (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    min (graphEta (deleteEdgeGraph G u v)) (1 + graphEta (explodeEdgeGraph G u v)) ≤
      graphEta G := by
  by_cases htop : graphEta G = ⊤
  · rw [htop]; exact le_top
  lift graphEta G to ℕ using htop with k hk
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have : Nonempty V := ⟨u⟩
  have hk1 : 1 ≤ k := by
    have := one_le_graphEta_of_nonempty G
    rw [← hk] at this
    exact Nat.cast_le.mp this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rcases exists_hasNonzeroHomology_of_complexEta_eq hk.symm with ⟨z, hz_cyc, hz_nb⟩
  -- Embed `z` into `K(G - e)`.
  have hsub_K : ∀ s, (indepComplex G).mem s → (indepComplex (deleteEdgeGraph G u v)).mem s :=
    fun s hs x hx y hy hadj => hs x hx y hy hadj.1
  let z_del : Alt (indepComplex (deleteEdgeGraph G u v)) (m + 1) :=
    ⟨z.1, ⟨fun t ht => alt_support z (fun h => ht (hsub_K _ h)), z.2.2⟩⟩
  have hz_del_cyc : IsCycle (indepComplex (deleteEdgeGraph G u v)) (m + 1) z_del := by
    ext t
    exact congrArg (fun x => x.1 t) hz_cyc
  -- Case 1: `z_del` does not bound in `K(G - e)`.
  by_cases hbd_del : IsBoundary (indepComplex (deleteEdgeGraph G u v)) (m + 1) z_del
  · -- Case 2: `z_del = ∂ a` in `K(G - e)`; show `η(G * e) ≤ m`, hence `1 + η(G * e) ≤ m + 1`.
    refine le_trans (min_le_right _ _) ?_
    have hη_exp : graphEta (explodeEdgeGraph G u v) ≤ m := by
      unfold explodeEdgeGraph
      rw [← complexEta_restrict_eq_induce G (explodeEdgeVerts G u v)]
      apply complexEta_le_of_hasNonzeroHomology
      let Ke := (indepComplex G).restrict (explodeEdgeVerts G u v)
      rcases hbd_del with ⟨a, ha⟩
      -- Extract `c ∈ Alt Ke m` by `c s = a (Fin.cons u (Fin.cons v s))`.
      have hc_supp : ∀ s : Fin m → V, a.1 (Fin.cons u (Fin.cons v s)) ≠ 0 →
          Ke.mem (Finset.univ.image s) := by
        intro s hs
        have ha_mem : (indepComplex (deleteEdgeGraph G u v)).mem
            (Finset.univ.image (Fin.cons u (Fin.cons v s))) := by
          by_contra hnot; exact hs (alt_support a hnot)
        have ha_inj : Function.Injective (Fin.cons u (Fin.cons v s)) := by
          by_contra hni; exact hs (alt_eq_zero_of_not_inj a hni)
        refine ⟨?_, ?_⟩
        · intro x hx y hy hadj
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          have hxi_ne_u : s i ≠ u := fun h =>
            (Fin.succ_ne_zero i.succ).symm (ha_inj (show Fin.cons (α := fun _ => V) u (Fin.cons (α := fun _ => V) v s) 0 = Fin.cons (α := fun _ => V) u (Fin.cons (α := fun _ => V) v s) i.succ.succ from h.symm))
          have hxi_ne_v : s i ≠ v := fun h =>
            (Fin.succ_ne_zero i).symm (Fin.succ_injective _ (ha_inj (show Fin.cons (α := fun _ => V) u (Fin.cons (α := fun _ => V) v s) 1 = Fin.cons (α := fun _ => V) u (Fin.cons (α := fun _ => V) v s) i.succ.succ from h.symm)))
          exact ha_mem (s i) (Finset.mem_image.mpr ⟨i.succ.succ, Finset.mem_univ _, rfl⟩)
            (s j) (Finset.mem_image.mpr ⟨j.succ.succ, Finset.mem_univ _, rfl⟩)
            ⟨hadj, by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hxi_ne_u h1; exact hxi_ne_v h1]⟩
        · intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          have hne_u : s i ≠ u := fun h =>
            (Fin.succ_ne_zero i.succ).symm (ha_inj (show Fin.cons (α := fun _ => V) u (Fin.cons (α := fun _ => V) v s) 0 = Fin.cons (α := fun _ => V) u (Fin.cons (α := fun _ => V) v s) i.succ.succ from h.symm))
          have hne_v : s i ≠ v := fun h =>
            (Fin.succ_ne_zero i).symm (Fin.succ_injective _ (ha_inj (show Fin.cons (α := fun _ => V) u (Fin.cons (α := fun _ => V) v s) 1 = Fin.cons (α := fun _ => V) u (Fin.cons (α := fun _ => V) v s) i.succ.succ from h.symm)))
          have hnadj_u : ¬ G.Adj u (s i) := fun hadj =>
            ha_mem u (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
              (s i) (Finset.mem_image.mpr ⟨i.succ.succ, Finset.mem_univ _, rfl⟩)
              ⟨hadj, by rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> [exact hne_v h2; exact huv_ne h1]⟩
          have hnadj_v : ¬ G.Adj v (s i) := fun hadj =>
            ha_mem v (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)
              (s i) (Finset.mem_image.mpr ⟨i.succ.succ, Finset.mem_univ _, rfl⟩)
              ⟨hadj, by rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [exact huv_ne h1.symm; exact hne_u h2]⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_u, hne_v, hnadj_u, hnadj_v⟩
      let c : Alt Ke m :=
        ⟨fun s => a.1 (Fin.cons u (Fin.cons v s)),
         ⟨fun s hs => by by_contra hne; exact hs (hc_supp s hne),
          fun s σ => by
            dsimp only
            rw [cons_comp_liftPermSucc, cons_comp_liftPermSucc, alt_perm a, sign_liftPermSucc,
              sign_liftPermSucc]⟩⟩
      -- Set `b = a - join2 u v c ∈ Alt K(G) (m + 2)`.
      let b : Alt (indepComplex G) (m + 2) :=
        ⟨fun t => a.1 t - rawJoin2 u v c.1 t,
         ⟨fun t ht => by
            dsimp only [c]
            rw [rawJoin2_extract huv_ne a t]
            split_ifs with hcond
            · ring
            · have hnot_del : ¬ (indepComplex (deleteEdgeGraph G u v)).mem (Finset.univ.image t) := by
                intro hdel
                apply ht
                intro x hx y hy hadj
                rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
                rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
                apply hdel _ hx _ hy
                refine ⟨hadj, ?_⟩
                rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
                · exact hcond ⟨⟨i, h1⟩, ⟨j, h2⟩⟩
                · exact hcond ⟨⟨j, h2⟩, ⟨i, h1⟩⟩
              rw [alt_support a hnot_del, sub_zero],
          fun t σ => by
            dsimp only
            rw [alt_perm a, rawJoin2_perm u v c.2.2 t σ]
            ring⟩⟩
      -- `a = b + join2 u v c`, so `z - ∂ b = ∂ (join2 u v c)`.
      have hz_sub_b : ∀ t : Fin (m + 1) → V,
          z.1 t - (boundary (indepComplex G) (m + 1) b).1 t =
            rawWeightedAdjoint (fun _ => 1) (rawJoin2 u v c.1) t := by
        intro t
        have ha_t := congrArg (fun x => x.1 t) ha
        change rawWeightedAdjoint (fun _ => 1) a.1 t = z.1 t at ha_t
        change z.1 t - rawWeightedAdjoint (fun _ => 1) (fun s => a.1 s - rawJoin2 u v c.1 s) t = _
        have hlin : rawWeightedAdjoint (fun _ => 1) (fun s => a.1 s - rawJoin2 u v c.1 s) t =
            rawWeightedAdjoint (fun _ => 1) a.1 t -
              rawWeightedAdjoint (fun _ => 1) (rawJoin2 u v c.1) t := by
          unfold rawWeightedAdjoint
          simp only [one_mul, Finset.sum_sub_distrib]
        linarith
      -- Show `c` is a cycle in `Ke`!
      have hc_cyc : IsCycle Ke m c := by
        cases m with
        | zero => trivial
        | succ r =>
          ext s
          have hts := hz_sub_b (Fin.cons u (Fin.cons v s))
          rw [rawBoundary_rawJoin2_succ u v c.1] at hts
          have hnot_ind : ¬ (indepComplex G).mem (Finset.univ.image (Fin.cons u (Fin.cons v s))) := by
            intro hind
            exact hind u (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
              v (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩) huv
          have hz0 : z.1 (Fin.cons u (Fin.cons v s)) = 0 := alt_support z hnot_ind
          have hdb0 : (boundary (indepComplex G) (r + 2) b).1 (Fin.cons u (Fin.cons v s)) = 0 :=
            alt_support (boundary (indepComplex G) (r + 2) b) hnot_ind
          have hc_av : ∀ q, c.1 q ≠ 0 → (∀ i, q i ≠ u) ∧ (∀ i, q i ≠ v) := by
            intro q hq
            have hmem := hc_supp q hq
            refine ⟨fun i => ?_, fun i => ?_⟩
            · have hi := (Finset.mem_filter.mp (hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).2
              exact hi.1
            · have hi := (Finset.mem_filter.mp (hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).2
              exact hi.2.1
          have hjv0 : rawJoin1 v c.1 (Fin.cons u (Fin.cons v s)) = 0 := by
            unfold rawJoin1
            refine Finset.sum_eq_zero (fun i _ => ?_)
            split_ifs with hvi
            · have hi0 : i ≠ 0 := fun h => huv_ne (by simpa [h] using hvi)
              have h0 : (Fin.cons u (Fin.cons v s) ∘ Fin.succAbove i) 0 = u := by
                simp [Fin.succAbove_ne_zero_zero, hi0]
              have hc0 : c.1 (Fin.cons u (Fin.cons v s) ∘ Fin.succAbove i) = 0 := by
                by_contra hne; exact (hc_av _ hne).1 0 h0
              rw [hc0, mul_zero]
            · rfl
          have hju0 : rawJoin1 u c.1 (Fin.cons u (Fin.cons v s)) = 0 := by
            unfold rawJoin1
            refine Finset.sum_eq_zero (fun i _ => ?_)
            split_ifs with hui
            · have hi1 : i ≠ 1 := fun h => huv_ne (by simpa [h] using hui.symm)
              have hv_in : ∃ j, (Fin.cons u (Fin.cons v s) ∘ Fin.succAbove i) j = v := by
                rcases Fin.exists_succAbove_eq hi1.symm with ⟨j, hj⟩
                exact ⟨j, by change Fin.cons (α := fun _ => V) u (Fin.cons (α := fun _ => V) v s) (Fin.succAbove i j) = v; rw [hj]; rfl⟩
              rcases hv_in with ⟨j, hj⟩
              have hc0 : c.1 (Fin.cons u (Fin.cons v s) ∘ Fin.succAbove i) = 0 := by
                by_contra hne; exact (hc_av _ hne).2 j hj
              rw [hc0, mul_zero]
            · rfl
          have hdc_av : ∀ q, rawWeightedAdjoint (fun _ => 1) c.1 q ≠ 0 →
              (∀ i, q i ≠ u) ∧ (∀ i, q i ≠ v) := by
            intro q hq
            have hmem : Ke.mem (Finset.univ.image q) := by
              by_contra hnot; exact hq ((alt_support (boundary Ke r c)) hnot)
            refine ⟨fun i => ?_, fun i => ?_⟩
            · exact (Finset.mem_filter.mp (hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).2.1
            · exact (Finset.mem_filter.mp (hmem.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).2.2.1
          have hj2 := rawJoin2_cons_cons huv_ne hdc_av s
          change (boundary Ke r c).1 s = 0
          change rawWeightedAdjoint (fun _ => 1) c.1 s = 0
          linarith
      -- Show `c` does not bound in `Ke`!
      refine ⟨c, hc_cyc, ?_⟩
      rintro ⟨d, hd⟩
      apply hz_nb
      -- Construct `b' = b - join1 v d + join1 u d ∈ Alt K(G) (m + 2)` filling `z`!
      have hjoin_mem : ∀ (w : V) (hw : w = u ∨ w = v),
          ∀ t : Fin (m + 2) → V, ¬ (indepComplex G).mem (Finset.univ.image t) →
            rawJoin1 w d.1 t = 0 := by
        intro w hw t ht
        unfold rawJoin1
        refine Finset.sum_eq_zero (fun i _ => ?_)
        split_ifs with hti
        · have hnot : ¬ Ke.mem (Finset.univ.image (t ∘ Fin.succAbove i)) := by
            intro ⟨hind, hsub⟩
            apply ht
            intro x hx y hy hadj
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨b', _, rfl⟩
            by_cases ha : a = i
            · rcases ha with rfl
              by_cases hb' : b' = a
              · rcases hb' with rfl; exact G.loopless.irrefl _ hadj
              · rcases Fin.exists_succAbove_eq hb' with ⟨r, rfl⟩
                have hr := (Finset.mem_filter.mp (hsub (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))).2
                rw [hti] at hadj
                rcases hw with rfl | rfl
                · exact hr.2.2.1 hadj
                · exact hr.2.2.2 hadj
            · by_cases hb' : b' = i
              · rcases hb' with rfl
                rcases Fin.exists_succAbove_eq ha with ⟨r, rfl⟩
                have hr := (Finset.mem_filter.mp (hsub (Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))).2
                rw [hti] at hadj
                rcases hw with rfl | rfl
                · exact hr.2.2.1 (G.adj_symm hadj)
                · exact hr.2.2.2 (G.adj_symm hadj)
              · rcases Fin.exists_succAbove_eq ha with ⟨ra, rfl⟩
                rcases Fin.exists_succAbove_eq hb' with ⟨rb, rfl⟩
                exact hind _ (Finset.mem_image.mpr ⟨ra, Finset.mem_univ _, rfl⟩)
                  _ (Finset.mem_image.mpr ⟨rb, Finset.mem_univ _, rfl⟩) hadj
          rw [alt_support d hnot, mul_zero]
        · rfl
      let b' : Alt (indepComplex G) (m + 2) :=
        ⟨fun t => b.1 t - rawJoin1 v d.1 t + rawJoin1 u d.1 t,
         ⟨fun t ht => by
            dsimp only
            rw [alt_support b ht, hjoin_mem v (Or.inr rfl) t ht, hjoin_mem u (Or.inl rfl) t ht]; ring,
          fun t σ => by
            dsimp only
            rw [alt_perm b, rawJoin1_perm v d.2.2, rawJoin1_perm u d.2.2]; ring⟩⟩
      refine ⟨b', ?_⟩
      ext t
      have hlin : (boundary (indepComplex G) (m + 1) b').1 t =
          (boundary (indepComplex G) (m + 1) b).1 t -
            rawWeightedAdjoint (fun _ => 1) (rawJoin1 v d.1) t +
            rawWeightedAdjoint (fun _ => 1) (rawJoin1 u d.1) t := by
        simp only [boundary, weightedAdjoint, LinearMap.coe_mk, AddHom.coe_mk, rawWeightedAdjoint,
          b', one_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcv := rawBoundary_rawJoin1_succ v d.1 t
      have hcu := rawBoundary_rawJoin1_succ u d.1 t
      have hdd : rawWeightedAdjoint (fun _ => 1) d.1 = c.1 := by
        ext s; exact congrArg (fun x => x.1 s) hd
      rw [hdd] at hcv hcu
      have hts := hz_sub_b t
      have hjoin2_cyc : rawWeightedAdjoint (fun _ => 1) (rawJoin2 u v c.1) t =
          rawJoin1 v c.1 t - rawJoin1 u c.1 t := by
        cases m with
        | zero => exact rawBoundary_rawJoin2_zero u v c.1 t
        | succ r =>
          rw [rawBoundary_rawJoin2_succ u v c.1 t]
          have hc0 : rawWeightedAdjoint (fun _ => 1) c.1 = 0 := by
            ext s; exact congrArg (fun x => x.1 s) hc_cyc
          rw [hc0]; simp [rawJoin2, rawJoin1]
      rw [hjoin2_cyc] at hts
      linarith
    calc
      1 + graphEta (explodeEdgeGraph G u v) ≤ 1 + (m : ℕ∞) := add_le_add_right hη_exp 1
      _ = ((m + 1 : ℕ) : ℕ∞) := by push_cast; ring
  · -- Case 1: `z_del` does not bound in `K(G - e)`, so `η(G - e) ≤ m + 1 = η(G)`.
    refine le_trans (min_le_left _ _) ?_
    exact complexEta_le_of_hasNonzeroHomology ⟨z_del, hz_del_cyc, hbd_del⟩

end Lemma22Meshulam

section Lemma23Incidence

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adjoint maps with respect to positive-definite inner products have equal range finrank. -/
private lemma finrank_range_eq_of_adjoint
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (iE : E → E → ℝ) (iF : F → F → ℝ)
    (hiE : ∀ x, iE x x = 0 → x = 0)
    (hiF : ∀ y, iF y y = 0 → y = 0)
    (hiE_zero : ∀ x, iE x 0 = 0)
    (hiF_zero : ∀ y, iF 0 y = 0)
    (T : E →ₗ[ℝ] F) (Ts : F →ₗ[ℝ] E) (c : ℝ) (hc : c ≠ 0)
    (hadj : ∀ x y, iF (T x) y = c * iE x (Ts y)) :
    Module.finrank ℝ (LinearMap.range T) = Module.finrank ℝ (LinearMap.range Ts) := by
  have hle1 : Module.finrank ℝ (LinearMap.range T) ≤ Module.finrank ℝ (LinearMap.range Ts) := by
    let φ : LinearMap.range T →ₗ[ℝ] LinearMap.range Ts :=
      LinearMap.codRestrict (LinearMap.range Ts) (Ts.domRestrict (LinearMap.range T))
        (fun y => LinearMap.mem_range_self Ts y.1)
    have hinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      rcases y with ⟨_, x, rfl⟩
      have h0 : Ts (T x) = 0 := congrArg Subtype.val hy
      have hFF : iF (T x) (T x) = 0 := by rw [hadj x (T x), h0, hiE_zero, mul_zero]
      ext
      exact hiF (T x) hFF
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hle2 : Module.finrank ℝ (LinearMap.range Ts) ≤ Module.finrank ℝ (LinearMap.range T) := by
    let ψ : LinearMap.range Ts →ₗ[ℝ] LinearMap.range T :=
      LinearMap.codRestrict (LinearMap.range T) (T.domRestrict (LinearMap.range Ts))
        (fun x => LinearMap.mem_range_self T x.1)
    have hinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      rcases x with ⟨_, y, rfl⟩
      have h0 : T (Ts y) = 0 := congrArg Subtype.val hx
      have hEE : c * iE (Ts y) (Ts y) = 0 := by rw [← hadj (Ts y) y, h0, hiF_zero]
      ext
      exact hiE (Ts y) ((mul_eq_zero.mp hEE).resolve_left hc)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  exact le_antisymm hle1 hle2

/-- From `HasNonzeroHomology K (m + 1)` and positive weights `w > 0`, construct a nonzero
harmonic cochain `f ∈ Alt K (m + 1)` with `d f = 0` and `d*_w f = 0`. -/
lemma exists_harmonic_cochain (K : SimpComplex V) (m : ℕ)
    (hhom : HasNonzeroHomology K (m + 1)) {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    ∃ f : Alt K (m + 1), f ≠ 0 ∧
      coboundary K (m + 1) f = 0 ∧ weightedAdjoint K w m f = 0 := by
  have hrk : ∀ (j : ℕ) (u : V → ℝ), (∀ v, 0 < u v) →
      Module.finrank ℝ (LinearMap.range (coboundary K j)) =
      Module.finrank ℝ (LinearMap.range (weightedAdjoint K u j)) := by
    intro j u hu
    refine finrank_range_eq_of_adjoint
      (fun x y : Alt K j => wInner u x.1 y.1)
      (fun x y : Alt K (j + 1) => wInner u x.1 y.1)
      (fun x hx => Subtype.ext ((wInner_self_eq_zero_iff hu).mp hx))
      (fun y hy => Subtype.ext ((wInner_self_eq_zero_iff hu).mp hy))
      (fun x => by simp [wInner])
      (fun y => by simp [wInner])
      (coboundary K j) (weightedAdjoint K u j) ((j + 1 : ℕ) : ℝ)
      (by positivity)
      (fun x y => wInner_coboundary K u j x y)
  have hlt_hom :
      Module.finrank ℝ (LinearMap.range (boundary K (m + 1))) <
      Module.finrank ℝ (LinearMap.ker (boundary K m)) := by
    have hle : LinearMap.range (boundary K (m + 1)) ≤ LinearMap.ker (boundary K m) := by
      rintro _ ⟨b, rfl⟩
      exact boundary_comp_boundary K m b
    have hlt_sub : LinearMap.range (boundary K (m + 1)) < LinearMap.ker (boundary K m) := by
      rcases hhom with ⟨z, hcyc, hnb⟩
      refine lt_of_le_of_ne hle ?_
      intro hEq
      have hz_mem : z ∈ LinearMap.range (boundary K (m + 1)) := hEq ▸ hcyc
      exact hnb hz_mem
    exact Submodule.finrank_lt_finrank_of_lt hlt_sub
  have hrk_d1 :
      Module.finrank ℝ (LinearMap.range (coboundary K (m + 1))) =
      Module.finrank ℝ (LinearMap.range (boundary K (m + 1))) :=
    hrk (m + 1) (fun _ => 1) (fun _ => one_pos)
  have hrk_d0 :
      Module.finrank ℝ (LinearMap.range (coboundary K m)) =
      Module.finrank ℝ (LinearMap.range (boundary K m)) :=
    hrk m (fun _ => 1) (fun _ => one_pos)
  have hrk_dw :
      Module.finrank ℝ (LinearMap.range (weightedAdjoint K w m)) =
      Module.finrank ℝ (LinearMap.range (coboundary K m)) :=
    (hrk m w hw).symm
  have h1 := LinearMap.finrank_range_add_finrank_ker (coboundary K (m + 1))
  have h2 := LinearMap.finrank_range_add_finrank_ker (boundary K m)
  have hgt :
      Module.finrank ℝ (LinearMap.range (weightedAdjoint K w m)) <
      Module.finrank ℝ (LinearMap.ker (coboundary K (m + 1))) := by
    omega
  let U := LinearMap.ker (coboundary K (m + 1))
  let W := LinearMap.ker (weightedAdjoint K w m)
  have h3 := LinearMap.finrank_range_add_finrank_ker (weightedAdjoint K w m)
  have hsup_le : Module.finrank ℝ (U ⊔ W : Submodule ℝ (Alt K (m + 1))) ≤
      Module.finrank ℝ (Alt K (m + 1)) := Submodule.finrank_le _
  have hinf_sup := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hker_pos : 0 < Module.finrank ℝ (U ⊓ W : Submodule ℝ (Alt K (m + 1))) := by
    have hgt' : Module.finrank ℝ (LinearMap.range (weightedAdjoint K w m)) < Module.finrank ℝ U := hgt
    have h3' : Module.finrank ℝ (LinearMap.range (weightedAdjoint K w m)) + Module.finrank ℝ W =
        Module.finrank ℝ (Alt K (m + 1)) := h3
    omega
  have hker_nontriv : Nontrivial (U ⊓ W : Submodule ℝ (Alt K (m + 1))) :=
    Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨f, hf_d, hf_dw⟩, hne⟩ := exists_ne (0 : (U ⊓ W : Submodule ℝ (Alt K (m + 1))))
  refine ⟨f, ?_, hf_d, hf_dw⟩
  intro hf0
  apply hne
  exact Subtype.ext hf0

omit [Fintype V] in
/-- Value `(f t)^2` depends only on the unordered image `s = Finset.univ.image t` for alternating `f`. -/
private lemma alt_sq_eq_of_image_eq {K : SimpComplex V} {n : ℕ} (f : Alt K n)
    {t1 t2 : Fin n → V} (h1 : Function.Injective t1) (_h2 : Function.Injective t2)
    (himg : Finset.univ.image t1 = Finset.univ.image t2) :
    f.1 t1 ^ 2 = f.1 t2 ^ 2 := by
  have hmem : ∀ i, ∃ j, t2 j = t1 i := by
    intro i
    have : t1 i ∈ Finset.univ.image t2 := himg ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rcases Finset.mem_image.mp this with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let g : Fin n → Fin n := fun i => (hmem i).choose
  have hg : ∀ i, t2 (g i) = t1 i := fun i => (hmem i).choose_spec
  have hginj : Function.Injective g := fun i j h => h1 (by rw [← hg i, ← hg j, h])
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have ht : t1 = t2 ∘ σ := by ext i; exact (hg i).symm
  rw [ht, alt_perm f t2 σ, mul_pow]
  have hsign : ((Equiv.Perm.sign σ : ℝ)) ^ 2 = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]

/-- The common squared value `(f t)^2` on an unordered `n`-subset `s` (0 if `s.card ≠ n`). -/
private def faceSq {K : SimpComplex V} {n : ℕ} (f : Alt K n) (s : Finset V) : ℝ :=
  if h : ∃ t : Fin n → V, Function.Injective t ∧ Finset.univ.image t = s then
    (f.1 h.choose) ^ 2
  else 0

private lemma faceSq_eq {K : SimpComplex V} {n : ℕ} (f : Alt K n) {s : Finset V}
    {t : Fin n → V} (ht : Function.Injective t) (himg : Finset.univ.image t = s) :
    faceSq f s = (f.1 t) ^ 2 := by
  have h : ∃ t' : Fin n → V, Function.Injective t' ∧ Finset.univ.image t' = s := ⟨t, ht, himg⟩
  simp only [faceSq, h, ↓reduceDIte]
  exact alt_sq_eq_of_image_eq f h.choose_spec.1 ht (h.choose_spec.2.trans himg.symm)

/-- Count of injective tuples `Fin n → V` with image equal to a given `n`-subset `s` is `n!`. -/
private lemma card_inj_with_image {n : ℕ} (s : Finset V) (hs : s.card = n) :
    ((Finset.univ : Finset (Fin n → V)).filter
      (fun t => Function.Injective t ∧ Finset.univ.image t = s)).card = n.factorial := by
  have e0 : Fin n ≃ s := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hs)).symm
  let F := (Finset.univ : Finset (Fin n → V)).filter
    (fun t => Function.Injective t ∧ Finset.univ.image t = s)
  have hbij : F.card = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    refine Finset.card_bij (fun t ht => ?_) ?_ ?_ ?_
    · have h1 := (Finset.mem_filter.mp ht).2.1
      have h2 := (Finset.mem_filter.mp ht).2.2
      have hmem : ∀ i, t i ∈ s := fun i => h2 ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      let g : Fin n → Fin n := fun i => e0.symm ⟨t i, hmem i⟩
      have hginj : Function.Injective g := fun i j hij => by
        have := e0.symm.injective hij
        exact h1 (congrArg Subtype.val this)
      exact Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    · intro _ _; exact Finset.mem_univ _
    · intro t1 ht1 t2 ht2 hEq
      ext i
      have hi := congrArg (fun σ : Equiv.Perm (Fin n) => (e0 (σ i)).1) hEq
      simpa using hi
    · intro σ _
      let t : Fin n → V := fun i => (e0 (σ i)).1
      have ht_inj : Function.Injective t := fun i j h =>
        σ.injective (e0.injective (Subtype.ext h))
      have ht_img : Finset.univ.image t = s := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, t]
        constructor
        · rintro ⟨i, rfl⟩; exact (e0 (σ i)).2
        · intro hv; exact ⟨σ.symm (e0.symm ⟨v, hv⟩), by simp⟩
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_inj, ht_img⟩, ?_⟩
      ext i
      simp [t]
  rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- Express `wInner w f f` as `n! * ∑_{|s|=n} w(s) * faceSq f s`. -/
private lemma wInner_eq_factorial_sum {K : SimpComplex V} (w : V → ℝ) {n : ℕ} (f : Alt K n) :
    wInner w f.1 f.1 =
      (n.factorial : ℝ) *
        ∑ s ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = n),
          (∏ x ∈ s, w x) * faceSq f s := by
  unfold wInner
  have hfilt :
      ∑ t : Fin n → V, (∏ i : Fin n, w (t i)) * f.1 t * f.1 t =
      ∑ t ∈ (Finset.univ : Finset (Fin n → V)).filter Function.Injective,
        (∏ i : Fin n, w (t i)) * (f.1 t) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs with hinj
    · ring
    · rw [alt_eq_zero_of_not_inj f hinj]; ring
  rw [hfilt]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun t => Finset.univ.image t)
    (t := (Finset.univ : Finset (Finset V)).filter (fun s => s.card = n))]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    have hscard : s.card = n := (Finset.mem_filter.mp hs).2
    have hconst : ∀ t ∈ ((Finset.univ : Finset (Fin n → V)).filter Function.Injective).filter
        (fun t => Finset.univ.image t = s),
        (∏ i : Fin n, w (t i)) * (f.1 t) ^ 2 = (∏ x ∈ s, w x) * faceSq f s := by
      intro t ht
      rw [Finset.mem_filter, Finset.mem_filter] at ht
      rcases ht with ⟨⟨_, hinj⟩, himg⟩
      rw [faceSq_eq f hinj himg, ← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt_eq :
        ((Finset.univ : Finset (Fin n → V)).filter Function.Injective).filter
          (fun t => Finset.univ.image t = s) =
        (Finset.univ : Finset (Fin n → V)).filter
          (fun t => Function.Injective t ∧ Finset.univ.image t = s) := by
      ext t; simp
    rw [hfilt_eq, card_inj_with_image s hscard]
  · intro t ht
    rw [Finset.mem_filter] at ht ⊢
    exact ⟨Finset.mem_univ _, by rw [Finset.card_image_of_injective _ ht.2, Finset.card_fin]⟩

/-- For any positive weights `w > 0`, `∑ w ≤ k * max_v (Dw)_v`. -/
lemma hodge_weight_bound (G : SimpleGraph V) {ι : Type*} [DecidableEq ι]
    (S : V → Finset ι) (hS : ∀ u v, G.Adj u v → (S u ∩ S v).Nonempty)
    {k : ℕ} (hk : graphEta G = (k : ℕ∞)) [Nonempty V]
    {w : V → ℝ} (hw : ∀ u, 0 < w u) :
    ∑ u : V, w u ≤ (k : ℝ) *
      (Finset.univ.sup' Finset.univ_nonempty
        (fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ) * w u)) := by
  have hk1 : 1 ≤ k := by
    have := one_le_graphEta_of_nonempty G
    rw [hk] at this
    exact Nat.cast_le.mp this
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  have hhom := exists_hasNonzeroHomology_of_complexEta_eq hk
  rcases exists_harmonic_cochain (indepComplex G) m hhom hw with ⟨f, hf_ne, hfd, hfdw⟩
  -- Extend `f` to `Alt (fullSimplex V) (m + 1)`.
  let fΔ : Alt (fullSimplex V) (m + 1) :=
    ⟨f.1, ⟨fun _ h => (h trivial).elim, f.2.2⟩⟩
  let dfΔ : Alt (fullSimplex V) (m + 2) := coboundary (fullSimplex V) (m + 1) fΔ
  have hfdwΔ : weightedAdjoint (fullSimplex V) w m fΔ = 0 := by
    ext t; exact congrArg (fun x => x.1 t) hfdw
  have hhodge := hodge_identity_fullSimplex w m fΔ
  rw [hfdwΔ, map_zero, zero_add] at hhodge
  -- `wInner w dfΔ dfΔ = (m + 2) * W_0 * wInner w fΔ fΔ`.
  let W0 : ℝ := ∑ u : V, w u
  have hnorm_eq : wInner w dfΔ.1 dfΔ.1 = ((m + 2 : ℕ) : ℝ) * W0 * wInner w fΔ.1 fΔ.1 := by
    have h1 := wInner_coboundary (fullSimplex V) w (m + 1) fΔ dfΔ
    change wInner w dfΔ.1 dfΔ.1 = ((m + 2 : ℕ) : ℝ) * wInner w fΔ.1 _ at h1
    rw [h1, hhodge]
    unfold wInner W0
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => by ring)
  -- Key Hodge edge-sum inequality (2.2) in unordered Finset form!
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ) * w u)
  -- First, for any tuple `τ : Fin m → V`, bound the edge sum using PSD of `D_{uv} = |S u ∩ S v|`:
  have hpsd_edge : ∀ g : V → ℝ,
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
        (if G.Adj u v then w u * w v * (g u - g v) ^ 2 else 0) ≤
      L * ∑ u : V, w u * (g u) ^ 2 := by
    intro g
    let ground : Finset ι := Finset.univ.biUnion S
    have hD_le : ∀ u v : V,
        (if G.Adj u v then w u * w v * (g u - g v) ^ 2 else 0) ≤
        ((S u ∩ S v).card : ℝ) * w u * w v * (g u - g v) ^ 2 := by
      intro u v
      have hnn : 0 ≤ w u * w v * (g u - g v) ^ 2 := by
        have := hw u; have := hw v; positivity
      split_ifs with hadj
      · have h1 : (1 : ℝ) ≤ ((S u ∩ S v).card : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr (hS u v hadj)
        nlinarith
      · have h0 : (0 : ℝ) ≤ ((S u ∩ S v).card : ℝ) := Nat.cast_nonneg _
        nlinarith
    have h1 :
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          (if G.Adj u v then w u * w v * (g u - g v) ^ 2 else 0) ≤
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          ((S u ∩ S v).card : ℝ) * w u * w v * (g u - g v) ^ 2 := by
      have hsum :
          (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * (g u - g v) ^ 2 else 0) ≤
          ∑ u : V, ∑ v : V, ((S u ∩ S v).card : ℝ) * w u * w v * (g u - g v) ^ 2 :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => hD_le u v))
      linarith
    have hexpand :
        (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
          ((S u ∩ S v).card : ℝ) * w u * w v * (g u - g v) ^ 2 =
        (∑ u : V, w u * (g u) ^ 2 * (∑ v : V, ((S v ∩ S u).card : ℝ) * w v)) -
        ∑ i ∈ ground, (∑ u : V, if i ∈ S u then w u * g u else 0) ^ 2 := by
      have hcard_sum : ∀ u v : V,
          ((S u ∩ S v).card : ℝ) =
            ∑ i ∈ ground, (if i ∈ S u then (1 : ℝ) else 0) * (if i ∈ S v then 1 else 0) := by
        intro u v
        have hsub : S u ∩ S v ⊆ ground :=
          Finset.Subset.trans Finset.inter_subset_left (Finset.subset_biUnion_of_mem S (Finset.mem_univ u))
        have hrew : ∀ i ∈ ground,
            (if i ∈ S u then (1 : ℝ) else 0) * (if i ∈ S v then 1 else 0) =
            if i ∈ S u ∩ S v then 1 else 0 := by
          intro i _
          by_cases hu : i ∈ S u <;> by_cases hv : i ∈ S v <;> simp [hu, hv]
        rw [Finset.sum_congr rfl hrew, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hquad :
          ∑ i ∈ ground, (∑ u : V, if i ∈ S u then w u * g u else 0) ^ 2 =
          ∑ u : V, ∑ v : V, ((S u ∩ S v).card : ℝ) * w u * w v * g u * g v := by
        have hsq : ∀ i ∈ ground,
            (∑ u : V, if i ∈ S u then w u * g u else 0) ^ 2 =
            ∑ u : V, ∑ v : V,
              ((if i ∈ S u then (1 : ℝ) else 0) * (if i ∈ S v then 1 else 0)) *
                (w u * w v * g u * g v) := by
          intro i _
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => ?_)
          by_cases hu : i ∈ S u <;> by_cases hv : i ∈ S v <;> simp [hu, hv]; ring
        rw [Finset.sum_congr rfl hsq, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [← Finset.sum_mul, ← hcard_sum u v]
        ring
      have hsym :
          ∑ u : V, ∑ v : V, ((S u ∩ S v).card : ℝ) * w u * w v * (g v) ^ 2 =
          ∑ u : V, ∑ v : V, ((S u ∩ S v).card : ℝ) * w u * w v * (g u) ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
        rw [Finset.inter_comm]
        ring
      have hsplit :
          ∑ u : V, ∑ v : V, ((S u ∩ S v).card : ℝ) * w u * w v * (g u - g v) ^ 2 =
          (∑ u : V, ∑ v : V, ((S u ∩ S v).card : ℝ) * w u * w v * (g u) ^ 2) +
          (∑ u : V, ∑ v : V, ((S u ∩ S v).card : ℝ) * w u * w v * (g v) ^ 2) -
          2 * (∑ u : V, ∑ v : V, ((S u ∩ S v).card : ℝ) * w u * w v * g u * g v) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun v _ => by ring)
      have hdiag :
          ∑ u : V, ∑ v : V, ((S u ∩ S v).card : ℝ) * w u * w v * (g u) ^ 2 =
          ∑ u : V, w u * (g u) ^ 2 * (∑ v : V, ((S v ∩ S u).card : ℝ) * w v) := by
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        rw [Finset.inter_comm]
        ring
      linarith
    have hpsd_nn : 0 ≤ ∑ i ∈ ground, (∑ u : V, if i ∈ S u then w u * g u else 0) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hL :
        ∑ u : V, w u * (g u) ^ 2 * (∑ v : V, ((S v ∩ S u).card : ℝ) * w v) ≤
        L * ∑ u : V, w u * (g u) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun u _ => ?_)
      have hsup : ∑ v : V, ((S v ∩ S u).card : ℝ) * w v ≤ L :=
        Finset.le_sup' (f := fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ) * w u) (Finset.mem_univ u)
      have hnn : 0 ≤ w u * (g u) ^ 2 := by have := hw u; positivity
      nlinarith
    linarith
  -- Canonical bijection from `Fin n` to an `n`-element Finset `τ`.
  let eSet : ∀ (n : ℕ) (τ : Finset V), τ.card = n → Fin n → V := fun n τ hτ j =>
    ((Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hτ : Fintype.card τ = n)).symm j).1
  have heSet_inj : ∀ (n : ℕ) (τ : Finset V) (hτ : τ.card = n), Function.Injective (eSet n τ hτ) := by
    intro n τ hτ i j h
    exact (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hτ : Fintype.card τ = n)).symm.injective
      (Subtype.ext h)
  have heSet_img : ∀ (n : ℕ) (τ : Finset V) (hτ : τ.card = n),
      Finset.univ.image (eSet n τ hτ) = τ := by
    intro n τ hτ
    let eqv := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hτ : Fintype.card τ = n)
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, eSet]
    constructor
    · rintro ⟨j, rfl⟩; exact (eqv.symm j).2
    · intro hx; exact ⟨eqv ⟨x, hx⟩, by simp [eqv]⟩
  let edgeDiffSq : Finset V → V → V → ℝ := fun τ u v =>
    if hτ : τ.card = m then (f.1 (Fin.cons u (eSet m τ hτ)) - f.1 (Fin.cons v (eSet m τ hτ))) ^ 2 else 0
  -- Pointwise `(m + 2)`-face inequality (lines 160-165 of paper.tex):
  have hpointwise : ∀ ρ : Finset V, ρ.card = m + 2 →
      faceSq dfΔ ρ ≤
        (1 / 2 : ℝ) * ∑ u ∈ ρ, ∑ v ∈ ρ,
          if G.Adj u v then edgeDiffSq ((ρ.erase u).erase v) u v else 0 := by
    intro ρ hρ
    have hrhs_nn : ∀ u ∈ ρ, ∀ v ∈ ρ, (0 : ℝ) ≤
        if G.Adj u v then edgeDiffSq ((ρ.erase u).erase v) u v else 0 := by
      intro u _ v _
      split_ifs
      · unfold edgeDiffSq; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
      · exact le_rfl
    have hpair_le : ∀ {u0 v0 : V} (hu0 : u0 ∈ ρ) (hv0 : v0 ∈ ρ) (hadj : G.Adj u0 v0)
        (s : Fin m → V) (hs_inj : Function.Injective s)
        (hs_img : Finset.univ.image s = (ρ.erase u0).erase v0),
        (f.1 (Fin.cons u0 s) - f.1 (Fin.cons v0 s)) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ u ∈ ρ, ∑ v ∈ ρ,
            if G.Adj u v then edgeDiffSq ((ρ.erase u).erase v) u v else 0 := by
      intro u0 v0 hu0 hv0 hadj s hs_inj hs_img
      have hne0 : u0 ≠ v0 := G.ne_of_adj hadj
      have hperm_diff : ∀ (a b : V) (s1 s2 : Fin m → V),
          Function.Injective s1 → Function.Injective s2 →
          Finset.univ.image s1 = Finset.univ.image s2 →
          (f.1 (Fin.cons a s1) - f.1 (Fin.cons b s1)) ^ 2 =
            (f.1 (Fin.cons a s2) - f.1 (Fin.cons b s2)) ^ 2 := by
        intro a b s1 s2 h1 h2 himg
        have hmem : ∀ j, ∃ r, s2 r = s1 j := by
          intro j
          have : s1 j ∈ Finset.univ.image s2 := himg ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          rcases Finset.mem_image.mp this with ⟨r, _, hr⟩
          exact ⟨r, hr⟩
        let g : Fin m → Fin m := fun j => (hmem j).choose
        have hg : ∀ j, s2 (g j) = s1 j := fun j => (hmem j).choose_spec
        have hginj : Function.Injective g := fun i j h => h1 (by rw [← hg i, ← hg j, h])
        let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
        have hs12 : s1 = s2 ∘ σ := by ext j; exact (hg j).symm
        rw [hs12, cons_comp_liftPermSucc, cons_comp_liftPermSucc, alt_perm f, alt_perm f, sign_liftPermSucc]
        have hsign : ((Equiv.Perm.sign σ : ℝ)) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        calc
          ((Equiv.Perm.sign σ : ℝ) * f.1 (Fin.cons a s2) -
            (Equiv.Perm.sign σ : ℝ) * f.1 (Fin.cons b s2)) ^ 2
              = ((Equiv.Perm.sign σ : ℝ)) ^ 2 * (f.1 (Fin.cons a s2) - f.1 (Fin.cons b s2)) ^ 2 := by ring
          _ = (f.1 (Fin.cons a s2) - f.1 (Fin.cons b s2)) ^ 2 := by rw [hsign, one_mul]
      have hterm_eq : ∀ {a b : V} (ha : a ∈ ρ) (hb : b ∈ ρ) (hab : G.Adj a b),
          ((ρ.erase a).erase b = (ρ.erase u0).erase v0) →
          edgeDiffSq ((ρ.erase a).erase b) a b =
          (f.1 (Fin.cons a s) - f.1 (Fin.cons b s)) ^ 2 := by
        intro a b ha hb hab hτ_eq
        have hne : a ≠ b := G.ne_of_adj hab
        have hτ : ((ρ.erase a).erase b).card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hb⟩),
            Finset.card_erase_of_mem ha]; omega
        simp only [edgeDiffSq, hτ, ↓reduceDIte]
        exact hperm_diff a b (eSet m ((ρ.erase a).erase b) hτ) s
          (heSet_inj m _ hτ) hs_inj ((heSet_img m _ hτ).trans (hτ_eq.trans hs_img.symm))
      let F : V → V → ℝ := fun u v =>
        if G.Adj u v then edgeDiffSq ((ρ.erase u).erase v) u v else 0
      have hsum_eq :
          (∑ u ∈ ρ, ∑ v ∈ ρ, if G.Adj u v then edgeDiffSq ((ρ.erase u).erase v) u v else 0) =
          ∑ p ∈ ρ ×ˢ ρ, F p.1 p.2 := (Finset.sum_product (s := ρ) (t := ρ) (f := fun p => F p.1 p.2)).symm
      rw [hsum_eq]
      have hsub2 : ({(u0, v0), (v0, u0)} : Finset (V × V)) ⊆ ρ ×ˢ ρ := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> exact Finset.mem_product.mpr ⟨by assumption, by assumption⟩
      have hF_nn : ∀ p ∈ ρ ×ˢ ρ, 0 ≤ F p.1 p.2 := fun p hp =>
        hrhs_nn p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
      have hle_two := Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun p hp _ => hF_nn p hp)
      have hpair_ne : (u0, v0) ≠ (v0, u0) := fun h => hne0 (congrArg Prod.fst h)
      rw [Finset.sum_pair hpair_ne] at hle_two
      have hF1 : F u0 v0 = (f.1 (Fin.cons u0 s) - f.1 (Fin.cons v0 s)) ^ 2 := by
        simp only [F, hadj, ↓reduceIte]
        exact hterm_eq hu0 hv0 hadj rfl
      have hF2 : F v0 u0 = (f.1 (Fin.cons v0 s) - f.1 (Fin.cons u0 s)) ^ 2 := by
        simp only [F, G.adj_symm hadj, ↓reduceIte]
        exact hterm_eq hv0 hu0 (G.adj_symm hadj) Finset.erase_right_comm
      rw [hF1, hF2] at hle_two
      linarith [show (f.1 (Fin.cons v0 s) - f.1 (Fin.cons u0 s)) ^ 2 =
          (f.1 (Fin.cons u0 s) - f.1 (Fin.cons v0 s)) ^ 2 by ring]
    -- Now split on the three cases for `G[ρ]`!
    by_cases hind : (indepComplex G).mem ρ
    · have h0 : faceSq dfΔ ρ = 0 := by
        let eρ : Fin (m + 2) → V := eSet (m + 2) ρ hρ
        rw [faceSq_eq dfΔ (heSet_inj (m + 2) ρ hρ) (heSet_img (m + 2) ρ hρ)]
        have hdf0 : dfΔ.1 eρ = (coboundary (indepComplex G) (m + 1) f).1 eρ := by
          dsimp only [dfΔ]
          rw [coboundary_apply, coboundary_apply]
          have hmemΔ : (fullSimplex V).mem (Finset.univ.image eρ) := trivial
          have hmemG : (indepComplex G).mem (Finset.univ.image eρ) := by
            rw [heSet_img (m + 2) ρ hρ]; exact hind
          simp only [hmemΔ, hmemG, ↓reduceIte, fΔ]
        rw [hdf0, hfd]
        simp
      rw [h0]
      have hsum_nn : 0 ≤ ∑ u ∈ ρ, ∑ v ∈ ρ,
          if G.Adj u v then edgeDiffSq ((ρ.erase u).erase v) u v else 0 :=
        Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (fun v hv => hrhs_nn u hu v hv))
      linarith
    · have hedge : ∃ u0 ∈ ρ, ∃ v0 ∈ ρ, G.Adj u0 v0 := by
        unfold indepComplex at hind
        dsimp only at hind
        push Not at hind
        exact hind
      rcases hedge with ⟨u0, hu0, v0, hv0, hadj0⟩
      by_cases hone : ∀ u ∈ ρ, ∀ v ∈ ρ, G.Adj u v → (u = u0 ∧ v = v0) ∨ (u = v0 ∧ v = u0)
      · have hne0 : u0 ≠ v0 := G.ne_of_adj hadj0
        let τ := (ρ.erase u0).erase v0
        have hτ : τ.card = m := by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0.symm, hv0⟩),
            Finset.card_erase_of_mem hu0]; omega
        let s : Fin m → V := eSet m τ hτ
        have hs_inj : Function.Injective s := heSet_inj m τ hτ
        have hs_img : Finset.univ.image s = τ := heSet_img m τ hτ
        have hsu0 : ∀ j, s j ≠ u0 := fun j h =>
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hs_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))).1 h
        have hsv0 : ∀ j, s j ≠ v0 := fun j h =>
          (Finset.mem_erase.mp (hs_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).1 h
        let t : Fin (m + 2) → V := Fin.cons u0 (Fin.cons v0 s)
        have ht_inj : Function.Injective t := by
          intro i j hij
          cases i using Fin.cases with
          | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' =>
              cases j' using Fin.cases with
              | zero => exact (hne0 hij).elim
              | succ r => exact (hsu0 r hij.symm).elim
          | succ i' =>
            cases i' using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => exact (hne0 hij.symm).elim
              | succ j' =>
                cases j' using Fin.cases with
                | zero => rfl
                | succ r => exact (hsv0 r hij.symm).elim
            | succ r1 =>
              cases j using Fin.cases with
              | zero => exact (hsu0 r1 hij).elim
              | succ j' =>
                cases j' using Fin.cases with
                | zero => exact (hsv0 r1 hij).elim
                | succ r2 => exact congrArg (Fin.succ ∘ Fin.succ) (hs_inj hij)
        have ht_img : Finset.univ.image t = ρ := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.cases hu0 (fun j => Fin.cases hv0 (fun r => ?_) j) i
            exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
              (hs_img ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
          · intro hx
            by_cases hxu : x = u0
            · exact ⟨0, hxu.symm⟩
            · by_cases hxv : x = v0
              · exact ⟨1, hxv.symm⟩
              · have hxτ : x ∈ τ := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
                rcases Finset.mem_image.mp (hs_img.symm ▸ hxτ) with ⟨r, _, hr⟩
                exact ⟨r.succ.succ, hr⟩
        rw [faceSq_eq dfΔ ht_inj ht_img]
        have hdf_val : dfΔ.1 t = f.1 (Fin.cons v0 s) - f.1 (Fin.cons u0 s) := by
          dsimp only [dfΔ]
          rw [coboundary_apply]
          have hmemΔ : (fullSimplex V).mem (Finset.univ.image t) := trivial
          simp only [hmemΔ, ↓reduceIte, rawCoboundary, fΔ]
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          have h0 : t ∘ Fin.succAbove (0 : Fin (m + 2)) = Fin.cons v0 s := by
            ext i; simp [t, Fin.succAbove_zero]
          have h1 : t ∘ Fin.succAbove (Fin.succ (0 : Fin (m + 1))) = Fin.cons u0 s := by
            ext i
            refine Fin.cases ?_ ?_ i
            · simp [t, Fin.succAbove]
            · intro j; simp [t, Fin.succAbove, Fin.lt_def]
          have hrest : ∀ j : Fin m,
              f.1 (t ∘ Fin.succAbove j.succ.succ) = 0 := by
            intro j
            apply alt_support f
            intro hind_sub
            let hidx1 : Fin (m + 1) := ⟨1, by have := j.2; omega⟩
            have hv0_eq : (t ∘ Fin.succAbove j.succ.succ) hidx1 = v0 := by
              have hlt : hidx1.castSucc < j.succ.succ := by
                rw [Fin.lt_def]; change 1 < j.1 + 2; omega
              have hval : j.succ.succ.succAbove hidx1 = Fin.succ (0 : Fin (m + 1)) := by
                rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
                ext; rfl
              change t (j.succ.succ.succAbove hidx1) = v0
              rw [hval]; rfl
            exact hind_sub u0 (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by
              simp [t, Fin.succAbove_ne_zero_zero]⟩)
              v0 (Finset.mem_image.mpr ⟨hidx1, Finset.mem_univ _, hv0_eq⟩) hadj0
          rw [h0, h1]
          simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, hrest, mul_zero,
            Finset.sum_const_zero, add_zero]
          ring
        rw [hdf_val]
        have hsq_eq : (f.1 (Fin.cons v0 s) - f.1 (Fin.cons u0 s)) ^ 2 =
            (f.1 (Fin.cons u0 s) - f.1 (Fin.cons v0 s)) ^ 2 := by ring
        rw [hsq_eq]
        exact hpair_le hu0 hv0 hadj0 s hs_inj hs_img
      · by_cases hcov : ∃ u1 ∈ ρ, (indepComplex G).mem (ρ.erase u1)
        · rcases hcov with ⟨u1, hu1, hind_er⟩
          have hall_inc : ∀ u ∈ ρ, ∀ v ∈ ρ, G.Adj u v → u = u1 ∨ v = u1 := by
            intro u hu v hv hadj
            by_contra hneither
            push Not at hneither
            exact hind_er u (Finset.mem_erase.mpr ⟨hneither.1, hu⟩)
              v (Finset.mem_erase.mpr ⟨hneither.2, hv⟩) hadj
          push Not at hone
          rcases hone with ⟨a, ha, b, hb, hab, hne_e⟩
          have h1_u1 : u0 = u1 ∨ v0 = u1 := hall_inc u0 hu0 v0 hv0 hadj0
          have h2_u1 : a = u1 ∨ b = u1 := hall_inc a ha b hb hab
          have htwo_nbrs : ∃ v1 ∈ ρ, ∃ v2 ∈ ρ, v1 ≠ v2 ∧ G.Adj u1 v1 ∧ G.Adj u1 v2 := by
            rcases h1_u1 with rfl | rfl <;> rcases h2_u1 with rfl | rfl
            · exact ⟨v0, hv0, b, hb, fun h => hne_e.1 rfl h.symm, hadj0, hab⟩
            · exact ⟨v0, hv0, a, ha, fun h => hne_e.2 h.symm rfl, hadj0, G.adj_symm hab⟩
            · exact ⟨u0, hu0, b, hb, fun h => hne_e.2 rfl h.symm, G.adj_symm hadj0, hab⟩
            · exact ⟨u0, hu0, a, ha, fun h => hne_e.1 h.symm rfl, G.adj_symm hadj0, G.adj_symm hab⟩
          rcases htwo_nbrs with ⟨v1, hv1, v2, hv2, hv12, hadj1, hadj2⟩
          have hne_u1v1 : u1 ≠ v1 := G.ne_of_adj hadj1
          have hne_u1v2 : u1 ≠ v2 := G.ne_of_adj hadj2
          let τ := (ρ.erase u1).erase v1
          have hτ : τ.card = m := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne_u1v1.symm, hv1⟩),
              Finset.card_erase_of_mem hu1]; omega
          let s : Fin m → V := eSet m τ hτ
          have hs_inj : Function.Injective s := heSet_inj m τ hτ
          have hs_img : Finset.univ.image s = τ := heSet_img m τ hτ
          have hsu1 : ∀ j, s j ≠ u1 := fun j h =>
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hs_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))).1 h
          have hsv1 : ∀ j, s j ≠ v1 := fun j h =>
            (Finset.mem_erase.mp (hs_img ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)).1 h
          let t : Fin (m + 2) → V := Fin.cons u1 (Fin.cons v1 s)
          have ht_inj : Function.Injective t := by
            intro i j hij
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => rfl
              | succ j' =>
                cases j' using Fin.cases with
                | zero => exact (hne_u1v1 hij).elim
                | succ r => exact (hsu1 r hij.symm).elim
            | succ i' =>
              cases i' using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => exact (hne_u1v1 hij.symm).elim
                | succ j' =>
                  cases j' using Fin.cases with
                  | zero => rfl
                  | succ r => exact (hsv1 r hij.symm).elim
              | succ r1 =>
                cases j using Fin.cases with
                | zero => exact (hsu1 r1 hij).elim
                | succ j' =>
                  cases j' using Fin.cases with
                  | zero => exact (hsv1 r1 hij).elim
                  | succ r2 => exact congrArg (Fin.succ ∘ Fin.succ) (hs_inj hij)
          have ht_img : Finset.univ.image t = ρ := by
            ext x
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨i, rfl⟩
              refine Fin.cases hu1 (fun j => Fin.cases hv1 (fun r => ?_) j) i
              exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase
                (hs_img ▸ Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩))
            · intro hx
              by_cases hxu : x = u1
              · exact ⟨0, hxu.symm⟩
              · by_cases hxv : x = v1
                · exact ⟨1, hxv.symm⟩
                · have hxτ : x ∈ τ := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
                  rcases Finset.mem_image.mp (hs_img.symm ▸ hxτ) with ⟨r, _, hr⟩
                  exact ⟨r.succ.succ, hr⟩
          rw [faceSq_eq dfΔ ht_inj ht_img]
          have hv2_in_τ : v2 ∈ τ := Finset.mem_erase.mpr ⟨hv12.symm, Finset.mem_erase.mpr ⟨hne_u1v2.symm, hv2⟩⟩
          have hdf_val : dfΔ.1 t = f.1 (Fin.cons v1 s) := by
            dsimp only [dfΔ]
            rw [coboundary_apply]
            have hmemΔ : (fullSimplex V).mem (Finset.univ.image t) := trivial
            simp only [hmemΔ, ↓reduceIte, rawCoboundary, fΔ]
            rw [Fin.sum_univ_succ]
            have h0 : t ∘ Fin.succAbove (0 : Fin (m + 2)) = Fin.cons v1 s := by
              ext i; simp [t, Fin.succAbove_zero]
            have hrest : ∀ j : Fin (m + 1), f.1 (t ∘ Fin.succAbove j.succ) = 0 := by
              intro j
              apply alt_support f
              intro hind_sub
              have hu1_in : u1 ∈ Finset.univ.image (t ∘ Fin.succAbove j.succ) :=
                Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp [t, Fin.succAbove_ne_zero_zero]⟩
              by_cases hj0 : j = 0
              · subst hj0
                rcases Finset.mem_image.mp (hs_img.symm ▸ hv2_in_τ) with ⟨r, _, hr⟩
                have hv2_in : v2 ∈ Finset.univ.image (t ∘ Fin.succAbove (1 : Fin (m + 2))) :=
                  Finset.mem_image.mpr ⟨r.succ, Finset.mem_univ _, by
                    simp [t, Fin.succAbove, Fin.lt_def, hr]⟩
                exact hind_sub u1 hu1_in v2 hv2_in hadj2
              · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
                let hidx1 : Fin (m + 1) := ⟨1, by have := j.2; omega⟩
                have hv1_eq : (t ∘ Fin.succAbove j.succ) hidx1 = v1 := by
                  have hlt : hidx1.castSucc < j.succ := by
                    rw [Fin.lt_def]; change 1 < j.1 + 1; omega
                  have hval : j.succ.succAbove hidx1 = Fin.succ (0 : Fin (m + 1)) := by
                    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
                    ext; rfl
                  change t (j.succ.succAbove hidx1) = v1
                  rw [hval]; rfl
                have hv1_in : v1 ∈ Finset.univ.image (t ∘ Fin.succAbove j.succ) :=
                  Finset.mem_image.mpr ⟨hidx1, Finset.mem_univ _, hv1_eq⟩
                exact hind_sub u1 hu1_in v1 hv1_in hadj1
            rw [h0]
            simp [hrest]
          have hgu1_zero : f.1 (Fin.cons u1 s) = 0 := by
            apply alt_support f
            intro hind_u1
            rcases Finset.mem_image.mp (hs_img.symm ▸ hv2_in_τ) with ⟨r, _, hr⟩
            exact hind_u1 u1 (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
              v2 (Finset.mem_image.mpr ⟨r.succ, Finset.mem_univ _, by simpa using hr⟩) hadj2
          rw [hdf_val]
          have hrew : (f.1 (Fin.cons v1 s)) ^ 2 = (f.1 (Fin.cons u1 s) - f.1 (Fin.cons v1 s)) ^ 2 := by
            rw [hgu1_zero]; ring
          rw [hrew]
          exact hpair_le hu1 hv1 hadj1 s hs_inj hs_img
        · push Not at hcov
          have h0 : faceSq dfΔ ρ = 0 := by
            let eρ : Fin (m + 2) → V := eSet (m + 2) ρ hρ
            have heρ_inj : Function.Injective eρ := heSet_inj (m + 2) ρ hρ
            have heρ_img : Finset.univ.image eρ = ρ := heSet_img (m + 2) ρ hρ
            rw [faceSq_eq dfΔ heρ_inj heρ_img]
            have hdf0 : dfΔ.1 eρ = 0 := by
              dsimp only [dfΔ]
              rw [coboundary_apply]
              have hmemΔ : (fullSimplex V).mem (Finset.univ.image eρ) := trivial
              simp only [hmemΔ, ↓reduceIte, rawCoboundary, fΔ]
              refine Finset.sum_eq_zero (fun i _ => ?_)
              have himg_er : Finset.univ.image (eρ ∘ Fin.succAbove i) = ρ.erase (eρ i) := by
                ext x
                simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
                  Finset.mem_erase]
                constructor
                · rintro ⟨j, rfl⟩
                  exact ⟨fun h => Fin.succAbove_ne i j (heρ_inj h),
                    heρ_img ▸ Finset.mem_image.mpr ⟨Fin.succAbove i j, Finset.mem_univ _, rfl⟩⟩
                · rintro ⟨hne, hx⟩
                  rcases Finset.mem_image.mp (heρ_img.symm ▸ hx) with ⟨a, _, rfl⟩
                  have hai : a ≠ i := fun h => hne (congrArg eρ h)
                  rcases Fin.exists_succAbove_eq hai with ⟨j, rfl⟩
                  exact ⟨j, rfl⟩
              have hnot_ind : ¬ (indepComplex G).mem (Finset.univ.image (eρ ∘ Fin.succAbove i)) := by
                rw [himg_er]
                exact hcov (eρ i) (heρ_img ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
              rw [alt_support f hnot_ind, mul_zero]
            rw [hdf0]; ring
          rw [h0]
          have hsum_nn : 0 ≤ ∑ u ∈ ρ, ∑ v ∈ ρ,
              if G.Adj u v then edgeDiffSq ((ρ.erase u).erase v) u v else 0 :=
            Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (fun v hv => hrhs_nn u hu v hv))
          linarith
  -- Sum `hpointwise` over all `ρ` of cardinality `m + 2`, weighted by `w(ρ)`:
  have hsum_finset :
      ∑ ρ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m + 2),
        (∏ x ∈ ρ, w x) * faceSq dfΔ ρ ≤
      (1 / 2 : ℝ) * ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m),
        (∏ x ∈ τ, w x) *
          ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * edgeDiffSq τ u v else 0 := by
    have h1 :
        ∑ ρ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m + 2),
          (∏ x ∈ ρ, w x) * faceSq dfΔ ρ ≤
        (1 / 2 : ℝ) * ∑ ρ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m + 2),
          ∑ u : V, ∑ v : V,
            if G.Adj u v ∧ u ∈ ρ ∧ v ∈ ρ then
              (∏ x ∈ (ρ.erase u).erase v, w x) * w u * w v * edgeDiffSq ((ρ.erase u).erase v) u v
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun ρ hρ => ?_)
      have hρ_card : ρ.card = m + 2 := (Finset.mem_filter.mp hρ).2
      have hwρ_nn : 0 ≤ ∏ x ∈ ρ, w x := Finset.prod_nonneg (fun x _ => le_of_lt (hw x))
      have hpt := mul_le_mul_of_nonneg_left (hpointwise ρ hρ_card) hwρ_nn
      refine le_trans hpt ?_
      have hrew :
          (∏ x ∈ ρ, w x) * ((1 / 2 : ℝ) * ∑ u ∈ ρ, ∑ v ∈ ρ,
            if G.Adj u v then edgeDiffSq ((ρ.erase u).erase v) u v else 0) =
          (1 / 2 : ℝ) * ∑ u : V, ∑ v : V,
            if G.Adj u v ∧ u ∈ ρ ∧ v ∈ ρ then
              (∏ x ∈ (ρ.erase u).erase v, w x) * w u * w v * edgeDiffSq ((ρ.erase u).erase v) u v
            else 0 := by
        rw [← mul_assoc, mul_comm (∏ x ∈ ρ, w x) (1 / 2 : ℝ), mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ ρ) (fun u _ hu => by
          refine Finset.sum_eq_zero (fun v _ => by simp [hu]))]
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [Finset.mul_sum]
        rw [← Finset.sum_subset (Finset.subset_univ ρ) (fun v _ hv => by simp [hv])]
        refine Finset.sum_congr rfl (fun v hv => ?_)
        by_cases hadj : G.Adj u v
        · have hne : u ≠ v := G.ne_of_adj hadj
          have hprod_eq : ∏ x ∈ ρ, w x = (∏ x ∈ (ρ.erase u).erase v, w x) * w u * w v := by
            have h1' := Finset.mul_prod_erase ρ w hu
            have h2' := Finset.mul_prod_erase (ρ.erase u) w (Finset.mem_erase.mpr ⟨hne.symm, hv⟩)
            have h12 : ∏ x ∈ ρ, w x = w u * (w v * ∏ x ∈ (ρ.erase u).erase v, w x) := by
              rw [← h1', ← h2']
            linarith
          simp only [hadj, hu, hv, and_self, ↓reduceIte]
          rw [hprod_eq]
        · simp [hadj]
      exact le_of_eq hrew
    refine le_trans h1 ?_
    -- Swap sums so `u, v` are outside `ρ`, reindex `ρ ↦ (ρ.erase u).erase v = τ`, then swap back!
    have hswap1 :
        ∑ ρ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m + 2),
          ∑ u : V, ∑ v : V,
            (if G.Adj u v ∧ u ∈ ρ ∧ v ∈ ρ then
              (∏ x ∈ (ρ.erase u).erase v, w x) * w u * w v * edgeDiffSq ((ρ.erase u).erase v) u v
            else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then
          ∑ ρ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m + 2 ∧ u ∈ s ∧ v ∈ s),
            (∏ x ∈ (ρ.erase u).erase v, w x) * w u * w v * edgeDiffSq ((ρ.erase u).erase v) u v
        else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hadj : G.Adj u v
      · simp only [hadj, true_and, ↓reduceIte]
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun ρ _ => ?_)
        by_cases hc : ρ.card = m + 2 <;> by_cases hmem : u ∈ ρ ∧ v ∈ ρ <;> simp [hc, hmem]
      · simp [hadj]
    have hswap2 :
        ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m),
          (∏ x ∈ τ, w x) *
            ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * edgeDiffSq τ u v else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then
          ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m),
            (∏ x ∈ τ, w x) * w u * w v * edgeDiffSq τ u v
        else 0 := by
      have hpush : ∀ τ : Finset V,
          (∏ x ∈ τ, w x) * ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * edgeDiffSq τ u v else 0) =
          ∑ u : V, ∑ v : V, if G.Adj u v then (∏ x ∈ τ, w x) * w u * w v * edgeDiffSq τ u v else 0 := by
        intro τ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
      simp_rw [hpush]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      by_cases hadj : G.Adj u v <;> simp [hadj]
    rw [hswap1, hswap2]
    have hle_uv : ∀ u v : V,
        (if G.Adj u v then
          ∑ ρ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m + 2 ∧ u ∈ s ∧ v ∈ s),
            (∏ x ∈ (ρ.erase u).erase v, w x) * w u * w v * edgeDiffSq ((ρ.erase u).erase v) u v
        else 0) ≤
        (if G.Adj u v then
          ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m),
            (∏ x ∈ τ, w x) * w u * w v * edgeDiffSq τ u v
        else 0) := by
      intro u v
      split_ifs with hadj
      · have hne : u ≠ v := G.ne_of_adj hadj
        have hbij :
            ∑ ρ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m + 2 ∧ u ∈ s ∧ v ∈ s),
              (∏ x ∈ (ρ.erase u).erase v, w x) * w u * w v * edgeDiffSq ((ρ.erase u).erase v) u v =
            ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m ∧ u ∉ s ∧ v ∉ s),
              (∏ x ∈ τ, w x) * w u * w v * edgeDiffSq τ u v := by
          refine Finset.sum_bij (fun ρ _ => (ρ.erase u).erase v) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro ρ hρ
            rcases (Finset.mem_filter.mp hρ).2 with ⟨hc, hu, hv⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
            · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hv⟩),
                Finset.card_erase_of_mem hu]; omega
            · intro hmem; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hmem)).1 rfl
            · intro hmem; exact (Finset.mem_erase.mp hmem).1 rfl
          · intro ρ1 hρ1 ρ2 hρ2 hEq
            rcases (Finset.mem_filter.mp hρ1).2 with ⟨_, hu1, hv1⟩
            rcases (Finset.mem_filter.mp hρ2).2 with ⟨_, hu2, hv2⟩
            have h1 : insert u (insert v ((ρ1.erase u).erase v)) = ρ1 := by
              rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hv1⟩), Finset.insert_erase hu1]
            have h2 : insert u (insert v ((ρ2.erase u).erase v)) = ρ2 := by
              rw [Finset.insert_erase (Finset.mem_erase.mpr ⟨hne.symm, hv2⟩), Finset.insert_erase hu2]
            rw [← h1, ← h2, hEq]
          · intro τ hτ
            rcases (Finset.mem_filter.mp hτ).2 with ⟨hc, hu, hv⟩
            refine ⟨insert u (insert v τ), ?_, ?_⟩
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem (by simp [hne, hu]),
                  Finset.card_insert_of_notMem hv, hc]
              · exact Finset.mem_insert_self u _
              · exact Finset.mem_insert_of_mem (Finset.mem_insert_self v τ)
            · rw [Finset.erase_insert (by simp [hne, hu]), Finset.erase_insert hv]
        rw [hbij]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro τ hτ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2.1⟩
        · intro τ _ _
          have h1' : 0 ≤ ∏ x ∈ τ, w x := Finset.prod_nonneg (fun x _ => le_of_lt (hw x))
          have h2' : 0 ≤ w u := le_of_lt (hw u)
          have h3' : 0 ≤ w v := le_of_lt (hw v)
          have h4' : 0 ≤ edgeDiffSq τ u v := by
            unfold edgeDiffSq; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
          positivity
      · exact le_rfl
    have htot := Finset.sum_le_sum (s := (Finset.univ : Finset V))
      (fun u _ => Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun v _ => hle_uv u v))
    linarith
  -- Apply `hpsd_edge` to every `τ` with `τ.card = m`:
  have hsum_L :
      (1 / 2 : ℝ) * ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m),
        (∏ x ∈ τ, w x) *
          ∑ u : V, ∑ v : V, (if G.Adj u v then w u * w v * edgeDiffSq τ u v else 0) ≤
      L * ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m),
        (∏ x ∈ τ, w x) *
          (if hτ : τ.card = m then ∑ u : V, w u * (f.1 (Fin.cons u (eSet m τ hτ))) ^ 2 else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum (fun τ hτ_mem => ?_)
    have hτ : τ.card = m := (Finset.mem_filter.mp hτ_mem).2
    have hwτ : 0 ≤ ∏ x ∈ τ, w x := Finset.prod_nonneg (fun x _ => le_of_lt (hw x))
    have hpsd := hpsd_edge (fun u => f.1 (Fin.cons u (eSet m τ hτ)))
    have hEq_e :
        (∑ u : V, ∑ v : V, if G.Adj u v then w u * w v * edgeDiffSq τ u v else 0) =
        ∑ u : V, ∑ v : V, if G.Adj u v then w u * w v *
          (f.1 (Fin.cons u (eSet m τ hτ)) - f.1 (Fin.cons v (eSet m τ hτ))) ^ 2 else 0 := by
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      simp [edgeDiffSq, hτ]
    rw [hEq_e]; simp only [hτ, ↓reduceDIte]
    have := mul_le_mul_of_nonneg_left hpsd hwτ
    linarith
  -- Relate the RHS `∑_{|τ|=m}` back to `wInner w fΔ.1 fΔ.1`:
  have hrhs_wInner :
      (m.factorial : ℝ) *
        ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m),
          (∏ x ∈ τ, w x) *
            (if hτ : τ.card = m then ∑ u : V, w u * (f.1 (Fin.cons u (eSet m τ hτ))) ^ 2 else 0) =
      wInner w fΔ.1 fΔ.1 := by
    -- Express `wInner w fΔ.1 fΔ.1` via `finInsertEquiv 0` as `∑ s : Fin m → V, ...`!
    have hsplit_inner :
        wInner w fΔ.1 fΔ.1 =
        ∑ s : Fin m → V, (∏ j : Fin m, w (s j)) * ∑ u : V, w u * (f.1 (Fin.cons u s)) ^ 2 := by
      unfold wInner
      let e0 : V × (Fin m → V) ≃ (Fin (m + 1) → V) := finInsertEquiv 0
      rw [← Fintype.sum_equiv e0
        (fun p => (∏ i : Fin (m + 1), w (e0 p i)) * fΔ.1 (e0 p) * fΔ.1 (e0 p))
        (fun t => (∏ i : Fin (m + 1), w (t i)) * fΔ.1 t * fΔ.1 t)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have he0 : e0 (u, s) = Fin.cons u s := by
        ext i
        refine Fin.cases ?_ ?_ i
        · exact Fin.insertNth_apply_same (α := fun _ => V) 0 u s
        · intro j
          change Fin.insertNth (α := fun _ => V) 0 u s (Fin.succAbove 0 j) = s j
          exact Fin.insertNth_apply_succAbove (α := fun _ => V) 0 u s j
      rw [he0, Fin.prod_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ, fΔ]
      ring
    rw [hsplit_inner]
    have hfilt :
        ∑ s : Fin m → V, (∏ j : Fin m, w (s j)) * ∑ u : V, w u * (f.1 (Fin.cons u s)) ^ 2 =
        ∑ s ∈ (Finset.univ : Finset (Fin m → V)).filter Function.Injective,
          (∏ j : Fin m, w (s j)) * ∑ u : V, w u * (f.1 (Fin.cons u s)) ^ 2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      split_ifs with hinj
      · rfl
      · symm
        have hsum0 : ∑ u : V, w u * (f.1 (Fin.cons u s)) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun u _ => ?_)
          have hni : ¬ Function.Injective (Fin.cons u s) := fun h => hinj (fun i j hij =>
            Fin.succ_injective _ (h (by simpa using hij)))
          rw [alt_eq_zero_of_not_inj f hni]; ring
        rw [hsum0, mul_zero]
    rw [hfilt]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => Finset.univ.image s)
      (t := (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun τ hτ_mem => ?_)
      have hτ : τ.card = m := (Finset.mem_filter.mp hτ_mem).2
      simp only [hτ, ↓reduceDIte]
      have heτ_img : Finset.univ.image (eSet m τ hτ) = τ := heSet_img m τ hτ
      have hconst : ∀ s ∈ ((Finset.univ : Finset (Fin m → V)).filter Function.Injective).filter
          (fun s => Finset.univ.image s = τ),
          (∏ j : Fin m, w (s j)) * (∑ u : V, w u * (f.1 (Fin.cons u s)) ^ 2) =
          (∏ x ∈ τ, w x) * (∑ u : V, w u * (f.1 (Fin.cons u (eSet m τ hτ))) ^ 2) := by
        intro s hs
        rw [Finset.mem_filter, Finset.mem_filter] at hs
        rcases hs with ⟨⟨_, hinj⟩, himg⟩
        have hprod : ∏ j : Fin m, w (s j) = ∏ x ∈ τ, w x := by
          rw [← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
        rw [hprod]
        congr 1
        refine Finset.sum_congr rfl (fun u _ => ?_)
        congr 1
        have hmem : ∀ j, ∃ r, eSet m τ hτ r = s j := by
          intro j
          have : s j ∈ Finset.univ.image (eSet m τ hτ) :=
            heτ_img.symm ▸ himg ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          rcases Finset.mem_image.mp this with ⟨r, _, hr⟩
          exact ⟨r, hr⟩
        let g : Fin m → Fin m := fun j => (hmem j).choose
        have hg : ∀ j, eSet m τ hτ (g j) = s j := fun j => (hmem j).choose_spec
        have hginj : Function.Injective g := fun i j h => hinj (by rw [← hg i, ← hg j, h])
        let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
        have hs_eq : s = eSet m τ hτ ∘ σ := by ext j; exact (hg j).symm
        rw [hs_eq, cons_comp_liftPermSucc, alt_perm f, sign_liftPermSucc, mul_pow]
        have hsign : ((Equiv.Perm.sign σ : ℝ)) ^ 2 = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hfilt_eq :
          ((Finset.univ : Finset (Fin m → V)).filter Function.Injective).filter
            (fun s => Finset.univ.image s = τ) =
          (Finset.univ : Finset (Fin m → V)).filter
            (fun s => Function.Injective s ∧ Finset.univ.image s = τ) := by
        ext s; simp
      rw [hfilt_eq, card_inj_with_image τ hτ]
    · intro s hs
      rw [Finset.mem_filter] at hs ⊢
      exact ⟨Finset.mem_univ _, by rw [Finset.card_image_of_injective _ hs.2, Finset.card_fin]⟩
  -- Combine everything and cancel `(m + 2) * wInner w fΔ.1 fΔ.1 > 0`!
  have hfact_eq : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    have hnat : (m + 2).factorial = (m + 2) * (m + 1) * m.factorial := by
      simp [Nat.factorial_succ, Nat.mul_assoc]
    exact_mod_cast hnat
  have hcomb :
      ((m + 2 : ℕ) : ℝ) * W0 * wInner w fΔ.1 fΔ.1 ≤
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * L * wInner w fΔ.1 fΔ.1 := by
    rw [← hnorm_eq, wInner_eq_factorial_sum w dfΔ, hfact_eq]
    have hchain := le_trans hsum_finset hsum_L
    have hnn : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hchain hnn
    calc
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) *
          ∑ ρ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m + 2),
            (∏ x ∈ ρ, w x) * faceSq dfΔ ρ
          ≤ ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) *
            (L * ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m),
              (∏ x ∈ τ, w x) *
                (if hτ : τ.card = m then ∑ u : V, w u * (f.1 (Fin.cons u (eSet m τ hτ))) ^ 2 else 0)) := hmul
      _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * L *
            ((m.factorial : ℝ) * ∑ τ ∈ (Finset.univ : Finset (Finset V)).filter (fun s => s.card = m),
              (∏ x ∈ τ, w x) *
                (if hτ : τ.card = m then ∑ u : V, w u * (f.1 (Fin.cons u (eSet m τ hτ))) ^ 2 else 0)) := by ring
      _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * L * wInner w fΔ.1 fΔ.1 := by rw [hrhs_wInner]
  have hf_pos : 0 < wInner w fΔ.1 fΔ.1 := by
    refine lt_of_le_of_ne (wInner_self_nonneg (fun u => le_of_lt (hw u)) fΔ.1) ?_
    intro h0
    have hf0 := (wInner_self_eq_zero_iff hw).mp h0.symm
    exact hf_ne (Subtype.ext hf0)
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have hfac_pos : 0 < ((m + 2 : ℕ) : ℝ) * wInner w fΔ.1 fΔ.1 := mul_pos hm2_pos hf_pos
  have hfinal : W0 * (((m + 2 : ℕ) : ℝ) * wInner w fΔ.1 fΔ.1) ≤
      (((m + 1 : ℕ) : ℝ) * L) * (((m + 2 : ℕ) : ℝ) * wInner w fΔ.1 fΔ.1) := by
    linarith
  exact le_of_mul_le_mul_right hfinal hfac_pos

/-- Extend `hodge_weight_bound` by continuity to all nonnegative weights `w ≥ 0`. -/
lemma hodge_weight_bound_nonneg (G : SimpleGraph V) {ι : Type*} [DecidableEq ι]
    (S : V → Finset ι) (hS : ∀ u v, G.Adj u v → (S u ∩ S v).Nonempty)
    {k : ℕ} (hk : graphEta G = (k : ℕ∞)) [Nonempty V]
    {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) :
    ∑ u : V, w u ≤ (k : ℝ) *
      (Finset.univ.sup' Finset.univ_nonempty
        (fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ) * w u)) := by
  let L : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ) * w u)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ))
  have hC_nn : 0 ≤ C := by
    obtain ⟨v0⟩ := ‹Nonempty V›
    exact le_trans (Finset.sum_nonneg (fun u _ => Nat.cast_nonneg _))
      (Finset.le_sup' (f := fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ)) (Finset.mem_univ v0))
  have h_eps : ∀ ε : ℝ, 0 < ε → ∑ u : V, w u ≤ (k : ℝ) * L + ε * ((k : ℝ) * C) := by
    intro ε hε
    let w' : V → ℝ := fun u => w u + ε
    have hw' : ∀ u, 0 < w' u := fun u => by dsimp only [w']; linarith [hw u]
    have hbd := hodge_weight_bound G S hS hk hw'
    have hsum_le : ∑ u : V, w u ≤ ∑ u : V, w' u :=
      Finset.sum_le_sum (fun u _ => by dsimp only [w']; linarith)
    have hsup_le :
        Finset.univ.sup' Finset.univ_nonempty
          (fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ) * w' u) ≤ L + ε * C := by
      refine Finset.sup'_le _ _ (fun v _ => ?_)
      have hexp : ∑ u : V, ((S u ∩ S v).card : ℝ) * w' u =
          (∑ u : V, ((S u ∩ S v).card : ℝ) * w u) + ε * ∑ u : V, ((S u ∩ S v).card : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => by dsimp only [w']; ring)
      rw [hexp]
      have h1 : ∑ u : V, ((S u ∩ S v).card : ℝ) * w u ≤ L :=
        Finset.le_sup' (f := fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ) * w u) (Finset.mem_univ v)
      have h2 : ∑ u : V, ((S u ∩ S v).card : ℝ) ≤ C :=
        Finset.le_sup' (f := fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ)) (Finset.mem_univ v)
      nlinarith
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmul := mul_le_mul_of_nonneg_left hsup_le hk_nn
    linarith
  by_contra hgt
  push Not at hgt
  set gap : ℝ := (∑ u : V, w u) - (k : ℝ) * L with hgap_def
  have hgap_pos : 0 < gap := by linarith
  have hdenom_pos : 0 < (k : ℝ) * C + 1 := by positivity
  have hε_pos : 0 < gap / (2 * ((k : ℝ) * C + 1)) := by positivity
  have hcontra := h_eps (gap / (2 * ((k : ℝ) * C + 1))) hε_pos
  have hmul_lt : gap / (2 * ((k : ℝ) * C + 1)) * ((k : ℝ) * C) < gap := by
    have h1 : (k : ℝ) * C < (k : ℝ) * C + 1 := by linarith
    have h2 : gap / (2 * ((k : ℝ) * C + 1)) * ((k : ℝ) * C) ≤
        gap / (2 * ((k : ℝ) * C + 1)) * ((k : ℝ) * C + 1) :=
      mul_le_mul_of_nonneg_left (le_of_lt h1) (le_of_lt hε_pos)
    have h3 : gap / (2 * ((k : ℝ) * C + 1)) * ((k : ℝ) * C + 1) = gap / 2 := by
      field_simp [ne_of_gt hdenom_pos]
    linarith
  linarith

/-- Lemma 2.3 (Weighted incidence bound, Aharoni-Berger-Meshulam):
If each vertex `u` has a finite label set `S u` with `S u ∩ S v` nonempty on edges `uv`,
and `η(G) = k < ∞`, then there exist `β u ≥ 0` with `∑ β ≤ k` and
`∑ u, |S u ∩ S v| * β u ≥ 1` for every `v`. -/
theorem weighted_incidence_bound (G : SimpleGraph V) {ι : Type*} [DecidableEq ι]
    (S : V → Finset ι) (hS : ∀ u v, G.Adj u v → (S u ∩ S v).Nonempty)
    {k : ℕ} (hk : graphEta G = (k : ℕ∞)) :
    ∃ β : V → ℝ,
      (∀ u, 0 ≤ β u) ∧
      (∑ u : V, β u ≤ (k : ℝ)) ∧
      (∀ v : V, (1 : ℝ) ≤ ∑ u : V, ((S u ∩ S v).card : ℝ) * β u) := by
  by_cases hE : IsEmpty V
  · refine ⟨fun u => (hE.false u).elim, fun u => (hE.false u).elim, ?_, fun v => (hE.false v).elim⟩
    simp [Finset.univ_eq_empty]
  rw [not_isEmpty_iff] at hE
  have hcont_sum : ∀ (s : Finset V) (F : V → (V → ℝ) → ℝ),
      (∀ i ∈ s, Continuous (F i)) → Continuous (fun β => ∑ i ∈ s, F i β) := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simpa using (continuous_const : Continuous (fun _ : V → ℝ => (0 : ℝ)))
    | @insert a s ha ih =>
      have : (fun β => ∑ i ∈ insert a s, F i β) = fun β => F a β + ∑ i ∈ s, F i β := by
        ext β; exact Finset.sum_insert ha
      rw [this]
      exact (hF a (Finset.mem_insert_self _ _)).add
        (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))
  -- Compact simplex `Δ = { β : V → ℝ | (∀ u, 0 ≤ β u) ∧ ∑ u, β u ≤ k }`.
  let Δ : Set (V → ℝ) := { β | (∀ u, 0 ≤ β u) ∧ ∑ u : V, β u ≤ (k : ℝ) }
  have hΔ_nonempty : Δ.Nonempty := ⟨0, fun _ => le_rfl, by simp⟩
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { β : V → ℝ | ∀ u, 0 ≤ β u } := by
      have : { β : V → ℝ | ∀ u, 0 ≤ β u } = ⋂ u : V, { β : V → ℝ | 0 ≤ β u } := by
        ext β; simp
      rw [this]
      exact isClosed_iInter (fun u => isClosed_le continuous_const (continuous_apply u))
    have h2 : IsClosed { β : V → ℝ | ∑ u : V, β u ≤ (k : ℝ) } :=
      isClosed_le (hcont_sum _ _ (fun u _ => continuous_apply u)) continuous_const
    exact h1.inter h2
  have hΔ_sub : Δ ⊆ Set.pi Set.univ (fun _ : V => Set.Icc (0 : ℝ) (k : ℝ)) := by
    intro β ⟨hnn, hsum⟩ u _
    refine ⟨hnn u, ?_⟩
    exact le_trans (Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ u)) hsum
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi (fun _ : V => isCompact_Icc)).of_isClosed_subset hΔ_closed hΔ_sub
  -- Objective `φ(β) = ∑ v, (max 0 (1 - (D β) v))^2`.
  let D : (V → ℝ) → (V → ℝ) := fun β v => ∑ u : V, ((S u ∩ S v).card : ℝ) * β u
  let φ : (V → ℝ) → ℝ := fun β => ∑ v : V, (max (0 : ℝ) (1 - D β v)) ^ 2
  have hφ_cont : Continuous φ := by
    refine hcont_sum _ _ (fun v _ => ?_)
    refine (Continuous.max continuous_const (continuous_const.sub ?_)).pow 2
    exact hcont_sum _ _ (fun u _ => continuous_const.mul (continuous_apply u))
  obtain ⟨βstar, hβstar_mem, hβstar_min⟩ := hΔ_compact.exists_isMinOn hΔ_nonempty hφ_cont.continuousOn
  by_cases hok : ∀ v : V, (1 : ℝ) ≤ D βstar v
  · exact ⟨βstar, hβstar_mem.1, hβstar_mem.2, hok⟩
  · -- Contradiction via `w v = max 0 (1 - D βstar v)`!
    exfalso
    let x : V → ℝ := D βstar
    let w : V → ℝ := fun v => max 0 (1 - x v)
    have hw_nn : ∀ v, 0 ≤ w v := fun v => le_max_left _ _
    have hgap_pos : 0 < ∑ v : V, w v * (1 - x v) := by
      have hterm : ∀ v : V, w v * (1 - x v) = (w v) ^ 2 := by
        intro v
        dsimp only [w]
        rcases le_total (1 - x v) 0 with hle | hge
        · rw [max_eq_left hle]; ring
        · rw [max_eq_right hge]; ring
      simp_rw [hterm]
      push Not at hok
      rcases hok with ⟨v0, hv0⟩
      have hv0_pos : 0 < (w v0) ^ 2 := by
        have : 0 < w v0 := lt_of_lt_of_le (by linarith) (le_max_right 0 (1 - x v0))
        positivity
      exact lt_of_lt_of_le hv0_pos
        (Finset.single_le_sum (fun v _ => sq_nonneg (w v)) (Finset.mem_univ v0))
    -- First-order optimality: for every `β ∈ Δ`, `∑ v, w v * D β v ≤ ∑ v, w v * x v`!
    have hopt : ∀ β ∈ Δ, ∑ v : V, w v * D β v ≤ ∑ v : V, w v * x v := by
      intro β hβ
      let y : V → ℝ := D β
      -- Elementary quadratic upper bound for `g(t) = (max 0 (a - t * d))^2`:
      have hquad : ∀ (a d t : ℝ), 0 ≤ t →
          (max 0 (a - t * d)) ^ 2 ≤ (max 0 a) ^ 2 - 2 * t * max 0 a * d + t ^ 2 * d ^ 2 := by
        intro a d t ht
        rcases le_total a 0 with ha | ha
        · rw [max_eq_left ha]
          rcases le_total (a - t * d) 0 with h1 | h1
          · rw [max_eq_left h1]; nlinarith
          · rw [max_eq_right h1]
            have hle : a - t * d ≤ -t * d := by linarith
            have hsq : (a - t * d) ^ 2 ≤ (-t * d) ^ 2 := by nlinarith
            linarith
        · rw [max_eq_right ha]
          have hle : (max 0 (a - t * d)) ^ 2 ≤ (a - t * d) ^ 2 := by
            rcases le_total (a - t * d) 0 with h1 | h1
            · rw [max_eq_left h1]; nlinarith
            · rw [max_eq_right h1]
          linarith
      have ht_ineq : ∀ t : ℝ, 0 < t → t ≤ 1 →
          2 * (∑ v : V, w v * (y v - x v)) ≤ t * ∑ v : V, (y v - x v) ^ 2 := by
        intro t ht0 ht1
        let βt : V → ℝ := fun u => (1 - t) * βstar u + t * β u
        have hβt_mem : βt ∈ Δ := by
          refine ⟨fun u => by
            have := hβstar_mem.1 u; have := hβ.1 u; nlinarith, ?_⟩
          have hsum : ∑ u : V, βt u = (1 - t) * ∑ u : V, βstar u + t * ∑ u : V, β u := by
            simp only [βt, Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [hsum]
          have := hβstar_mem.2; have := hβ.2
          nlinarith
        have hmin : φ βstar ≤ φ βt := hβstar_min hβt_mem
        have hDt : ∀ v : V, D βt v = x v + t * (y v - x v) := by
          intro v
          simp only [D, x, y, βt]
          have : ∑ u : V, ((S u ∩ S v).card : ℝ) * ((1 - t) * βstar u + t * β u) =
              (1 - t) * ∑ u : V, ((S u ∩ S v).card : ℝ) * βstar u +
              t * ∑ u : V, ((S u ∩ S v).card : ℝ) * β u := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun u _ => by ring)
          linarith
        have hφ_le : φ βt ≤ φ βstar - 2 * t * (∑ v : V, w v * (y v - x v)) +
            t ^ 2 * (∑ v : V, (y v - x v) ^ 2) := by
          have hsum_le :
              ∑ v : V, (max (0 : ℝ) (1 - D βt v)) ^ 2 ≤
              ∑ v : V, ((w v) ^ 2 - 2 * t * w v * (y v - x v) + t ^ 2 * (y v - x v) ^ 2) := by
            refine Finset.sum_le_sum (fun v _ => ?_)
            rw [hDt v]
            have hrew : 1 - (x v + t * (y v - x v)) = (1 - x v) - t * (y v - x v) := by ring
            rw [hrew]
            exact hquad (1 - x v) (y v - x v) t (le_of_lt ht0)
          have hrhs_eq :
              ∑ v : V, ((w v) ^ 2 - 2 * t * w v * (y v - x v) + t ^ 2 * (y v - x v) ^ 2) =
              φ βstar - 2 * t * (∑ v : V, w v * (y v - x v)) + t ^ 2 * (∑ v : V, (y v - x v) ^ 2) := by
            simp only [φ, w, x, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            congr 1; congr 1
            refine Finset.sum_congr rfl (fun v _ => by ring)
          linarith
        have hcancel : 2 * t * (∑ v : V, w v * (y v - x v)) ≤ t ^ 2 * (∑ v : V, (y v - x v) ^ 2) := by
          linarith
        nlinarith
      by_contra hneg
      push Not at hneg
      set δ : ℝ := ∑ v : V, w v * (y v - x v) with hδ_def
      have hδ_pos : 0 < δ := by
        have : ∑ v : V, w v * (y v - x v) = (∑ v : V, w v * y v) - ∑ v : V, w v * x v := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun v _ => by ring)
        linarith
      set B : ℝ := ∑ v : V, (y v - x v) ^ 2 with hB_def
      have hB_nn : 0 ≤ B := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      let t : ℝ := min 1 (δ / (B + 1))
      have ht_pos : 0 < t := lt_min one_pos (by positivity)
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le2 : t ≤ δ / (B + 1) := min_le_right _ _
      have hcontra := ht_ineq t ht_pos ht_le1
      have hmul : t * B ≤ δ / (B + 1) * B := mul_le_mul_of_nonneg_right ht_le2 hB_nn
      have hlt : δ / (B + 1) * B < δ := by
        have h1 : B < B + 1 := by linarith
        have h2 : δ / (B + 1) * B < δ / (B + 1) * (B + 1) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
        have h3 : δ / (B + 1) * (B + 1) = δ := by field_simp [ne_of_gt (by positivity : (0 : ℝ) < B + 1)]
        linarith
      linarith
    -- Pick `v0` attaining `L = sup_v (Dw)_v` and test `β = k • Pi.single v0 1 ∈ Δ`!
    obtain ⟨v0, _, hv0_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ) * w u)
    let β0 : V → ℝ := fun u => if u = v0 then (k : ℝ) else 0
    have hβ0_mem : β0 ∈ Δ := by
      refine ⟨fun u => by dsimp only [β0]; split_ifs <;> positivity, ?_⟩
      simp [β0]
    have hDβ0 : ∀ v : V, D β0 v = (k : ℝ) * ((S v ∩ S v0).card : ℝ) := by
      intro v
      simp only [D, β0]
      have hrew : ∀ u : V, ((S u ∩ S v).card : ℝ) * (if u = v0 then (k : ℝ) else 0) =
          if u = v0 then (k : ℝ) * ((S v0 ∩ S v).card : ℝ) else 0 := by
        intro u; split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hrew]
      rw [Finset.sum_ite_eq' Finset.univ v0]
      simp [Finset.inter_comm]
    have hopt0 := hopt β0 hβ0_mem
    have hLHS : ∑ v : V, w v * D β0 v =
        (k : ℝ) * Finset.univ.sup' Finset.univ_nonempty
          (fun v : V => ∑ u : V, ((S u ∩ S v).card : ℝ) * w u) := by
      rw [hv0_max, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [hDβ0 v]; ring
    have hwx_lt : ∑ v : V, w v * x v < ∑ v : V, w v := by
      have : (∑ v : V, w v) - ∑ v : V, w v * x v = ∑ v : V, w v * (1 - x v) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun v _ => by ring)
      linarith
    have hbd := hodge_weight_bound_nonneg G S hS hk hw_nn
    linarith

end Lemma23Incidence

end SantaClaus134

end
end
