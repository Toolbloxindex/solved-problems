module

public import Dolega.Partitions
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Data.Fin.SuccPred

@[expose] public section

/-!
# Partition-Chain Complex and Punctured Exactness (Lemma 6 / `lem:punctured`)

This module constructs the augmented poset cochain complex `C^•(D)` for any contravariant
diagram `D` of `S`-modules on a finite poset `P` (with augmentation `topObj`), proves `δ² = 0`,
and proves **Lemma 6 (`lem:punctured`)** of `paper.tex` via the explicit prism homotopy `h` and
cone homotopy `h_σ`.

Shifted degree convention:
- Index `j = 0` corresponds to cohomological degree `-1` (`C^{-1} = D.topObj`).
- Index `j = k + 1` corresponds to cohomological degree `k ≥ 0`
  (`C^k = Π_{c : StrictChainP P k} D.obj (c 0)`).

For `P = ProperSetPart r` (`r ≥ 2`, `d = r - 1`):
- `C^k = 0` (`Subsingleton`) for all `k ≥ d` (shifted index `j > d`).
- Whenever `D : PartDiagram S r` satisfies stratum collapse at some `σ : ProperSetPart r`
  (every restriction `D.obj π → D.obj (π ⊓ σ)` is bijective), `C^•(D)` admits an explicit
  `S`-linear contracting homotopy `H = h + f^* ∘ h_σ ∘ res` satisfying `δ H + H δ = id`, hence
  is exact in every degree.

The same general poset contraction theorem (`poset_contractible_of_retraction`) is also reused
in `Dolega/OddFreeLie.lean` to prove contractibility of the atom-removed partition poset `P'_m`
over `ℤ`.
-/

open scoped BigOperators
open scoped Classical

namespace Dolega

/-! ## Section 1: Strict Chains, Weak Chains, and Simplicial Identities -/

/-- A strict chain `x_0 < x_1 < ⋯ < x_k` in a poset `P`. -/
abbrev StrictChainP (P : Type*) [PartialOrder P] (k : ℕ) :=
  {c : Fin (k + 1) → P // StrictMono c}

/-- A weak (monotone) chain `x_0 ≤ x_1 ≤ ⋯ ≤ x_k` in a poset `P`. -/
abbrev WeakChainP (P : Type*) [PartialOrder P] (k : ℕ) :=
  {c : Fin (k + 1) → P // Monotone c}

/-- Delete the `j`-th vertex from a strict chain `c` of length `k + 1`. -/
def strictFace {P : Type*} [PartialOrder P] {k : ℕ}
    (c : StrictChainP P (k + 1)) (j : Fin (k + 2)) : StrictChainP P k :=
  ⟨c.1 ∘ j.succAbove, c.2.comp (Fin.strictMono_succAbove j)⟩

/-- Delete the `j`-th vertex from a weak chain `w` of length `k + 1`. -/
def weakFace {P : Type*} [PartialOrder P] {k : ℕ}
    (w : WeakChainP P (k + 1)) (j : Fin (k + 2)) : WeakChainP P k :=
  ⟨w.1 ∘ j.succAbove, w.2.comp (Fin.strictMono_succAbove j).monotone⟩

/-- Simplicial identity for `Fin.succAbove`: for `i ≤ j` in `Fin (k + 2)`,
`j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x)`. -/
lemma succAbove_succAbove_eq {k : ℕ} {i j : Fin (k + 2)} (hij : i.1 ≤ j.1) (x : Fin (k + 1)) :
    j.succ.succAbove (i.succAbove x) = i.castSucc.succAbove (j.succAbove x) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp_all <;> omega

lemma strictFace_strictFace {P : Type*} [PartialOrder P] {k : ℕ}
    (c : StrictChainP P (k + 2)) {i j : Fin (k + 2)} (hij : i.1 ≤ j.1) :
    strictFace (strictFace c j.succ) i = strictFace (strictFace c i.castSucc) j := by
  apply Subtype.ext
  funext x
  exact congrArg c.1 (succAbove_succAbove_eq hij x)

/-- Deleting a vertex from a weak chain with a repeated adjacent pair: if `w m = w (m + 1)`,
then deleting `m.castSucc` and deleting `m.succ` yield the identical weak chain. -/
lemma weakFace_eq_of_adj_eq {P : Type*} [PartialOrder P] {k : ℕ}
    (w : WeakChainP P (k + 1)) (m : Fin (k + 1)) (hm : w.1 m.castSucc = w.1 m.succ) :
    weakFace w m.castSucc = weakFace w m.succ := by
  apply Subtype.ext
  funext x
  change w.1 (m.castSucc.succAbove x) = w.1 (m.succ.succAbove x)
  by_cases hx : x.1 < m.1
  · have h1 : m.castSucc.succAbove x = x.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hx])
    have h2 : m.succ.succAbove x = x.castSucc :=
      Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)
    rw [h1, h2]
  · by_cases hxeq : x.1 = m.1
    · have h1 : m.castSucc.succAbove x = m.succ := by
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hxeq])]
        exact Fin.ext (by simp [hxeq])
      have h2 : m.succ.succAbove x = m.castSucc := by
        rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, hxeq])]
        exact Fin.ext (by simp [hxeq])
      rw [h1, h2, hm]
    · have hgt : m.1 < x.1 := by omega
      have h1 : m.castSucc.succAbove x = x.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
      have h2 : m.succ.succAbove x = x.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))
      rw [h1, h2]

lemma strictChain_zero_le_face {P : Type*} [PartialOrder P] {k : ℕ}
    (c : StrictChainP P (k + 1)) (j : Fin (k + 2)) :
    c.1 0 ≤ (strictFace c j).1 0 :=
  c.2.monotone (Fin.zero_le (j.succAbove 0))

lemma weakChain_zero_le_face {P : Type*} [PartialOrder P] {k : ℕ}
    (w : WeakChainP P (k + 1)) (j : Fin (k + 2)) :
    w.1 0 ≤ (weakFace w j).1 0 :=
  w.2 (Fin.zero_le (j.succAbove 0))

/-- If a weak chain is not strictly monotone, it has a repeated adjacent pair `w m = w (m + 1)`. -/
lemma exists_adj_eq_of_not_strictMono {P : Type*} [PartialOrder P] {k : ℕ}
    (w : WeakChainP P (k + 1)) (hnot : ¬ StrictMono w.1) :
    ∃ m : Fin (k + 1), w.1 m.castSucc = w.1 m.succ := by
  by_contra hall
  push Not at hall
  apply hnot
  have hstep : ∀ m : Fin (k + 1), w.1 m.castSucc < w.1 m.succ := fun m =>
    lt_of_le_of_ne (w.2 (Fin.le_def.mpr (by dsimp; omega))) (hall m)
  intro a b hab
  have hnat : ∀ d : ℕ, ∀ (a b : Fin (k + 2)), b.1 = a.1 + d + 1 → w.1 a < w.1 b := by
    intro d
    induction d with
    | zero =>
      intro a b h
      have ha : a.1 < k + 1 := by omega
      have ha' : a = (⟨a.1, ha⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
      have hb' : b = (⟨a.1, ha⟩ : Fin (k + 1)).succ := Fin.ext (by simp; omega)
      rw [ha', hb']
      exact hstep ⟨a.1, ha⟩
    | succ d ih =>
      intro a b h
      have hmid_lt : a.1 + d + 1 < k + 2 := by omega
      let mid : Fin (k + 2) := ⟨a.1 + d + 1, hmid_lt⟩
      have h1 : w.1 a < w.1 mid := ih a mid rfl
      have hmid' : mid.1 < k + 1 := by simp [mid]; omega
      have h2 : w.1 mid < w.1 b := by
        have hm1 : mid = (⟨mid.1, hmid'⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
        have hb1 : b = (⟨mid.1, hmid'⟩ : Fin (k + 1)).succ := Fin.ext (by simp [mid]; omega)
        rw [hm1, hb1]
        exact hstep ⟨mid.1, hmid'⟩
      exact h1.trans h2
  exact hnat (b.1 - a.1 - 1) a b (by have : a.1 < b.1 := hab; omega)

/-! ## Section 2: Contravariant Poset Diagrams and Augmented Cochain Complex -/

/-- A contravariant diagram of `S`-modules on a poset `P` equipped with an augmentation `topObj`. -/
structure PosetDiagram.{u₁, u₃} (S : Type u₁) [CommRing S] (P : Type) [PartialOrder P] where
  topObj : Type u₃
  [topAG : AddCommGroup topObj]
  [topMod : Module S topObj]
  obj : P → Type u₃
  [objAG : ∀ x, AddCommGroup (obj x)]
  [objMod : ∀ x, Module S (obj x)]
  aug : ∀ x : P, topObj →ₗ[S] obj x
  map : ∀ {y x : P}, x ≤ y → obj y →ₗ[S] obj x
  map_id : ∀ x, map (le_refl x) = LinearMap.id
  map_comp : ∀ {x y z : P} (h1 : x ≤ y) (h2 : y ≤ z),
    (map h1).comp (map h2) = map (h1.trans h2)
  map_aug : ∀ {x y : P} (h : x ≤ y), (map h).comp (aug y) = aug x

attribute [instance] PosetDiagram.topAG PosetDiagram.topMod PosetDiagram.objAG PosetDiagram.objMod

/-- A contravariant diagram of `S`-modules on the full set-partition lattice `SetPart r`. -/
structure PartDiagram (S : Type*) [CommRing S] (r : ℕ) where
  obj : SetPart r → Type*
  [objAG : ∀ π, AddCommGroup (obj π)]
  [objMod : ∀ π, Module S (obj π)]
  map : ∀ {τ π : SetPart r}, π ≤ τ → obj τ →ₗ[S] obj π
  map_id : ∀ π, map (le_refl π) = LinearMap.id
  map_comp : ∀ {ρ π τ : SetPart r} (h1 : ρ ≤ π) (h2 : π ≤ τ),
    (map h1).comp (map h2) = map (h1.trans h2)

attribute [instance] PartDiagram.objAG PartDiagram.objMod

/-- View a `PartDiagram S r` as an augmented `PosetDiagram S (ProperSetPart r)` with
`topObj = D.obj ⊤`. -/
def PartDiagram.toPosetDiagram {S : Type*} [CommRing S] {r : ℕ}
    (D : PartDiagram S r) : PosetDiagram S (ProperSetPart r) where
  topObj := D.obj ⊤
  obj π := D.obj π.1
  aug _ := D.map le_top
  map h := D.map h
  map_id π := D.map_id π.1
  map_comp h1 h2 := D.map_comp h1 h2
  map_aug h := D.map_comp h le_top

/-- The constant diagram with value `S` on every element of `P` and on the augmentation. -/
def constPosetDiagram (S : Type*) [CommRing S] (P : Type) [PartialOrder P] :
    PosetDiagram S P where
  topObj := S
  obj _ := S
  aug _ := LinearMap.id
  map _ := LinearMap.id
  map_id _ := rfl
  map_comp _ _ := rfl
  map_aug _ := rfl

/-- Restrict a `PosetDiagram S P` to the lower interval `Q_σ = {x : P // x ≤ σ}` with
augmentation `D.obj σ`. -/
def PosetDiagram.restrictLower {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    (D : PosetDiagram S P) (σ : P) : PosetDiagram S {x : P // x ≤ σ} where
  topObj := D.obj σ
  obj x := D.obj x.1
  aug x := D.map x.2
  map h := D.map h
  map_id x := D.map_id x.1
  map_comp h1 h2 := D.map_comp h1 h2
  map_aug h := D.map_comp h _

/-- Shifted cochain spaces of `D : PosetDiagram S P`:
- `cochainSpace D 0 = D.topObj` (cohomological degree `-1`),
- `cochainSpace D (k + 1) = (c : StrictChainP P k) → D.obj (c.1 0)` (cohomological degree `k`). -/
def PosetDiagram.cochainSpace {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    (D : PosetDiagram S P) : ℕ → Type _
  | 0 => D.topObj
  | k + 1 => (c : StrictChainP P k) → D.obj (c.1 0)

instance instAddCommGroupCochainSpace {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    (D : PosetDiagram S P) : ∀ j, AddCommGroup (D.cochainSpace j)
  | 0 => D.topAG
  | _ + 1 => Pi.addCommGroup

instance instModuleCochainSpace {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    (D : PosetDiagram S P) : ∀ j, Module S (D.cochainSpace j)
  | 0 => D.topMod
  | _ + 1 => Pi.module _ _ _

/-- The coboundary differential `δ_j : C^{j-1}(D) →ₗ[S] C^j(D)` (`eq:chain-diff`). -/
def PosetDiagram.diff {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    (D : PosetDiagram S P) : ∀ j : ℕ, D.cochainSpace j →ₗ[S] D.cochainSpace (j + 1)
  | 0 =>
    { toFun := fun a c => D.aug (c.1 0) a
      map_add' := fun a b => funext fun c => map_add (D.aug (c.1 0)) a b
      map_smul' := fun s a => funext fun c => map_smul (D.aug (c.1 0)) s a }
  | k + 1 =>
    { toFun := fun x c =>
        ∑ j : Fin (k + 2),
          ((-1 : ℤ) ^ j.1) • D.map (strictChain_zero_le_face c j) (x (strictFace c j))
      map_add' := fun x y => funext fun c => by
        change ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) • D.map (strictChain_zero_le_face c j)
            (x (strictFace c j) + y (strictFace c j)) =
          (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) • D.map (strictChain_zero_le_face c j) (x (strictFace c j))) +
          (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) • D.map (strictChain_zero_le_face c j) (y (strictFace c j)))
        simp only [map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun s x => funext fun c => by
        change ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) • D.map (strictChain_zero_le_face c j)
            (s • x (strictFace c j)) =
          s • ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) • D.map (strictChain_zero_le_face c j) (x (strictFace c j))
        simp only [map_smul, smul_comm ((-1 : ℤ) ^ _) s, Finset.smul_sum] }

/-- Helper: integer sign `(-1)^a * (-1)^b = (-1)^(a + b)` for `zsmul`. -/
lemma zsmul_neg_one_pow_mul {M : Type*} [AddCommGroup M] (a b : ℕ) (x : M) :
    ((-1 : ℤ) ^ a) • (((-1 : ℤ) ^ b) • x) = ((-1 : ℤ) ^ (a + b)) • x := by
  rw [smul_smul, ← pow_add]

/-- Helper: `((-1 : ℤ) ^ (n + 1)) • x = - (((-1 : ℤ) ^ n) • x)`. -/
lemma zsmul_neg_one_pow_succ {M : Type*} [AddCommGroup M] (n : ℕ) (x : M) :
    ((-1 : ℤ) ^ (n + 1)) • x = -(((-1 : ℤ) ^ n) • x) := by
  rw [pow_succ, mul_neg_one, neg_smul]

/-- **Cochain complex property `δ² = 0`** in every degree `j : ℕ`. -/
theorem PosetDiagram.diff_comp_diff {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    (D : PosetDiagram S P) (j : ℕ) :
    (D.diff (j + 1)).comp (D.diff j) = 0 := by
  cases j with
  | zero =>
    apply LinearMap.ext; intro a; funext c
    change ∑ j : Fin 2, ((-1 : ℤ) ^ j.1) • D.map (strictChain_zero_le_face c j)
        (D.aug ((strictFace c j).1 0) a) = 0
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_smul]
    have h0 : D.map (strictChain_zero_le_face c 0) (D.aug ((strictFace c 0).1 0) a) =
        D.aug (c.1 0) a := LinearMap.congr_fun (D.map_aug _) a
    have h1 : D.map (strictChain_zero_le_face c 1) (D.aug ((strictFace c 1).1 0) a) =
        D.aug (c.1 0) a := LinearMap.congr_fun (D.map_aug _) a
    rw [h0, h1, add_neg_cancel]
  | succ k =>
    apply LinearMap.ext; intro x; funext c
    change ∑ i : Fin (k + 3), ((-1 : ℤ) ^ i.1) • D.map (strictChain_zero_le_face c i)
        (∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) •
          D.map (strictChain_zero_le_face (strictFace c i) j)
            (x (strictFace (strictFace c i) j))) = 0
    simp only [map_sum, Finset.smul_sum]
    -- Collapse `D.map ∘ D.map = D.map` and combine signs.
    have hterm : ∀ (i : Fin (k + 3)) (j : Fin (k + 2)),
        ((-1 : ℤ) ^ i.1) • D.map (strictChain_zero_le_face c i)
          (((-1 : ℤ) ^ j.1) • D.map (strictChain_zero_le_face (strictFace c i) j)
            (x (strictFace (strictFace c i) j))) =
        ((-1 : ℤ) ^ (i.1 + j.1)) • D.map ((strictChain_zero_le_face c i).trans
            (strictChain_zero_le_face (strictFace c i) j))
          (x (strictFace (strictFace c i) j)) := by
      intro i j
      rw [map_zsmul, zsmul_neg_one_pow_mul]
      congr 1
      exact LinearMap.congr_fun (D.map_comp _ _) _
    simp_rw [hterm]
    -- Combine into a single sum over `Fin (k + 3) × Fin (k + 2)` and split `i ≤ j` vs `j < i`.
    rw [← Fintype.sum_prod_type']
    let F : Fin (k + 3) × Fin (k + 2) → D.obj (c.1 0) := fun p =>
      ((-1 : ℤ) ^ (p.1.1 + p.2.1)) • D.map ((strictChain_zero_le_face c p.1).trans
          (strictChain_zero_le_face (strictFace c p.1) p.2))
        (x (strictFace (strictFace c p.1) p.2))
    change ∑ p : Fin (k + 3) × Fin (k + 2), F p = 0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : Fin (k + 3) × Fin (k + 2) => p.1.1 ≤ p.2.1)]
    have hneg : ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1.1 ≤ p.2.1), F p =
        - ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1.1 ≤ p.2.1), F p := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij
        (fun p hp => (p.2.castSucc, ⟨p.1.1 - 1, by
          have h := (Finset.mem_filter.mp hp).2
          omega⟩)) ?_ ?_ ?_ ?_
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc]
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        have h₁ := (Finset.mem_filter.mp hp₁).2
        have h₂ := (Finset.mem_filter.mp hp₂).2
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp only at hfst hsnd
        have hp2 : p₁.2 = p₂.2 := Fin.ext (by simpa using congrArg Fin.val hfst)
        have hp1 : p₁.1 = p₂.1 := Fin.ext (by have := congrArg Fin.val hsnd; dsimp at this; omega)
        exact Prod.ext hp1 hp2
      · intro q hq
        have h := (Finset.mem_filter.mp hq).2
        have hq1_lt : q.1.1 < k + 2 := by omega
        refine ⟨(q.2.succ, ⟨q.1.1, hq1_lt⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
          omega
        · apply Prod.ext <;> apply Fin.ext <;> simp
      · intro p hp
        have h := (Finset.mem_filter.mp hp).2
        let j' : Fin (k + 2) := ⟨p.1.1 - 1, by omega⟩
        have hp1 : p.1 = j'.succ := Fin.ext (by simp [j']; omega)
        have hij : p.2.1 ≤ j'.1 := by simp [j']; omega
        have hface : strictFace (strictFace c p.1) p.2 =
            strictFace (strictFace c p.2.castSucc) j' := by
          rw [hp1]
          exact strictFace_strictFace c hij
        have hmap_eq : D.map ((strictChain_zero_le_face c p.1).trans
              (strictChain_zero_le_face (strictFace c p.1) p.2))
              (x (strictFace (strictFace c p.1) p.2)) =
            D.map ((strictChain_zero_le_face c p.2.castSucc).trans
              (strictChain_zero_le_face (strictFace c p.2.castSucc) j'))
              (x (strictFace (strictFace c p.2.castSucc) j')) := by
          have htr : ∀ (u v : StrictChainP P k) (hu : c.1 0 ≤ u.1 0) (hv : c.1 0 ≤ v.1 0),
              u = v → D.map hu (x u) = D.map hv (x v) := by
            rintro u _ _ _ rfl; rfl
          exact htr _ _ _ _ hface
        change F p = - F (p.2.castSucc, j')
        simp only [F]
        have hsum : p.1.1 + p.2.1 = (p.2.castSucc.1 + j'.1) + 1 := by
          simp [j']; omega
        rw [hsum, zsmul_neg_one_pow_succ, hmap_eq]
    rw [hneg, add_neg_cancel]

/-! ## Section 3: Zero-Extension to Weak Chains and Weak Differential Identity -/

/-- Zero-extension of a cochain `x : C^k(D)` to weak chains `w : WeakChainP P k`. -/
noncomputable def extVal {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    {D : PosetDiagram S P} {k : ℕ} (x : D.cochainSpace (k + 1)) (w : WeakChainP P k) :
    D.obj (w.1 0) :=
  if hs : StrictMono w.1 then x ⟨w.1, hs⟩ else 0

lemma extVal_of_strictMono {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    {D : PosetDiagram S P} {k : ℕ} (x : D.cochainSpace (k + 1))
    (c : StrictChainP P k) :
    extVal x ⟨c.1, c.2.monotone⟩ = x c := by
  simp [extVal, c.2]

lemma extVal_of_not_strictMono {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    {D : PosetDiagram S P} {k : ℕ} (x : D.cochainSpace (k + 1))
    (w : WeakChainP P k) (h : ¬ StrictMono w.1) :
    extVal x w = 0 := by
  simp [extVal, h]

lemma extVal_add {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    {D : PosetDiagram S P} {k : ℕ} (x y : D.cochainSpace (k + 1)) (w : WeakChainP P k) :
    extVal (x + y) w = extVal x w + extVal y w := by
  simp only [extVal]
  split_ifs
  · rfl
  · simp

lemma extVal_smul {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    {D : PosetDiagram S P} {k : ℕ} (s : S) (x : D.cochainSpace (k + 1)) (w : WeakChainP P k) :
    extVal (s • x) w = s • extVal x w := by
  simp only [extVal]
  split_ifs
  · rfl
  · simp

/-- Key identity: the alternating face sum applied to `extVal x` on ANY weak chain `w`
equals `extVal (D.diff (k + 1) x) w`! -/
lemma weakDelta_eq_extVal_diff {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    {D : PosetDiagram S P} {k : ℕ} (x : D.cochainSpace (k + 1)) (w : WeakChainP P (k + 1)) :
    ∑ j : Fin (k + 2),
      ((-1 : ℤ) ^ j.1) • D.map (weakChain_zero_le_face w j) (extVal x (weakFace w j)) =
    extVal (D.diff (k + 1) x) w := by
  by_cases hs : StrictMono w.1
  · rw [extVal, dite_eq_left hs]
    change ∑ j : Fin (k + 2), _ =
      ∑ j : Fin (k + 2), ((-1 : ℤ) ^ j.1) • D.map _ (x (strictFace ⟨w.1, hs⟩ j))
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfj : StrictMono (weakFace w j).1 := hs.comp (Fin.strictMono_succAbove j)
    simp only [extVal, dite_eq_left hfj]
    rfl
  · rw [extVal_of_not_strictMono _ w hs]
    obtain ⟨m, hm⟩ := exists_adj_eq_of_not_strictMono w hs
    -- Every `j ≠ m.castSucc, m.succ` leaves a weak face with a repeated pair, hence contributes `0`.
    have hzero_other : ∀ j : Fin (k + 2), j ≠ m.castSucc → j ≠ m.succ →
        ((-1 : ℤ) ^ j.1) • D.map (weakChain_zero_le_face w j) (extVal x (weakFace w j)) = 0 := by
      intro j h1 h2
      have hnot_j : ¬ StrictMono (weakFace w j).1 := by
        intro hstrict
        by_cases hlt : j.1 < m.1
        · have ha : j.succAbove ⟨m.1 - 1, by omega⟩ = m.castSucc := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
            exact Fin.ext (by simp; omega)
          have hb : j.succAbove ⟨m.1, by omega⟩ = m.succ := by
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
          have hlt' : (⟨m.1 - 1, by omega⟩ : Fin (k + 1)) < ⟨m.1, by omega⟩ :=
            Fin.lt_def.mpr (by dsimp; omega)
          have := hstrict hlt'
          change w.1 (j.succAbove _) < w.1 (j.succAbove _) at this
          rw [ha, hb, hm] at this
          exact lt_irrefl _ this
        · have hgt : m.1 + 1 < j.1 := by
            have hne1 : j.1 ≠ m.1 := fun he => h1 (Fin.ext he)
            have hne2 : j.1 ≠ m.1 + 1 := fun he => h2 (Fin.ext he)
            omega
          have ha : j.succAbove ⟨m.1, by omega⟩ = m.castSucc := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]
          have hb : j.succAbove ⟨m.1 + 1, by omega⟩ = m.succ := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by dsimp; omega))]
            exact Fin.ext rfl
          have hlt' : (⟨m.1, by omega⟩ : Fin (k + 1)) < ⟨m.1 + 1, by omega⟩ :=
            Fin.lt_def.mpr (by dsimp; omega)
          have := hstrict hlt'
          change w.1 (j.succAbove _) < w.1 (j.succAbove _) at this
          rw [ha, hb, hm] at this
          exact lt_irrefl _ this
      rw [extVal_of_not_strictMono _ _ hnot_j, map_zero, smul_zero]
    -- Isolate the two cancelling terms `j = m.castSucc` and `j = m.succ`.
    have hne : m.castSucc ≠ m.succ := fun h => by
      have := congrArg Fin.val h; simp at this
    rw [← Finset.sum_subset (s₁ := ({m.castSucc, m.succ} : Finset (Fin (k + 2))))
      (Finset.subset_univ _) (fun j _ hj => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hzero_other j hj.1 hj.2)]
    rw [Finset.sum_pair hne]
    have hface_eq : weakFace w m.castSucc = weakFace w m.succ := weakFace_eq_of_adj_eq w m hm
    have hterm_eq : D.map (weakChain_zero_le_face w m.castSucc) (extVal x (weakFace w m.castSucc)) =
        D.map (weakChain_zero_le_face w m.succ) (extVal x (weakFace w m.succ)) := by
      have htr : ∀ (u v : WeakChainP P k) (hu : w.1 0 ≤ u.1 0) (hv : w.1 0 ≤ v.1 0),
          u = v → D.map hu (extVal x u) = D.map hv (extVal x v) := by
        rintro u _ _ _ rfl; rfl
      exact htr _ _ _ _ hface_eq
    rw [Fin.val_castSucc, Fin.val_succ, zsmul_neg_one_pow_succ, hterm_eq, add_neg_cancel]

/-! ## Section 4: Restriction, Pullback, Prism Homotopy, and Cone Homotopy -/

/-- The `t`-th prism weak chain `f c_0 ≤ ⋯ ≤ f c_t ≤ c_t ≤ ⋯ ≤ c_k` (`eq:prism`). -/
@[reducible] def prismChain {P : Type*} [PartialOrder P] {f : P → P} (hf_mono : Monotone f)
    (hf_le : ∀ x, f x ≤ x) {k : ℕ} (c : StrictChainP P k) (t : Fin (k + 1)) :
    WeakChainP P (k + 1) :=
  ⟨fun i : Fin (k + 2) =>
      if h : i.1 ≤ t.1 then f (c.1 ⟨i.1, by omega⟩) else c.1 ⟨i.1 - 1, by omega⟩,
   by
    intro i j hij
    dsimp only
    split_ifs with h1 h2 h2
    · exact hf_mono (c.2.monotone (Fin.le_def.mpr (by dsimp; exact hij)))
    · have hle : (⟨i.1, by omega⟩ : Fin (k + 1)) ≤ ⟨j.1 - 1, by omega⟩ :=
        Fin.le_def.mpr (by dsimp; omega)
      exact (hf_le _).trans (c.2.monotone hle)
    · exfalso; have : i.1 ≤ j.1 := hij; omega
    · exact c.2.monotone (Fin.le_def.mpr (by dsimp; have : i.1 ≤ j.1 := hij; omega))⟩

@[simp] lemma prismChain_zero {P : Type*} [PartialOrder P] {f : P → P} (hf_mono : Monotone f)
    (hf_le : ∀ x, f x ≤ x) {k : ℕ} (c : StrictChainP P k) (t : Fin (k + 1)) :
    (prismChain hf_mono hf_le c t).1 0 = f (c.1 0) := by
  simp

/-- **General poset contraction theorem via prism and cone homotopies**:
Given a poset diagram `D : PosetDiagram S P`, an element `σ : P`, and a monotone retraction
`f : P → P` satisfying `f x ≤ x`, `f x ≤ σ`, `x ≤ σ → f x = x`, such that
`D.map (hf_le x)` is bijective for every `x : P` and `D.aug σ` is bijective,
there exists an explicit `S`-linear contracting homotopy `H : ∀ j, C^{j+1}(D) →ₗ[S] C^j(D)`
such that:
1. `(H 0).comp (D.diff 0) = LinearMap.id`, and
2. `(D.diff j).comp (H j) + (H (j + 1)).comp (D.diff (j + 1)) = LinearMap.id` for every `j : ℕ`. -/
theorem poset_contractible_of_retraction {S : Type*} [CommRing S] {P : Type} [PartialOrder P]
    (D : PosetDiagram S P) (σ : P) (f : P → P)
    (hf_mono : Monotone f) (hf_le : ∀ x, f x ≤ x) (hf_top : ∀ x, f x ≤ σ)
    (_hf_id : ∀ x, x ≤ σ → f x = x)
    (hbij : ∀ x : P, Function.Bijective (D.map (hf_le x)))
    (haug_bij : Function.Bijective (D.aug σ)) :
    ∃ H : ∀ j : ℕ, D.cochainSpace (j + 1) →ₗ[S] D.cochainSpace j,
      (H 0).comp (D.diff 0) = LinearMap.id ∧
      ∀ j : ℕ, (D.diff j).comp (H j) + (H (j + 1)).comp (D.diff (j + 1)) = LinearMap.id := by
  let Qσ := {x : P // x ≤ σ}
  let Dσ : PosetDiagram S Qσ := D.restrictLower σ
  let iso : ∀ x : P, D.obj x ≃ₗ[S] D.obj (f x) := fun x =>
    LinearEquiv.ofBijective (D.map (hf_le x)) (hbij x)
  let isoTop : D.topObj ≃ₗ[S] D.obj σ := LinearEquiv.ofBijective (D.aug σ) haug_bij
  -- Naturality of `iso`: `iso x ∘ D.map h = D.map (hf_mono h) ∘ iso y`,
  -- i.e. `D.map h ∘ (iso y).symm = (iso x).symm ∘ D.map (hf_mono h)`.
  have hiso_nat : ∀ {x y : P} (h : x ≤ y) (v : D.obj (f y)),
      D.map h ((iso y).symm v) = (iso x).symm (D.map (hf_mono h) v) := by
    intro x y h v
    apply (iso x).injective
    rw [(iso x).apply_symm_apply]
    change D.map (hf_le x) (D.map h ((iso y).symm v)) = D.map (hf_mono h) v
    rw [← LinearMap.comp_apply, D.map_comp]
    have hcomp : D.map ((hf_le x).trans h) = (D.map (hf_mono h)).comp (D.map (hf_le y)) :=
      (D.map_comp (hf_mono h) (hf_le y)).symm
    rw [hcomp, LinearMap.comp_apply]
    exact congrArg (D.map (hf_mono h)) ((iso y).apply_symm_apply v)
  have hiso_self : ∀ (x : P) (hx : f x = x) (v : D.obj (f x)),
      (iso x).symm v = cast (congrArg D.obj hx) v := by
    intro x hx v
    apply (iso x).injective
    rw [(iso x).apply_symm_apply]
    symm
    change D.map (hf_le x) (cast (congrArg D.obj hx) v) = v
    revert v
    have htr : ∀ (y : P) (hy : y = x) (hle : y ≤ x) (v : D.obj y),
        D.map hle (cast (congrArg D.obj hy) v) = v := by
      rintro y rfl hle v
      simp [D.map_id]
    exact htr (f x) hx (hf_le x)
  have hisoTop_aug : ∀ x : P, (D.map (hf_top x)).comp isoTop.toLinearMap =
      (iso x).toLinearMap.comp (D.aug x) := by
    intro x
    change (D.map (hf_top x)).comp (D.aug σ) = (D.map (hf_le x)).comp (D.aug x)
    rw [D.map_aug, D.map_aug]
  -- 1. Restriction `res : C^•(D) → C^•(Dσ)`.
  let res : ∀ j : ℕ, D.cochainSpace j →ₗ[S] Dσ.cochainSpace j
    | 0 => isoTop.toLinearMap
    | k + 1 =>
      { toFun := fun x c => x ⟨fun i => (c.1 i).1, fun _ _ hab => c.2 hab⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  -- 2. Pullback `pull : C^•(Dσ) → C^•(D)` (`f^*`).
  let fChain : ∀ {k : ℕ}, StrictChainP P k → WeakChainP Qσ k := fun c =>
    ⟨fun i => ⟨f (c.1 i), hf_top (c.1 i)⟩, fun _ _ hab => hf_mono (c.2.monotone hab)⟩
  let pull : ∀ j : ℕ, Dσ.cochainSpace j →ₗ[S] D.cochainSpace j
    | 0 => isoTop.symm.toLinearMap
    | k + 1 =>
      { toFun := fun b c => (iso (c.1 0)).symm (extVal (D := Dσ) b (fChain c))
        map_add' := fun b₁ b₂ => funext fun c => by
          change (iso (c.1 0)).symm (extVal (D := Dσ) (b₁ + b₂) (fChain c)) =
            (iso (c.1 0)).symm (extVal (D := Dσ) b₁ (fChain c)) +
            (iso (c.1 0)).symm (extVal (D := Dσ) b₂ (fChain c))
          have hadd : (extVal (D := Dσ) (b₁ + b₂) (fChain c) : D.obj (f (c.1 0))) =
              extVal (D := Dσ) b₁ (fChain c) + extVal (D := Dσ) b₂ (fChain c) :=
            extVal_add b₁ b₂ (fChain c)
          rw [hadd]
          exact (iso (c.1 0)).symm.map_add (extVal (D := Dσ) b₁ (fChain c)) (extVal (D := Dσ) b₂ (fChain c))
        map_smul' := fun s b => funext fun c => by
          change (iso (c.1 0)).symm (extVal (D := Dσ) (s • b) (fChain c)) =
            s • (iso (c.1 0)).symm (extVal (D := Dσ) b (fChain c))
          have hsmul : (extVal (D := Dσ) (s • b) (fChain c) : D.obj (f (c.1 0))) =
              s • extVal (D := Dσ) b (fChain c) :=
            extVal_smul s b (fChain c)
          rw [hsmul]
          exact (iso (c.1 0)).symm.map_smul s (extVal (D := Dσ) b (fChain c)) }
  -- Verify `res` and `pull` commute with `diff`.
  have hres_diff : ∀ j : ℕ, (Dσ.diff j).comp (res j) = (res (j + 1)).comp (D.diff j) := by
    intro j
    cases j with
    | zero =>
      apply LinearMap.ext; intro a; funext c
      exact LinearMap.congr_fun (D.map_aug (c.1 0).2) a
    | succ k =>
      apply LinearMap.ext; intro x; funext c
      rfl
  have hpull_diff : ∀ j : ℕ, (D.diff j).comp (pull j) = (pull (j + 1)).comp (Dσ.diff j) := by
    intro j
    cases j with
    | zero =>
      apply LinearMap.ext; intro a; funext c
      let a' : D.obj σ := a
      change D.aug (c.1 0) (isoTop.symm a') =
        (iso (c.1 0)).symm (extVal (D := Dσ) (Dσ.diff 0 a) (fChain c))
      have hst : StrictMono (fChain c).1 := fun i j hij =>
        absurd hij (by fin_cases i; fin_cases j; simp)
      rw [extVal, dite_eq_left hst]
      apply (iso (c.1 0)).injective
      rw [show (iso (c.1 0)) ((iso (c.1 0)).symm (Dσ.diff 0 a ⟨(fChain c).1, hst⟩)) =
          Dσ.diff 0 a ⟨(fChain c).1, hst⟩ from (iso (c.1 0)).apply_symm_apply _]
      change ((iso (c.1 0)).toLinearMap.comp (D.aug (c.1 0))) (isoTop.symm a') = D.map (hf_top (c.1 0)) a'
      rw [← hisoTop_aug]
      simp
    | succ k =>
      apply LinearMap.ext; intro b; funext c
      change ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
          D.map (strictChain_zero_le_face c i)
            ((iso ((strictFace c i).1 0)).symm (extVal (D := Dσ) b (fChain (strictFace c i)))) =
        (iso (c.1 0)).symm (extVal (D := Dσ) (Dσ.diff (k + 1) b) (fChain c))
      have hwd : (extVal (D := Dσ) (Dσ.diff (k + 1) b) (fChain c) : D.obj (f (c.1 0))) =
          ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
            D.map (hf_mono (strictChain_zero_le_face c i))
              (extVal (D := Dσ) b (fChain (strictFace c i))) :=
        (weakDelta_eq_extVal_diff (D := Dσ) b (fChain c)).symm
      rw [hwd, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul]
      congr 1
      exact hiso_nat (strictChain_zero_le_face c i) (extVal (D := Dσ) b (fChain (strictFace c i)))
  -- 3. Prism homotopy `prism : C^{j+1}(D) → C^j(D)` (`h`).
  let prism : ∀ j : ℕ, D.cochainSpace (j + 1) →ₗ[S] D.cochainSpace j
    | 0 => 0
    | k + 1 =>
      { toFun := fun x c =>
          ∑ t : Fin (k + 1), ((-1 : ℤ) ^ t.1) •
            (iso (c.1 0)).symm (extVal (D := D) x (prismChain hf_mono hf_le c t))
        map_add' := fun x y => funext fun c => by
          change ∑ t : Fin (k + 1), ((-1 : ℤ) ^ t.1) •
              (iso (c.1 0)).symm (extVal (D := D) (x + y) (prismChain hf_mono hf_le c t)) =
            (∑ t : Fin (k + 1), ((-1 : ℤ) ^ t.1) •
              (iso (c.1 0)).symm (extVal (D := D) x (prismChain hf_mono hf_le c t))) +
            (∑ t : Fin (k + 1), ((-1 : ℤ) ^ t.1) •
              (iso (c.1 0)).symm (extVal (D := D) y (prismChain hf_mono hf_le c t)))
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hadd : (extVal (D := D) (x + y) (prismChain hf_mono hf_le c t) : D.obj (f (c.1 0))) =
              (extVal (D := D) x (prismChain hf_mono hf_le c t) : D.obj (f (c.1 0))) +
              (extVal (D := D) y (prismChain hf_mono hf_le c t) : D.obj (f (c.1 0))) :=
            extVal_add x y (prismChain hf_mono hf_le c t)
          rw [hadd]
          rw [show (iso (c.1 0)).symm
                ((extVal (D := D) x (prismChain hf_mono hf_le c t) : D.obj (f (c.1 0))) +
                 (extVal (D := D) y (prismChain hf_mono hf_le c t) : D.obj (f (c.1 0)))) =
              (iso (c.1 0)).symm (extVal (D := D) x (prismChain hf_mono hf_le c t)) +
              (iso (c.1 0)).symm (extVal (D := D) y (prismChain hf_mono hf_le c t)) from
            (iso (c.1 0)).symm.map_add _ _]
          rw [smul_add]
        map_smul' := fun s x => funext fun c => by
          change ∑ t : Fin (k + 1), ((-1 : ℤ) ^ t.1) •
              (iso (c.1 0)).symm (extVal (D := D) (s • x) (prismChain hf_mono hf_le c t)) =
            s • ∑ t : Fin (k + 1), ((-1 : ℤ) ^ t.1) •
              (iso (c.1 0)).symm (extVal (D := D) x (prismChain hf_mono hf_le c t))
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hsmul : (extVal (D := D) (s • x) (prismChain hf_mono hf_le c t) : D.obj (f (c.1 0))) =
              s • (extVal (D := D) x (prismChain hf_mono hf_le c t) : D.obj (f (c.1 0))) :=
            extVal_smul s x (prismChain hf_mono hf_le c t)
          rw [hsmul]
          rw [show (iso (c.1 0)).symm
                (s • (extVal (D := D) x (prismChain hf_mono hf_le c t) : D.obj (f (c.1 0)))) =
              s • (iso (c.1 0)).symm (extVal (D := D) x (prismChain hf_mono hf_le c t)) from
            (iso (c.1 0)).symm.map_smul s _]
          rw [smul_comm ((-1 : ℤ) ^ t.1) s] }
  -- Verify prism homotopy identity: `prism 0 ∘ diff 0 = id - pull 0 ∘ res 0`
  -- and `diff j ∘ prism j + prism (j + 1) ∘ diff (j + 1) = id - pull (j + 1) ∘ res (j + 1)`.
  have hprism_0 : (prism 0).comp (D.diff 0) = LinearMap.id - (pull 0).comp (res 0) := by
    apply LinearMap.ext; intro a
    dsimp only [PosetDiagram.cochainSpace] at a
    change (0 : D.topObj) = a - isoTop.symm (isoTop a)
    simp
  have hprism_succ : ∀ j : ℕ,
      (D.diff j).comp (prism j) + (prism (j + 1)).comp (D.diff (j + 1)) =
      LinearMap.id - (pull (j + 1)).comp (res (j + 1)) := by
    intro j
    cases j with
    | zero =>
      -- Degree `k = 0`: `C^0 → C^0`.
      apply LinearMap.ext; intro x; funext c
      change (D.diff 0 (prism 0 x)) c +
          (∑ t : Fin 1, ((-1 : ℤ) ^ t.1) •
            (iso (c.1 0)).symm (extVal (D.diff 1 x) (prismChain hf_mono hf_le c t))) =
        x c - (pull 1 (res 1 x)) c
      rw [show (D.diff 0 (prism 0 x)) c = 0 from by rw [show prism 0 x = 0 from rfl, map_zero]; rfl,
        zero_add, Fin.sum_univ_one]
      simp only [Fin.val_zero, pow_zero, one_zsmul]
      have hwd : (extVal (D.diff 1 x) (prismChain hf_mono hf_le c 0) : D.obj (f (c.1 0))) =
          ∑ j : Fin 2, ((-1 : ℤ) ^ j.1) •
            D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c 0) j)
              (extVal x (weakFace (prismChain hf_mono hf_le c 0) j)) :=
        (weakDelta_eq_extVal_diff x (prismChain hf_mono hf_le c 0)).symm
      rw [hwd]
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul,
        neg_smul]
      rw [show (iso (c.1 0)).symm
            ((D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c 0) 0)
              (extVal x (weakFace (prismChain hf_mono hf_le c 0) 0)) : D.obj (f (c.1 0))) +
             -(D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c 0) 1)
              (extVal x (weakFace (prismChain hf_mono hf_le c 0) 1)) : D.obj (f (c.1 0)))) =
          (iso (c.1 0)).symm (D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c 0) 0)
              (extVal x (weakFace (prismChain hf_mono hf_le c 0) 0))) +
          -((iso (c.1 0)).symm (D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c 0) 1)
              (extVal x (weakFace (prismChain hf_mono hf_le c 0) 1)))) from by
        rw [map_add (iso (c.1 0)).symm, map_neg (iso (c.1 0)).symm]]
      -- Term 0: `weakFace (prismChain c 0) 0` is `[c 0]`, which is strict!
      have ht0 : (iso (c.1 0)).symm (D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c 0) 0)
          (extVal x (weakFace (prismChain hf_mono hf_le c 0) 0))) = x c := by
        have hw0 : weakFace (prismChain hf_mono hf_le c 0) 0 = ⟨c.1, c.2.monotone⟩ := by
          apply Subtype.ext; funext i; fin_cases i; simp [weakFace]
        have hmap0 : ∀ (w : WeakChainP P 0) (hle : f (c.1 0) ≤ w.1 0),
            w = ⟨c.1, c.2.monotone⟩ →
            D.map hle (extVal x w) = iso (c.1 0) (x c) := by
          rintro _ hle rfl
          rw [extVal_of_strictMono]
          rfl
        rw [hmap0 _ _ hw0, (iso (c.1 0)).symm_apply_apply]
      -- Term 1: `weakFace (prismChain c 0) 1` is `[f (c 0)]`, which is strict!
      have ht1 : (iso (c.1 0)).symm (D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c 0) 1)
          (extVal x (weakFace (prismChain hf_mono hf_le c 0) 1))) =
          (pull 1 (res 1 x)) c := by
        have hw1 : weakFace (prismChain hf_mono hf_le c 0) 1 =
            ⟨fun i => ((fChain c).1 i).1, fun _ _ h => (fChain c).2 h⟩ := by
          apply Subtype.ext; funext i; fin_cases i; simp [weakFace, fChain]
        have htr : ∀ (w : WeakChainP P 0) (hle : f (c.1 0) ≤ w.1 0),
            w = ⟨fun i => ((fChain c).1 i).1, fun _ _ h => (fChain c).2 h⟩ →
            (iso (c.1 0)).symm (D.map hle (extVal x w)) = (pull 1 (res 1 x)) c := by
          rintro _ hle rfl
          rw [D.map_id, LinearMap.id_apply]
          congr 1
        exact htr _ _ hw1
      rw [ht0, ht1, sub_eq_add_neg]
    | succ k =>
      -- Degree `k + 1` (`j = k + 1`): general prism cancellation + telescoping sum!
      apply LinearMap.ext; intro x; funext c
      change (D.diff (k + 1) (prism (k + 1) x)) c + (prism (k + 2) (D.diff (k + 2) x)) c =
        x c - (pull (k + 2) (res (k + 2) x)) c
      -- Expand `(prism (k + 2) (D.diff (k + 2) x)) c` using `weakDelta_eq_extVal_diff`.
      have hterm2 : (prism (k + 2) (D.diff (k + 2) x)) c =
          ∑ t : Fin (k + 2), ∑ i : Fin (k + 3),
            ((-1 : ℤ) ^ (t.1 + i.1)) • (iso (c.1 0)).symm
              (D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c t) i)
                (extVal x (weakFace (prismChain hf_mono hf_le c t) i))) := by
        change ∑ t : Fin (k + 2), ((-1 : ℤ) ^ t.1) •
            (iso (c.1 0)).symm (extVal (D.diff (k + 2) x) (prismChain hf_mono hf_le c t)) = _
        refine Finset.sum_congr rfl fun t _ => ?_
        have hwd : (extVal (D.diff (k + 2) x) (prismChain hf_mono hf_le c t) : D.obj (f (c.1 0))) =
            ∑ i : Fin (k + 3), ((-1 : ℤ) ^ i.1) •
              D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c t) i)
                (extVal x (weakFace (prismChain hf_mono hf_le c t) i)) :=
          (weakDelta_eq_extVal_diff x (prismChain hf_mono hf_le c t)).symm
        have h1 : (iso (c.1 0)).symm (extVal (D.diff (k + 2) x) (prismChain hf_mono hf_le c t)) =
            ∑ i : Fin (k + 3), (iso (c.1 0)).symm (((-1 : ℤ) ^ i.1) •
              D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c t) i)
                (extVal x (weakFace (prismChain hf_mono hf_le c t) i))) := by
          calc (iso (c.1 0)).symm (extVal (D.diff (k + 2) x) (prismChain hf_mono hf_le c t))
              = (iso (c.1 0)).symm (∑ i : Fin (k + 3), ((-1 : ℤ) ^ i.1) •
                  (D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c t) i)
                    (extVal x (weakFace (prismChain hf_mono hf_le c t) i)) : D.obj (f (c.1 0)))) :=
                congrArg (iso (c.1 0)).symm hwd
            _ = _ := map_sum (iso (c.1 0)).symm _ _
        rw [h1, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hsm := LinearMap.map_smul_of_tower (iso (c.1 0)).symm.toLinearMap
          ((-1 : ℤ) ^ i.1)
          (D.map (weakChain_zero_le_face (prismChain hf_mono hf_le c t) i)
            (extVal x (weakFace (prismChain hf_mono hf_le c t) i)))
        exact (congrArg (((-1 : ℤ) ^ t.1) • ·) hsm).trans (zsmul_neg_one_pow_mul _ _ _)
      -- Expand `(D.diff (k + 1) (prism (k + 1) x)) c` using `hiso_nat`.
      have hterm1 : (D.diff (k + 1) (prism (k + 1) x)) c =
          ∑ i : Fin (k + 2), ∑ t : Fin (k + 1),
            ((-1 : ℤ) ^ (i.1 + t.1)) • (iso (c.1 0)).symm
              (D.map (hf_mono (strictChain_zero_le_face c i))
                (extVal x (prismChain hf_mono hf_le (strictFace c i) t))) := by
        change ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
            D.map (strictChain_zero_le_face c i)
              (∑ t : Fin (k + 1), ((-1 : ℤ) ^ t.1) •
                (iso ((strictFace c i).1 0)).symm
                  (extVal x (prismChain hf_mono hf_le (strictFace c i) t))) = _
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_zsmul, zsmul_neg_one_pow_mul]
        exact congrArg (((-1 : ℤ) ^ (i.1 + t.1)) • ·)
          (hiso_nat (strictChain_zero_le_face c i) (extVal x (prismChain hf_mono hf_le (strictFace c i) t)))
      rw [hterm1, hterm2]
      -- Define a clean helper `G w` for any weak chain `w` starting at `≥ f (c 0)`.
      let G : ∀ (w : WeakChainP P (k + 1)), f (c.1 0) ≤ w.1 0 → D.obj (c.1 0) :=
        fun w hle => (iso (c.1 0)).symm (D.map hle (extVal x w))
      have hG_eq : ∀ {w₁ w₂ : WeakChainP P (k + 1)} {h₁ : f (c.1 0) ≤ w₁.1 0}
          {h₂ : f (c.1 0) ≤ w₂.1 0}, w₁ = w₂ → G w₁ h₁ = G w₂ h₂ := by
        rintro w₁ _ _ _ rfl; rfl
      -- Split the inner sum of `hterm2` over `i : Fin (k + 3)` into three regions:
      -- (A) `i < t`, (B) `i = t` or `i = t + 1` (diagonal/telescoping), (C) `t + 1 < i`.
      let T2 : Fin (k + 2) × Fin (k + 3) → D.obj (c.1 0) := fun p =>
        ((-1 : ℤ) ^ (p.1.1 + p.2.1)) •
          G (weakFace (prismChain hf_mono hf_le c p.1) p.2)
            (weakChain_zero_le_face (prismChain hf_mono hf_le c p.1) p.2)
      let T1 : Fin (k + 2) × Fin (k + 1) → D.obj (c.1 0) := fun p =>
        ((-1 : ℤ) ^ (p.1.1 + p.2.1)) •
          G (prismChain hf_mono hf_le (strictFace c p.1) p.2)
            (hf_mono (strictChain_zero_le_face c p.1))
      change (∑ i : Fin (k + 2), ∑ t : Fin (k + 1), T1 (i, t)) +
          (∑ t : Fin (k + 2), ∑ i : Fin (k + 3), T2 (t, i)) = _
      rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
      -- Split `T2` into `diag` (`i = t ∨ i = t + 1`) and `off` (`i < t ∨ t + 1 < i`).
      let isDiag : Fin (k + 2) × Fin (k + 3) → Prop :=
        fun p => p.2.1 = p.1.1 ∨ p.2.1 = p.1.1 + 1
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ isDiag]
      -- Show `∑ T1 + ∑_{off} T2 = 0` by an explicit bijection between `Fin (k + 2) × Fin (k + 1)`
      -- and `{p : Fin (k + 2) × Fin (k + 3) | ¬ isDiag p}`!
      have hoff_cancel :
          (∑ p : Fin (k + 2) × Fin (k + 1), T1 p) +
          (∑ p ∈ Finset.univ.filter (fun p => ¬ isDiag p), T2 p) = 0 := by
        rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib]
        -- Map `(i, t) ∈ Fin (k + 2) × Fin (k + 1)` to:
        -- - if `i ≤ t`: `(t.succ, i.castSucc)` (has `i < t + 1`, so `¬ isDiag`)
        -- - if `t < i`: `(t.castSucc, i.succ)` (has `t + 1 < i + 1`, so `¬ isDiag`)
        refine Finset.sum_bij
          (fun p _ => if p.1.1 ≤ p.2.1 then (p.2.succ, p.1.castSucc) else (p.2.castSucc, p.1.succ))
          ?_ ?_ ?_ ?_
        · intro p _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDiag]
          split_ifs with h <;> simp <;> omega
        · intro p₁ _ p₂ _ heq
          split_ifs at heq with h1 h2 h2
          · have hf := congrArg (fun q => q.1.1) heq
            have hs := congrArg (fun q => q.2.1) heq
            simp only [Fin.val_succ, Fin.val_castSucc] at hf hs
            exact Prod.ext (Fin.ext hs) (Fin.ext (by omega))
          · exfalso
            have hf := congrArg (fun q => q.1.1) heq
            have hs := congrArg (fun q => q.2.1) heq
            simp only [Fin.val_succ, Fin.val_castSucc] at hf hs
            omega
          · exfalso
            have hf := congrArg (fun q => q.1.1) heq
            have hs := congrArg (fun q => q.2.1) heq
            simp only [Fin.val_succ, Fin.val_castSucc] at hf hs
            omega
          · have hf := congrArg (fun q => q.1.1) heq
            have hs := congrArg (fun q => q.2.1) heq
            simp only [Fin.val_succ, Fin.val_castSucc] at hf hs
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext hf)
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, isDiag, not_or] at hq
          by_cases hlt : q.2.1 < q.1.1
          · refine ⟨(⟨q.2.1, by omega⟩, ⟨q.1.1 - 1, by omega⟩), Finset.mem_univ _, ?_⟩
            rw [ite_eq_left (by simp; omega)]
            exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp))
          · have hgt : q.1.1 + 1 < q.2.1 := by omega
            refine ⟨(⟨q.2.1 - 1, by omega⟩, ⟨q.1.1, by omega⟩), Finset.mem_univ _, ?_⟩
            rw [ite_eq_right (by simp; omega)]
            exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp; omega))
        · intro p _
          split_ifs with hle
          · -- Case `p.1 ≤ p.2`: compare `T1 (i, t)` with `- T2 (t + 1, i)`.
            have hchain : prismChain hf_mono hf_le (strictFace c p.1) p.2 =
                weakFace (prismChain hf_mono hf_le c p.2.succ) p.1.castSucc := by
              apply Subtype.ext; funext a
              change (if h : a.1 ≤ p.2.1 then f (c.1 (p.1.succAbove ⟨a.1, _⟩))
                  else c.1 (p.1.succAbove ⟨a.1 - 1, _⟩)) =
                (if h : (p.1.castSucc.succAbove a).1 ≤ p.2.succ.1 then
                  f (c.1 ⟨(p.1.castSucc.succAbove a).1, _⟩)
                else c.1 ⟨(p.1.castSucc.succAbove a).1 - 1, _⟩)
              by_cases ha1 : a.1 < p.1.1
              · have h1 : a.1 ≤ p.2.1 := by omega
                have hsa : p.1.castSucc.succAbove a = a.castSucc :=
                  Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using ha1))
                have hsa' : p.1.succAbove ⟨a.1, by omega⟩ = ⟨a.1, by omega⟩ := by
                  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using ha1))]; rfl
                rw [dite_eq_left h1, hsa, dite_eq_left (by simp; omega), hsa']
                congr 2
              · by_cases ha2 : a.1 ≤ p.2.1
                · have hsa : p.1.castSucc.succAbove a = a.succ :=
                    Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
                  have hsa' : p.1.succAbove ⟨a.1, by omega⟩ = ⟨a.1 + 1, by omega⟩ := by
                    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]; rfl
                  rw [dite_eq_left ha2, hsa, dite_eq_left (by simp; omega), hsa']
                  congr 2
                · have hsa : p.1.castSucc.succAbove a = a.succ :=
                    Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
                  have hsa' : p.1.succAbove ⟨a.1 - 1, by omega⟩ = ⟨a.1, by omega⟩ := by
                    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]
                    apply Fin.ext; simp; omega
                  rw [dite_eq_right ha2, hsa, dite_eq_right (by simp; omega), hsa']
                  congr 1
            dsimp only [T1, T2]
            have hsum : p.2.succ.1 + p.1.castSucc.1 = (p.1.1 + p.2.1) + 1 := by simp; omega
            rw [hsum, zsmul_neg_one_pow_succ, neg_neg]
            exact congrArg (((-1 : ℤ) ^ (p.1.1 + p.2.1)) • ·) (hG_eq hchain)
          · -- Case `p.2 < p.1`: compare `T1 (i, t)` with `- T2 (t, i + 1)`.
            have hchain : prismChain hf_mono hf_le (strictFace c p.1) p.2 =
                weakFace (prismChain hf_mono hf_le c p.2.castSucc) p.1.succ := by
              apply Subtype.ext; funext a
              change (if h : a.1 ≤ p.2.1 then f (c.1 (p.1.succAbove ⟨a.1, _⟩))
                  else c.1 (p.1.succAbove ⟨a.1 - 1, _⟩)) =
                (if h : (p.1.succ.succAbove a).1 ≤ p.2.castSucc.1 then
                  f (c.1 ⟨(p.1.succ.succAbove a).1, _⟩)
                else c.1 ⟨(p.1.succ.succAbove a).1 - 1, _⟩)
              by_cases ha1 : a.1 ≤ p.2.1
              · have hsa : p.1.succ.succAbove a = a.castSucc :=
                  Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
                have hsa' : p.1.succAbove ⟨a.1, by omega⟩ = ⟨a.1, by omega⟩ := by
                  rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))]; rfl
                rw [dite_eq_left ha1, hsa, dite_eq_left (by simp; omega), hsa']
                congr 2
              · by_cases ha2 : a.1 < p.1.1 + 1
                · have hsa : p.1.succ.succAbove a = a.castSucc :=
                    Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
                  have hsa' : p.1.succAbove ⟨a.1 - 1, by omega⟩ = ⟨a.1 - 1, by omega⟩ := by
                    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))]; rfl
                  rw [dite_eq_right ha1, hsa, dite_eq_right (by simp; omega), hsa']
                  congr 1
                · have hsa : p.1.succ.succAbove a = a.succ :=
                    Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
                  have hsa' : p.1.succAbove ⟨a.1 - 1, by omega⟩ = ⟨a.1, by omega⟩ := by
                    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))]
                    apply Fin.ext; simp; omega
                  rw [dite_eq_right ha1, hsa, dite_eq_right (by simp; omega), hsa']
                  congr 1
            dsimp only [T1, T2]
            have hsum : p.2.castSucc.1 + p.1.succ.1 = (p.1.1 + p.2.1) + 1 := by simp; omega
            rw [hsum, zsmul_neg_one_pow_succ, neg_neg]
            exact congrArg (((-1 : ℤ) ^ (p.1.1 + p.2.1)) • ·) (hG_eq hchain)
      -- Now evaluate `∑_{diag} T2` as a telescoping sum `w(0) - w(k + 2)`!
      let midChain : ℕ → WeakChainP P (k + 1) := fun m =>
        ⟨fun i : Fin (k + 2) => if i.1 < m then f (c.1 i) else c.1 i,
         by
          intro a b hab
          dsimp only
          split_ifs with h1 h2 h2
          · exact hf_mono (c.2.monotone hab)
          · exact (hf_le _).trans (c.2.monotone hab)
          · exfalso; have : a.1 ≤ b.1 := hab; omega
          · exact c.2.monotone hab⟩
      have hmid_le : ∀ m : ℕ, f (c.1 0) ≤ (midChain m).1 0 := fun m => by
        dsimp only [midChain]
        split_ifs
        · exact le_refl _
        · exact hf_le (c.1 0)
      have hdiag_sum :
          ∑ p ∈ Finset.univ.filter isDiag, T2 p =
            G (midChain 0) (hmid_le 0) - G (midChain (k + 2)) (hmid_le (k + 2)) := by
        -- Group `isDiag` by `t : Fin (k + 2)`: for each `t`, the two `i` values are `t.castSucc` and `t.succ`.
        have hpart : ∑ p ∈ Finset.univ.filter isDiag, T2 p =
            ∑ t : Fin (k + 2), (T2 (t, t.castSucc) + T2 (t, t.succ)) := by
          rw [Finset.sum_add_distrib]
          have hdisj : Disjoint
              (Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 3) => p.2.1 = p.1.1))
              (Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 3) => p.2.1 = p.1.1 + 1)) := by
            rw [Finset.disjoint_left]
            intro p h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            omega
          have hunion : Finset.univ.filter isDiag =
              (Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 3) => p.2.1 = p.1.1)) ∪
              (Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 3) => p.2.1 = p.1.1 + 1)) := by
            ext p; simp [isDiag]
          rw [hunion, Finset.sum_union hdisj]
          congr 1
          · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro p₁ hp₁ p₂ hp₂ h1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
              exact Prod.ext h1 (Fin.ext (by omega))
            · intro t _
              exact ⟨(t, t.castSucc), by simp, rfl⟩
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              have hp2 : p = (p.1, p.1.castSucc) := Prod.ext rfl (Fin.ext hp)
              rw [← hp2]
          · refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
            · intro p₁ hp₁ p₂ hp₂ h1
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
              exact Prod.ext h1 (Fin.ext (by omega))
            · intro t _
              exact ⟨(t, t.succ), by simp, rfl⟩
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
              have hp2 : p = (p.1, p.1.succ) := Prod.ext rfl (Fin.ext hp)
              rw [← hp2]
        rw [hpart]
        have hstep : ∀ t : Fin (k + 2),
            T2 (t, t.castSucc) + T2 (t, t.succ) =
              G (midChain t.1) (hmid_le t.1) - G (midChain (t.1 + 1)) (hmid_le (t.1 + 1)) := by
          intro t
          have hw1 : weakFace (prismChain hf_mono hf_le c t) t.castSucc = midChain t.1 := by
            apply Subtype.ext; funext i
            change (if h : (t.castSucc.succAbove i).1 ≤ t.1 then
                f (c.1 ⟨(t.castSucc.succAbove i).1, _⟩)
              else c.1 ⟨(t.castSucc.succAbove i).1 - 1, _⟩) =
              if i.1 < t.1 then f (c.1 i) else c.1 i
            by_cases hi : i.1 < t.1
            · have hsa : t.castSucc.succAbove i = i.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simpa using hi))
              rw [hsa, dite_eq_left (by simp; omega), ite_eq_left hi]
              rfl
            · have hsa : t.castSucc.succAbove i = i.succ :=
                Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
              rw [hsa, dite_eq_right (by simp; omega), ite_eq_right hi]
              congr 1
          have hw2 : weakFace (prismChain hf_mono hf_le c t) t.succ = midChain (t.1 + 1) := by
            apply Subtype.ext; funext i
            change (if h : (t.succ.succAbove i).1 ≤ t.1 then
                f (c.1 ⟨(t.succ.succAbove i).1, _⟩)
              else c.1 ⟨(t.succ.succAbove i).1 - 1, _⟩) =
              if i.1 < t.1 + 1 then f (c.1 i) else c.1 i
            by_cases hi : i.1 < t.1 + 1
            · have hsa : t.succ.succAbove i = i.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.mpr (by simp; omega))
              rw [hsa, dite_eq_left (by simp; omega), ite_eq_left hi]
              rfl
            · have hsa : t.succ.succAbove i = i.succ :=
                Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
              rw [hsa, dite_eq_right (by simp; omega), ite_eq_right hi]
              congr 1
          dsimp only [T2]
          simp only [Fin.val_castSucc, Fin.val_succ]
          have heven : ((-1 : ℤ) ^ (t.1 + t.1)) = 1 := by
            rw [← two_mul, pow_mul]; norm_num
          have hodd : ((-1 : ℤ) ^ (t.1 + (t.1 + 1))) = -1 := by
            rw [show t.1 + (t.1 + 1) = 2 * t.1 + 1 by omega, pow_succ, pow_mul]; norm_num
          rw [heven, hodd, one_zsmul, neg_smul, one_zsmul, sub_eq_add_neg]
          congr 1
          · exact hG_eq hw1
          · exact congrArg Neg.neg (hG_eq hw2)
        simp_rw [hstep]
        rw [Fin.sum_univ_eq_sum_range (fun m => G (midChain m) (hmid_le m) - G (midChain (m + 1)) (hmid_le (m + 1)))]
        exact Finset.sum_range_sub' (fun m => G (midChain m) (hmid_le m)) (k + 2)
      -- Identify the two boundary terms `G (midChain 0) = x c` and `G (midChain (k + 2)) = pull (res x) c`!
      have hmid0 : G (midChain 0) (hmid_le 0) = x c := by
        have hm0 : midChain 0 = ⟨c.1, c.2.monotone⟩ := by
          apply Subtype.ext; funext i; simp [midChain]
        have hmap0 : G (midChain 0) (hmid_le 0) = G ⟨c.1, c.2.monotone⟩ (hf_le (c.1 0)) := hG_eq hm0
        rw [hmap0]
        change (iso (c.1 0)).symm (D.map (hf_le (c.1 0)) (extVal x ⟨c.1, c.2.monotone⟩)) = x c
        rw [extVal_of_strictMono]
        exact (iso (c.1 0)).symm_apply_apply (x c)
      have hmidLast : G (midChain (k + 2)) (hmid_le (k + 2)) = (pull (k + 2) (res (k + 2) x)) c := by
        have hmL : midChain (k + 2) = ⟨fun i => (fChain c).1 i, (fChain c).2⟩ := by
          apply Subtype.ext; funext i; simp [midChain, fChain, i.2]
        have hmapL : G (midChain (k + 2)) (hmid_le (k + 2)) =
            G ⟨fun i => ((fChain c).1 i).1, fun _ _ hab => (fChain c).2 hab⟩ (le_refl (f (c.1 0))) :=
          hG_eq hmL
        rw [hmapL]
        change (iso (c.1 0)).symm (D.map (le_refl (f (c.1 0)))
            (extVal x ⟨fun i => ((fChain c).1 i).1, _⟩)) =
          (iso (c.1 0)).symm (extVal (D := Dσ) (res (k + 2) x) (fChain c))
        rw [D.map_id, LinearMap.id_apply]
        congr 1
      change (∑ p, T1 p) + ((∑ p ∈ Finset.univ.filter isDiag, T2 p) +
          (∑ p ∈ Finset.univ.filter (fun p => ¬ isDiag p), T2 p)) =
        x c - (pull (k + 2) (res (k + 2) x)) c
      rw [add_left_comm, hoff_cancel, add_zero, hdiag_sum, hmid0, hmidLast]
  -- 4. Cone homotopy `cone : C^{j+1}(Dσ) → C^j(Dσ)` (`h_σ`).
  let topQ : Qσ := ⟨σ, le_refl σ⟩
  let appendTop : ∀ {k : ℕ} (c : StrictChainP Qσ k), c.1 (Fin.last k) < topQ →
      StrictChainP Qσ (k + 1) := fun c hlt =>
    ⟨Fin.snoc c.1 topQ, by
      intro a b
      refine Fin.lastCases ?_ (fun b' => ?_) b
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab; exact absurd hab (lt_irrefl _)
        · intro _
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact lt_of_le_of_lt (c.2.monotone (Fin.le_last a')) hlt
      · refine Fin.lastCases ?_ (fun a' => ?_) a
        · intro hab; exact absurd hab (not_lt.mpr (Fin.le_last _))
        · intro hab
          simp only [Fin.snoc_castSucc]
          exact c.2 (Fin.castSucc_lt_castSucc_iff.mp hab)⟩
  let cone : ∀ j : ℕ, Dσ.cochainSpace (j + 1) →ₗ[S] Dσ.cochainSpace j
    | 0 =>
      { toFun := fun b => b ⟨fun _ => topQ, fun a b hab => absurd hab (by fin_cases a; fin_cases b; simp)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    | k + 1 =>
      { toFun := fun b c =>
          if hlt : c.1 (Fin.last k) < topQ then
            ((-1 : ℤ) ^ (k + 1)) •
              cast (congrArg Dσ.obj (by simp [appendTop] : (appendTop c hlt).1 0 = c.1 0)) (b (appendTop c hlt))
          else 0
        map_add' := fun b₁ b₂ => funext fun c => by
          change (if hlt : c.1 (Fin.last k) < topQ then
              ((-1 : ℤ) ^ (k + 1)) •
                cast (congrArg Dσ.obj (by simp [appendTop] : (appendTop c hlt).1 0 = c.1 0)) ((b₁ + b₂) (appendTop c hlt))
              else (0 : Dσ.obj (c.1 0))) =
            (if hlt : c.1 (Fin.last k) < topQ then
              ((-1 : ℤ) ^ (k + 1)) •
                cast (congrArg Dσ.obj (by simp [appendTop] : (appendTop c hlt).1 0 = c.1 0)) (b₁ (appendTop c hlt))
              else (0 : Dσ.obj (c.1 0))) +
            (if hlt : c.1 (Fin.last k) < topQ then
              ((-1 : ℤ) ^ (k + 1)) •
                cast (congrArg Dσ.obj (by simp [appendTop] : (appendTop c hlt).1 0 = c.1 0)) (b₂ (appendTop c hlt))
              else (0 : Dσ.obj (c.1 0)))
          by_cases hlt : c.1 (Fin.last k) < topQ
          · simp only [dite_eq_left hlt]
            have hcast : ∀ (x y : Qσ) (h : x = y) (u v : Dσ.obj x),
                cast (congrArg Dσ.obj h) (u + v) =
                  cast (congrArg Dσ.obj h) u + cast (congrArg Dσ.obj h) v := by
              rintro x _ rfl _ _; rfl
            change ((-1 : ℤ) ^ (k + 1)) • cast _ (b₁ (appendTop c hlt) + b₂ (appendTop c hlt)) = _
            rw [hcast _ _ (by simp [appendTop]) (b₁ (appendTop c hlt)) (b₂ (appendTop c hlt)), smul_add]
          · simp only [dite_eq_right hlt, add_zero]
        map_smul' := fun s b => funext fun c => by
          change (if hlt : c.1 (Fin.last k) < topQ then
              ((-1 : ℤ) ^ (k + 1)) •
                cast (congrArg Dσ.obj (by simp [appendTop] : (appendTop c hlt).1 0 = c.1 0)) ((s • b) (appendTop c hlt))
              else (0 : Dσ.obj (c.1 0))) =
            s • (if hlt : c.1 (Fin.last k) < topQ then
              ((-1 : ℤ) ^ (k + 1)) •
                cast (congrArg Dσ.obj (by simp [appendTop] : (appendTop c hlt).1 0 = c.1 0)) (b (appendTop c hlt))
              else (0 : Dσ.obj (c.1 0)))
          by_cases hlt : c.1 (Fin.last k) < topQ
          · simp only [dite_eq_left hlt]
            have hcast : ∀ (x y : Qσ) (h : x = y) (u : Dσ.obj x),
                cast (congrArg Dσ.obj h) (s • u) = s • cast (congrArg Dσ.obj h) u := by
              rintro x _ rfl _; rfl
            change ((-1 : ℤ) ^ (k + 1)) • cast _ (s • b (appendTop c hlt)) = _
            rw [hcast _ _ (by simp [appendTop]) (b (appendTop c hlt)), smul_comm ((-1 : ℤ) ^ _) s]
          · simp only [dite_eq_right hlt, smul_zero] }
  -- Verify cone homotopy identity on `C^•(Dσ)`.
  have hcone_0 : (cone 0).comp (Dσ.diff 0) = LinearMap.id := by
    apply LinearMap.ext; intro a
    let a' : D.obj σ := a
    change D.map (le_refl σ) a' = a'
    rw [D.map_id, LinearMap.id_apply]
  have hcone_succ : ∀ j : ℕ,
      (Dσ.diff j).comp (cone j) + (cone (j + 1)).comp (Dσ.diff (j + 1)) = LinearMap.id := by
    intro j
    cases j with
    | zero =>
      -- Degree `k = 0`: `C^0(Dσ) → C^0(Dσ)`.
      apply LinearMap.ext; intro b; funext c
      let topChain : StrictChainP Qσ 0 :=
        ⟨fun _ => topQ, fun a b hab => absurd hab (by fin_cases a; fin_cases b; simp)⟩
      change Dσ.map (c.1 0).2 (b topChain) +
        (if hlt : c.1 (Fin.last 0) < topQ then
          ((-1 : ℤ) ^ 1) • cast (congrArg Dσ.obj (by simp [appendTop])) ((Dσ.diff 1 b) (appendTop c hlt))
        else 0) = b c
      by_cases hlt : c.1 (Fin.last 0) < topQ
      · rw [dite_eq_left hlt]
        have heq0 : (appendTop c hlt).1 0 = c.1 0 := by simp [appendTop]
        -- Compute `(Dσ.diff 1 b) (appendTop c hlt) = Dσ.map (c 0 ≤ σ) (b [topQ]) - b c`.
        have hdiff1 : cast (congrArg Dσ.obj heq0) ((Dσ.diff 1 b) (appendTop c hlt)) =
            Dσ.map (c.1 0).2 (b topChain) - b c := by
          have h1 : strictFace (appendTop c hlt) 0 = topChain := by
            apply Subtype.ext; funext i; fin_cases i
            change Fin.snoc (α := fun _ => Qσ) c.1 topQ (Fin.last 1) = topQ
            exact Fin.snoc_last _ _
          have h2 : strictFace (appendTop c hlt) 1 = c := by
            apply Subtype.ext; funext i; fin_cases i; simp [strictFace, appendTop]
          -- Evaluate `Dσ.diff 1 b (appendTop c hlt)` using `heq0`.
          have hsum : (Dσ.diff 1 b) (appendTop c hlt) =
              Dσ.map (strictChain_zero_le_face (appendTop c hlt) 0)
                (b (strictFace (appendTop c hlt) 0)) +
              (-1 : ℤ) • Dσ.map (strictChain_zero_le_face (appendTop c hlt) 1)
                (b (strictFace (appendTop c hlt) 1)) := by
            change ∑ i : Fin 2, ((-1 : ℤ) ^ i.1) •
                Dσ.map (strictChain_zero_le_face (appendTop c hlt) i)
                  (b (strictFace (appendTop c hlt) i)) = _
            rw [Fin.sum_univ_two]
            simp
          rw [hsum]
          have hcast_add : ∀ (x y : Qσ) (h : x = y) (u v : Dσ.obj x),
              cast (congrArg Dσ.obj h) (u + (-1 : ℤ) • v) =
                cast (congrArg Dσ.obj h) u - cast (congrArg Dσ.obj h) v := by
            rintro x _ rfl u v; simp [sub_eq_add_neg]
          rw [hcast_add _ _ heq0]
          have ha : cast (congrArg Dσ.obj heq0)
              (Dσ.map (strictChain_zero_le_face (appendTop c hlt) 0)
                (b (strictFace (appendTop c hlt) 0))) =
              Dσ.map (c.1 0).2 (b topChain) := by
            have htr : ∀ (u v : StrictChainP Qσ 0) (hu : u = v) (x y : Qσ) (hxy : x = y)
                (hle1 : x ≤ u.1 0) (hle2 : y ≤ v.1 0),
                cast (congrArg Dσ.obj hxy) (Dσ.map hle1 (b u)) = Dσ.map hle2 (b v) := by
              rintro u _ rfl x _ rfl _ _; rfl
            exact htr _ _ h1 _ _ heq0 _ _
          have hb : cast (congrArg Dσ.obj heq0)
              (Dσ.map (strictChain_zero_le_face (appendTop c hlt) 1)
                (b (strictFace (appendTop c hlt) 1))) = b c := by
            have htr : ∀ (u : StrictChainP Qσ 0) (hu : u = c) (x : Qσ) (hx : x = c.1 0)
                (hle : x ≤ u.1 0),
                cast (congrArg Dσ.obj hx) (Dσ.map hle (b u)) = b c := by
              rintro u hu x hx hle
              subst hu; subst hx
              change Dσ.map (le_refl (u.1 0)) (b u) = b u
              rw [Dσ.map_id, LinearMap.id_apply]
            exact htr _ h2 _ heq0 _
          rw [ha, hb]
        rw [show cast (congrArg Dσ.obj (by simp [appendTop])) ((Dσ.diff 1 b) (appendTop c hlt)) =
            Dσ.map (c.1 0).2 (b topChain) - b c from hdiff1,
          pow_one, neg_smul, one_zsmul, neg_sub]
        abel
      · rw [dite_eq_right hlt, add_zero]
        have hce : c.1 0 = topQ := Subtype.ext ((lt_or_eq_of_le (c.1 0).2).resolve_left hlt)
        have hceq : c = topChain := by
          apply Subtype.ext; funext i; fin_cases i; exact hce
        have htr : ∀ (u v : StrictChainP Qσ 0) (huv : u = v) (hle : u.1 0 ≤ v.1 0),
            Dσ.map hle (b v) = b u := by
          rintro u _ rfl hle
          rw [Dσ.map_id, LinearMap.id_apply]
        exact htr c _ hceq _
    | succ k =>
      -- Degree `k + 1` (`j = k + 1`): `C^{k+1}(Dσ) → C^{k+1}(Dσ)`.
      apply LinearMap.ext; intro b; funext c
      change (Dσ.diff (k + 1) (cone (k + 1) b)) c +
        (cone (k + 2) (Dσ.diff (k + 2) b)) c = b c
      by_cases hlt : c.1 (Fin.last (k + 1)) < topQ
      · -- Case `c_{k+1} < σ`: every face `i` of `c` also satisfies `(strictFace c i)_{k} < σ`.
        have hface_lt : ∀ i : Fin (k + 2), (strictFace c i).1 (Fin.last k) < topQ := fun i =>
          lt_of_le_of_lt (c.2.monotone (Fin.le_last _)) hlt
        have hface_append : ∀ i : Fin (k + 2),
            strictFace (appendTop c hlt) i.castSucc = appendTop (strictFace c i) (hface_lt i) := by
          intro i
          apply Subtype.ext; funext a
          refine Fin.lastCases ?_ (fun a' => ?_) a
          · simp only [strictFace, appendTop, Function.comp_apply, Fin.snoc_last]
            rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; have := i.2; omega))]
            have hlast : (Fin.last (k + 1)).succ = Fin.last (k + 2) := Fin.ext (by simp)
            rw [hlast, Fin.snoc_last]
          · simp only [strictFace, appendTop, Function.comp_apply, Fin.snoc_castSucc]
            have : i.castSucc.succAbove a'.castSucc = (i.succAbove a').castSucc := by
              apply Fin.ext
              simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
              split_ifs <;> simp
            rw [this, Fin.snoc_castSucc]
        have hface_last : strictFace (appendTop c hlt) (Fin.last (k + 2)) = c := by
          apply Subtype.ext; funext a
          simp [strictFace, appendTop, Fin.succAbove_last]
        -- Expand second term `cone (k + 2) (Dσ.diff (k + 2) b) c` by `Fin.sum_univ_castSucc`.
        have heq0 : (appendTop c hlt).1 0 = c.1 0 := by simp [appendTop]
        have hcast_term : ∀ (u : Dσ.obj ((appendTop c hlt).1 0)),
            ((-1 : ℤ) ^ (k + 2)) • cast (congrArg Dσ.obj heq0) u =
            cast (congrArg Dσ.obj heq0) (((-1 : ℤ) ^ (k + 2)) • u) := by
          revert heq0; generalize (appendTop c hlt).1 0 = x; rintro rfl _; rfl
        have h2 : (cone (k + 2) (Dσ.diff (k + 2) b)) c =
            (∑ i : Fin (k + 2), ((-1 : ℤ) ^ (k + 2 + i.1)) •
              Dσ.map (strictChain_zero_le_face c i)
                (cast (by simp [appendTop]) (b (appendTop (strictFace c i) (hface_lt i))))) +
            b c := by
          change (if hlt' : c.1 (Fin.last (k + 1)) < topQ then
              ((-1 : ℤ) ^ (k + 2)) • cast (congrArg Dσ.obj (by simp [appendTop])) ((Dσ.diff (k + 2) b) (appendTop c hlt'))
            else 0) = _
          rw [dite_eq_left hlt]
          rw [hcast_term]
          have hdiff2 : (Dσ.diff (k + 2) b) (appendTop c hlt) =
              (∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
                Dσ.map (strictChain_zero_le_face (appendTop c hlt) i.castSucc)
                  (b (strictFace (appendTop c hlt) i.castSucc))) +
              ((-1 : ℤ) ^ (k + 2)) •
                Dσ.map (strictChain_zero_le_face (appendTop c hlt) (Fin.last (k + 2)))
                  (b (strictFace (appendTop c hlt) (Fin.last (k + 2)))) := by
            change ∑ i : Fin (k + 3), ((-1 : ℤ) ^ i.1) •
                Dσ.map (strictChain_zero_le_face (appendTop c hlt) i)
                  (b (strictFace (appendTop c hlt) i)) = _
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
          rw [hdiff2, smul_add, Finset.smul_sum]
          -- Push `cast` through `+` and `∑`.
          have hpush : ∀ (x y : Qσ) (h : x = y) (f' : Fin (k + 2) → Dσ.obj x) (lastV : Dσ.obj x),
              cast (congrArg Dσ.obj h) ((∑ i, f' i) + lastV) =
                (∑ i, cast (congrArg Dσ.obj h) (f' i)) + cast (congrArg Dσ.obj h) lastV := by
            rintro x _ rfl _ _; rfl
          rw [hpush _ _ heq0]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [zsmul_neg_one_pow_mul]
            have hcast_zsmul : ∀ (x y : Qσ) (h : x = y) (n : ℕ) (v : Dσ.obj x),
                cast (congrArg Dσ.obj h) (((-1 : ℤ) ^ n) • v) =
                  ((-1 : ℤ) ^ n) • cast (congrArg Dσ.obj h) v := by
              rintro x _ rfl _ _; rfl
            rw [hcast_zsmul _ _ heq0]
            congr 1
            have htr : ∀ (u v : StrictChainP Qσ (k + 1)) (huv : u = v)
                (x : Qσ) (hx : x = c.1 0) (y : Qσ)
                (h1 : x ≤ u.1 0) (h2 : c.1 0 ≤ y) (h3 : v.1 0 = y),
                cast (congrArg Dσ.obj hx) (Dσ.map h1 (b u)) =
                  Dσ.map h2 (cast (congrArg Dσ.obj h3) (b v)) := by
              rintro u _ rfl _ rfl y h1 h2 rfl
              rfl
            exact htr _ _ (hface_append i) _ heq0 _ _ _ (by simp [appendTop])
          · rw [zsmul_neg_one_pow_mul]
            have heven : ((-1 : ℤ) ^ (k + 2 + (k + 2))) = 1 := by
              rw [← two_mul, pow_mul]; norm_num
            rw [heven, one_zsmul]
            have htr : ∀ (u : StrictChainP Qσ (k + 1)) (hu : u = c)
                (x : Qσ) (hx : x = c.1 0) (hle : x ≤ u.1 0),
                cast (congrArg Dσ.obj hx) (Dσ.map hle (b u)) = b c := by
              rintro _ rfl _ rfl hle
              simp only [cast_eq, Dσ.map_id, LinearMap.id_apply]
            exact htr _ hface_last _ heq0 _
        -- Expand first term `(Dσ.diff (k + 1) (cone (k + 1) b)) c`.
        have h1 : (Dσ.diff (k + 1) (cone (k + 1) b)) c =
            ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i.1 + (k + 1))) •
              Dσ.map (strictChain_zero_le_face c i)
                (cast (by simp [appendTop]) (b (appendTop (strictFace c i) (hface_lt i)))) := by
          change ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
              Dσ.map (strictChain_zero_le_face c i)
                (if hlt' : (strictFace c i).1 (Fin.last k) < topQ then
                  ((-1 : ℤ) ^ (k + 1)) • cast (by simp [appendTop]) (b (appendTop (strictFace c i) hlt'))
                else 0) = _
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dite_eq_left (hface_lt i), map_zsmul, zsmul_neg_one_pow_mul]
        rw [h1, h2, ← add_assoc, ← Finset.sum_add_distrib]
        have hcancel : ∀ i : Fin (k + 2),
            ((-1 : ℤ) ^ (i.1 + (k + 1))) •
                Dσ.map (strictChain_zero_le_face c i)
                  (cast (by simp [appendTop]) (b (appendTop (strictFace c i) (hface_lt i)))) +
              ((-1 : ℤ) ^ (k + 2 + i.1)) •
                Dσ.map (strictChain_zero_le_face c i)
                  (cast (by simp [appendTop]) (b (appendTop (strictFace c i) (hface_lt i)))) = 0 := by
          intro i
          rw [show k + 2 + i.1 = (i.1 + (k + 1)) + 1 by omega, zsmul_neg_one_pow_succ,
            add_neg_cancel]
        simp_rw [hcancel, Finset.sum_const_zero, zero_add]
      · -- Case `c_{k+1} = σ`: second term is `0`, and in the first term only `i = Fin.last (k + 1)` survives!
        have hlast_eq : c.1 (Fin.last (k + 1)) = topQ :=
          Subtype.ext ((lt_or_eq_of_le (c.1 (Fin.last (k + 1))).2).resolve_left hlt)
        have h2 : (cone (k + 2) (Dσ.diff (k + 2) b)) c = 0 := by
          change (if hlt' : c.1 (Fin.last (k + 1)) < topQ then _ else 0) = 0
          exact dite_eq_right hlt
        rw [h2, add_zero]
        change ∑ i : Fin (k + 2), ((-1 : ℤ) ^ i.1) •
            Dσ.map (strictChain_zero_le_face c i)
              (if hlt' : (strictFace c i).1 (Fin.last k) < topQ then
                ((-1 : ℤ) ^ (k + 1)) • cast (by simp [appendTop]) (b (appendTop (strictFace c i) hlt'))
              else 0) = b c
        rw [Fin.sum_univ_castSucc]
        have hprev_zero : ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.castSucc.1) •
            Dσ.map (strictChain_zero_le_face c i.castSucc)
              (if hlt' : (strictFace c i.castSucc).1 (Fin.last k) < topQ then
                ((-1 : ℤ) ^ (k + 1)) • cast (by simp [appendTop]) (b (appendTop (strictFace c i.castSucc) hlt'))
              else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hnot_lt : ¬ (strictFace c i.castSucc).1 (Fin.last k) < topQ := by
            have heq : (strictFace c i.castSucc).1 (Fin.last k) = topQ := by
              change c.1 (i.castSucc.succAbove (Fin.last k)) = topQ
              rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by dsimp; omega))]
              exact hlast_eq
            rw [heq]; exact lt_irrefl _
          rw [dite_eq_right hnot_lt, map_zero, smul_zero]
        rw [hprev_zero, zero_add]
        have hlt_last : (strictFace c (Fin.last (k + 1))).1 (Fin.last k) < topQ := by
          change c.1 ((Fin.last (k + 1)).succAbove (Fin.last k)) < topQ
          rw [Fin.succAbove_last, ← hlast_eq]
          exact c.2 (Fin.castSucc_lt_last _)
        rw [dite_eq_left hlt_last, map_zsmul, Fin.val_last, zsmul_neg_one_pow_mul]
        have heven : ((-1 : ℤ) ^ (k + 1 + (k + 1))) = 1 := by
          rw [← two_mul, pow_mul]; norm_num
        rw [heven, one_zsmul]
        have hrec : appendTop (strictFace c (Fin.last (k + 1))) hlt_last = c := by
          apply Subtype.ext; funext a
          refine Fin.lastCases ?_ (fun a' => ?_) a
          · simp [appendTop, hlast_eq]
          · simp [appendTop, strictFace, Fin.succAbove_last]
        have htr : ∀ (u : StrictChainP Qσ (k + 1)) (hu : u = c)
            (h1 : c.1 0 ≤ (strictFace c (Fin.last (k + 1))).1 0)
            (h2 : u.1 0 = (strictFace c (Fin.last (k + 1))).1 0),
            Dσ.map h1 (cast (congrArg Dσ.obj h2) (b u)) = b c := by
          rintro u rfl h1 h2
          have h0eq : (strictFace u (Fin.last (k + 1))).1 0 = u.1 0 := by
            simp [strictFace, Fin.succAbove_last]
          revert h1 h2
          generalize (strictFace u (Fin.last (k + 1))).1 0 = x at h0eq
          subst h0eq
          intro h1 _
          simp only [cast_eq, Dσ.map_id, LinearMap.id_apply]
        exact htr _ hrec _ (by simp [appendTop])
  -- 5. Combine `H j = prism j + pull j ∘ cone j ∘ res (j + 1)`!
  refine ⟨fun j => prism j + (pull j).comp ((cone j).comp (res (j + 1))), ?_, ?_⟩
  · -- At `j = 0`: `H 0 ∘ diff 0 = (id - pull 0 ∘ res 0) + pull 0 ∘ cone 0 ∘ diff_σ 0 ∘ res 0 = id`.
    calc (prism 0 + (pull 0).comp ((cone 0).comp (res 1))).comp (D.diff 0)
        = (prism 0).comp (D.diff 0) + (pull 0).comp (((cone 0).comp (Dσ.diff 0)).comp (res 0)) := by
          rw [LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, ← hres_diff 0]
          simp only [LinearMap.comp_assoc]
      _ = LinearMap.id := by rw [hprism_0, hcone_0, LinearMap.id_comp, sub_add_cancel]
  · intro j
    rw [LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, hprism_succ j]
    -- Show `diff j ∘ pull j ∘ cone j ∘ res (j+1) + pull (j+1) ∘ cone (j+1) ∘ res (j+2) ∘ diff (j+1) = pull (j+1) ∘ res (j+1)`.
    have hmid :
        (D.diff j).comp ((pull j).comp ((cone j).comp (res (j + 1)))) +
        ((pull (j + 1)).comp ((cone (j + 1)).comp (res (j + 2)))).comp (D.diff (j + 1)) =
        (pull (j + 1)).comp (res (j + 1)) := by
      calc
        (D.diff j).comp ((pull j).comp ((cone j).comp (res (j + 1)))) +
            ((pull (j + 1)).comp ((cone (j + 1)).comp (res (j + 2)))).comp (D.diff (j + 1))
            = ((D.diff j).comp (pull j)).comp ((cone j).comp (res (j + 1))) +
              (pull (j + 1)).comp ((cone (j + 1)).comp ((res (j + 2)).comp (D.diff (j + 1)))) := by
                simp only [LinearMap.comp_assoc]
        _ = ((pull (j + 1)).comp (Dσ.diff j)).comp ((cone j).comp (res (j + 1))) +
              (pull (j + 1)).comp ((cone (j + 1)).comp ((Dσ.diff (j + 1)).comp (res (j + 1)))) := by
                rw [hpull_diff j, ← hres_diff (j + 1)]
        _ = (pull (j + 1)).comp
              (((Dσ.diff j).comp (cone j) + (cone (j + 1)).comp (Dσ.diff (j + 1))).comp (res (j + 1))) := by
                simp only [LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_assoc]
        _ = (pull (j + 1)).comp (res (j + 1)) := by
                rw [hcone_succ j, LinearMap.id_comp]
    rw [hmid, sub_add_cancel]

/-! ## Section 5: Length Bound for `SetPart r` and Lemma 6 (`lem:punctured`) -/

/-- Strictly coarser set partitions have strictly fewer blocks (`π < τ → |τ| < |π|`). -/
lemma setPart_card_lt_of_lt {r : ℕ} {π τ : SetPart r} (h : π < τ) :
    τ.parts.card < π.parts.card := by
  have hle : τ.parts.card ≤ π.parts.card := Finpartition.card_mono h.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  apply h.ne
  -- If `π ≤ τ` and `|τ| = |π|`, every block of `π` equals its unique containing block of `τ`!
  have hmap : ∀ B ∈ π.parts, ∃ C ∈ τ.parts, B ⊆ C := fun B hB => by
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (π.ne_bot hB)
    obtain ⟨C, hC, hxC⟩ := τ.exists_mem (Finset.mem_univ x)
    have hBC : B ⊆ C := by
      have := h.le hB
      obtain ⟨C', hC', hBC'⟩ := this
      have hxC' : x ∈ C' := hBC' hx
      have hCC' : C' = C := τ.eq_of_mem_parts hC' hC hxC' hxC
      exact hCC' ▸ hBC'
    exact ⟨C, hC, hBC⟩
  -- For each `C ∈ τ.parts`, `C` is the disjoint union of `{B ∈ π.parts | B ⊆ C}`.
  -- Since each `C` contains at least one `B ∈ π.parts`, and `|τ| = |π|`, each `C` contains at most one `B`.
  have hex_sub : ∀ C ∈ τ.parts, ∃ B ∈ π.parts, B ⊆ C := fun C hC => by
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (τ.ne_bot hC)
    obtain ⟨B, hB, hxB⟩ := π.exists_mem (Finset.mem_univ x)
    obtain ⟨C', hC', hBC'⟩ := hmap B hB
    have hCC' : C' = C := τ.eq_of_mem_parts hC' hC (hBC' hxB) hx
    exact ⟨B, hB, hCC' ▸ hBC'⟩
  -- Define `φ : π.parts → τ.parts` sending `B` to its containing block in `τ`.
  let φ : π.parts → τ.parts := fun B =>
    ⟨Classical.choose (hmap B.1 B.2), (Classical.choose_spec (hmap B.1 B.2)).1⟩
  have hφ_sub : ∀ B : π.parts, B.1 ⊆ (φ B).1 := fun B =>
    (Classical.choose_spec (hmap B.1 B.2)).2
  have hφ_surj : Function.Surjective φ := fun C => by
    obtain ⟨B, hB, hBC⟩ := hex_sub C.1 C.2
    refine ⟨⟨B, hB⟩, Subtype.ext ?_⟩
    obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp (π.ne_bot hB)
    exact τ.eq_of_mem_parts (φ ⟨B, hB⟩).2 C.2 (hφ_sub ⟨B, hB⟩ hx) (hBC hx)
  have hcard_eq : Fintype.card π.parts = Fintype.card τ.parts := by
    simp [heq]
  have hφ_inj : Function.Injective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hcard_eq⟩ |>.1
  apply Finpartition.ext
  ext C
  constructor
  · intro hC
    have hBC : C ⊆ (φ ⟨C, hC⟩).1 := hφ_sub ⟨C, hC⟩
    have hCB : (φ ⟨C, hC⟩).1 ⊆ C := by
      intro x hx
      obtain ⟨B, hB, hxB⟩ := π.exists_mem (Finset.mem_univ x)
      have hφB : φ ⟨B, hB⟩ = φ ⟨C, hC⟩ := Subtype.ext (τ.eq_of_mem_parts
        (φ ⟨B, hB⟩).2 (φ ⟨C, hC⟩).2 (hφ_sub ⟨B, hB⟩ hxB) hx)
      have hBeq : B = C := congrArg Subtype.val (hφ_inj hφB)
      exact hBeq ▸ hxB
    have heqC : C = (φ ⟨C, hC⟩).1 := Finset.Subset.antisymm hBC hCB
    rw [heqC]; exact (φ ⟨C, hC⟩).2
  · intro hC
    obtain ⟨B, hB⟩ := hφ_surj ⟨C, hC⟩
    have hBval : (φ B).1 = C := congrArg Subtype.val hB
    have hBC : B.1 ⊆ C := by rw [← hBval]; exact hφ_sub B
    have hCB : C ⊆ B.1 := by
      intro x hx
      obtain ⟨B', hB', hxB'⟩ := π.exists_mem (Finset.mem_univ x)
      have hφB' : φ ⟨B', hB'⟩ = ⟨C, hC⟩ := Subtype.ext (τ.eq_of_mem_parts
        (φ ⟨B', hB'⟩).2 hC (hφ_sub ⟨B', hB'⟩ hxB') hx)
      have hBeq : B' = B.1 := congrArg Subtype.val (hφ_inj (hφB'.trans hB.symm))
      exact hBeq ▸ hxB'
    have heqB : C = B.1 := Finset.Subset.antisymm hCB hBC
    rw [heqB]; exact B.2

/-- Any strict chain in `ProperSetPart r` of length `k` forces `k + 2 ≤ r`, so for `k ≥ r - 1`
there are no strict chains. -/
lemma strictChain_properSetPart_isEmpty {r k : ℕ} (hk : r - 1 ≤ k) :
    IsEmpty (StrictChainP (ProperSetPart r) k) := by
  refine ⟨fun c => ?_⟩
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr' : r = 0 := by omega
    subst hr'
    have htop_eq : (c.1 (Fin.last k)).1 = ⊤ := by
      apply Finpartition.ext
      ext B
      simp only [iff_iff_eq]
      have h1 : B ∉ (c.1 (Fin.last k)).1.parts := fun hB =>
        (c.1 (Fin.last k)).1.ne_bot hB (Finset.eq_empty_of_isEmpty B)
      have h2 : B ∉ (⊤ : SetPart 0).parts := fun hB =>
        (⊤ : SetPart 0).ne_bot hB (Finset.eq_empty_of_isEmpty B)
      exact propext ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    exact (c.1 (Fin.last k)).2 htop_eq
  have htop_card_ge : 1 ≤ (⊤ : SetPart r).parts.card := by
    obtain ⟨B, hB, _⟩ := (⊤ : SetPart r).exists_mem (Finset.mem_univ (⟨0, hr_pos⟩ : Fin r))
    exact Finset.card_pos.mpr ⟨B, hB⟩
  have htop_card : (⊤ : SetPart r).parts.card ≤ 1 := by
    calc (⊤ : SetPart r).parts.card
        ≤ ({Finset.univ} : Finset (Finset (Fin r))).card :=
          Finset.card_le_card (Finpartition.parts_top_subset Finset.univ)
      _ = 1 := Finset.card_singleton _
  have hlast_card : 2 ≤ (c.1 (Fin.last k)).1.parts.card := by
    have hlt : (c.1 (Fin.last k)).1 < (⊤ : SetPart r) := lt_top_iff_ne_top.mpr (c.1 (Fin.last k)).2
    have := setPart_card_lt_of_lt hlt
    omega
  have hstep : ∀ m : ℕ, (hm : m ≤ k) →
      (c.1 (Fin.last k)).1.parts.card + m ≤ (c.1 ⟨k - m, by omega⟩).1.parts.card := by
    intro m
    induction m with
    | zero => intro _; simp [Fin.last]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have hlt : (c.1 ⟨k - (m + 1), by omega⟩).1 < (c.1 ⟨k - m, by omega⟩).1 :=
        c.2 (Fin.lt_def.mpr (by dsimp; omega))
      have h2 := setPart_card_lt_of_lt hlt
      omega
  have h0 := hstep k (le_refl k)
  have hle_r : (c.1 0).1.parts.card ≤ r := by
    have h := Finpartition.card_parts_le_card (c.1 0).1
    simpa [Fintype.card_fin] using h
  have h0eq : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
  rw [h0eq] at h0
  omega

/-- For `r ≥ 1`, `C^{j-1}(D)` vanishes (`Subsingleton`) for all shifted degrees `j > r - 1`. -/
lemma partDiagram_cochainSpace_subsingleton {S : Type*} [CommRing S] {r : ℕ}
    (D : PartDiagram S r) {j : ℕ} (hj : r ≤ j) (hr : 1 ≤ r) :
    Subsingleton (D.toPosetDiagram.cochainSpace j) := by
  cases j with
  | zero => omega
  | succ k =>
    have hempty : IsEmpty (StrictChainP (ProperSetPart r) k) :=
      strictChain_properSetPart_isEmpty (by omega)
    exact ⟨fun _ _ => funext fun c => hempty.elim c⟩

/-- **Lemma 6 (`lem:punctured`) of `paper.tex`**:
For `r ≥ 2` (`d = r - 1`) and any `D : PartDiagram S r` that satisfies stratum collapse at a
proper partition `σ : ProperSetPart r` (i.e. `D.map (inf_le_left : π ⊓ σ.1 ≤ π)` is bijective
for every `π : SetPart r`), the augmented partition-chain complex `C^•(D)` is contractible and
hence exact in EVERY degree:
1. `δ_0 : C^{-1} → C^0` is injective,
2. `ker (δ_{j+1}) = range (δ_j)` for every `j : ℕ`, and
3. `δ_{d-1} : C^{d-2} → C^{d-1}` is surjective! -/
theorem punctured_exactness_of_stratum_collapse {S : Type*} [CommRing S] {r : ℕ} (hr : 2 ≤ r)
    (D : PartDiagram S r) (σ : ProperSetPart r)
    (hcollapse : ∀ π : SetPart r, Function.Bijective (D.map (inf_le_left : π ⊓ σ.1 ≤ π))) :
    Function.Injective (D.toPosetDiagram.diff 0) ∧
    (∀ j : ℕ, LinearMap.ker (D.toPosetDiagram.diff (j + 1)) =
      LinearMap.range (D.toPosetDiagram.diff j)) ∧
    Function.Surjective (D.toPosetDiagram.diff (r - 2)) := by
  let f : ProperSetPart r → ProperSetPart r := fun π =>
    ⟨π.1 ⊓ σ.1, fun htop => σ.2 (top_le_iff.mp (le_trans (le_of_eq htop.symm) inf_le_right))⟩
  have hf_mono : Monotone f := fun _ _ h => inf_le_inf_right σ.1 h
  have hf_le : ∀ π : ProperSetPart r, f π ≤ π := fun π => (inf_le_left : π.1 ⊓ σ.1 ≤ π.1)
  have hf_top : ∀ π : ProperSetPart r, f π ≤ σ := fun π => (inf_le_right : π.1 ⊓ σ.1 ≤ σ.1)
  have hf_id : ∀ π : ProperSetPart r, π ≤ σ → f π = π := fun π h =>
    Subtype.ext (inf_eq_left.mpr h)
  have hbij : ∀ π : ProperSetPart r, Function.Bijective (D.toPosetDiagram.map (hf_le π)) :=
    fun π => hcollapse π.1
  have haug_bij : Function.Bijective (D.toPosetDiagram.aug σ) := by
    have htop := hcollapse ⊤
    have heq : (⊤ : SetPart r) ⊓ σ.1 = σ.1 := top_inf_eq σ.1
    change Function.Bijective (D.map (le_top : σ.1 ≤ ⊤))
    have htr : ∀ (τ : SetPart r) (hτ : τ = σ.1) (hle : τ ≤ ⊤),
        Function.Bijective (D.map hle) → Function.Bijective (D.map (le_top : σ.1 ≤ ⊤)) := by
      rintro τ rfl hle h; exact h
    exact htr ((⊤ : SetPart r) ⊓ σ.1) heq inf_le_left htop
  obtain ⟨H, hH0, hHsucc⟩ := poset_contractible_of_retraction D.toPosetDiagram σ f
    hf_mono hf_le hf_top hf_id hbij haug_bij
  refine ⟨?_, ?_, ?_⟩
  · -- Injectivity of `δ_0`:
    intro a b hab
    have := congrArg (H 0) hab
    have ha := LinearMap.congr_fun hH0 a
    have hb := LinearMap.congr_fun hH0 b
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at ha hb
    rw [← ha, ← hb, this]
  · -- Exactness at `j + 1`: `ker (δ_{j+1}) = range (δ_j)`.
    intro j
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      have h1 := LinearMap.congr_fun (hHsucc j) x
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hx, map_zero,
        add_zero] at h1
      exact ⟨H j x, h1⟩
    · rintro x ⟨y, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun (D.toPosetDiagram.diff_comp_diff j) y
  · -- Surjectivity of `δ_{r - 2}` onto `C^{r - 1}` (since `C^r = 0`).
    intro y
    have hsub : Subsingleton (D.toPosetDiagram.cochainSpace r) :=
      partDiagram_cochainSpace_subsingleton D (le_refl r) (by omega)
    have hker : y ∈ LinearMap.ker (D.toPosetDiagram.diff (r - 2 + 1)) := by
      rw [LinearMap.mem_ker]
      have hidx : r - 2 + 1 + 1 = r := by omega
      have hsub' : Subsingleton (D.toPosetDiagram.cochainSpace (r - 2 + 1 + 1)) := by
        rw [hidx]; exact hsub
      exact Subsingleton.elim _ _
    have h1 := LinearMap.congr_fun (hHsucc (r - 2)) y
    rw [LinearMap.mem_ker] at hker
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hker, map_zero,
      add_zero] at h1
    exact ⟨H (r - 2) y, h1⟩

end Dolega
