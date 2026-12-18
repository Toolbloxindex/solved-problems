module

public import PFRShear.KLPenalty
public import PFRShear.ChainLift

/-!
# Modulus Four Factorization and Exact Type-Class Equality

This module proves the two remaining results of Section 6 of the paper:

1. **Modulus four factorization (`b(4) ≤ 2 b + 6`)**:
   Any binary difference cap `IsDiffCap 2 b` implies both `IsDiffCap 4 (2 * b + 6)` and
   `IsSumCap 4 (2 * b + 6)` (in particular `b = 11/2` gives `b(4) ≤ 17`, covering `2 K^18`).

2. **Exact type-class equality (`c_KL,-(m) = B(m)`, `c_KL,+(m) = B_+(m)`,
   `c_KL(m) = max(B(m), B_+(m))`)**:
   Using multinomial type classes `A_N ⊆ G^N` with the elementary mode-dominance bound
   `log_2 |A_N| ≥ N H(P) - |G| log_2 (N + 1)`, the chain lift `F^[N]`, and rational
   approximation on the simplex, every KL cap `IsKLDiffCap m b` (resp. `IsKLSumCap m b`)
   implies the corresponding diagonal penalty cap `IsDiffCap m b` (resp. `IsSumCap m b`).
-/

@[expose] public section

namespace PFRShear

open scoped BigOperators
open Finset

/-! ## Section 1: Auxiliary Entropy and Homomorphism Lemmas -/

section AuxEntropy

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

lemma shannonH_le_fst_add_snd {α β : Type*} [Fintype α] [Fintype β] (J : FinLaw (α × β)) :
    shannonH J ≤ shannonH J.fst + shannonH J.snd := by
  have h := mutInfo_nonneg J
  unfold mutInfo at h
  linarith

lemma condH_le_fst {α β : Type*} [Fintype α] [Fintype β] (J : FinLaw (α × β)) :
    condH J ≤ shannonH J.fst := by
  have h := mutInfo_nonneg J
  unfold mutInfo at h
  rw [condH_eq_sub]
  linarith

lemma shannonH_map_eq_of_inj {α β : Type*} [Fintype α] [Fintype β]
    (X : FinLaw α) (f : α → β) (hf : Function.Injective f) :
    shannonH (X.map f) = shannonH X := by
  classical
  have hne : Nonempty α := by
    by_contra hemp
    have _ : IsEmpty α := not_nonempty_iff.mp hemp
    have h1 := X.sum_eq_one
    simp at h1
  exact shannonH_map_eq_self_of_bij X f (Function.invFun f) (Function.leftInverse_invFun hf)

lemma shannonH_map_convAdd_eq (f : G →+ H) (X Y : FinLaw G) :
    (X.convAdd Y).map f = (X.map f).convAdd (Y.map f) := by
  unfold FinLaw.convAdd
  rw [FinLaw.map_comp, ← FinLaw.map_prod_map, FinLaw.map_comp]
  congr 1; funext p; exact map_add f p.1 p.2

lemma shannonH_map_convSub_eq (f : G →+ H) (X Y : FinLaw G) :
    (X.convSub Y).map f = (X.map f).convSub (Y.map f) := by
  unfold FinLaw.convSub
  rw [FinLaw.map_comp, ← FinLaw.map_prod_map, FinLaw.map_comp]
  congr 1; funext p; exact map_sub f p.1 p.2

lemma shannonH_map_convSub_sub_le (f : G →+ H) (X Y : FinLaw G) :
    shannonH ((X.map f).convSub (Y.map f)) - shannonH (X.map f) ≤
      shannonH (X.convSub Y) - shannonH X := by
  rw [← shannonH_map_convSub_eq, FinLaw.convSub_eq_convAdd_neg]
  exact shannonH_map_convAdd_sub_le f X Y.neg

lemma shannonH_le_convSub_left (X Y : FinLaw G) :
    shannonH X ≤ shannonH (X.convSub Y) := by
  rw [FinLaw.convSub_eq_convAdd_neg]
  exact shannonH_le_convAdd_left X Y.neg

lemma shannonH_convAdd_self_le_two_convSub (X : FinLaw G) :
    shannonH (X.convAdd X) - shannonH X ≤ 2 * (shannonH (X.convSub X) - shannonH X) := by
  let Ω : FinLaw ((G × G) × G) := (X.prod X).prod X
  let S : ((G × G) × G) → G × G := fun t => (t.1.1 - t.2, t.1.2)
  let T : ((G × G) × G) → G × G := fun t => (t.1.2 - t.2, t.1.1)
  let W : ((G × G) × G) → G := fun t => t.1.1 + t.1.2 - t.2
  have hsub := common_function_submod Ω S T W
    (fun p => p.1 + p.2) (fun p => p.1 + p.2)
    (fun t => by simp only [S, W]; abel)
    (fun t => by simp only [T, W]; abel)
  have hST : shannonH (Ω.map (fun t => (S t, T t))) = 3 * shannonH X := by
    have hbij : shannonH (Ω.map (fun t => (S t, T t))) = shannonH Ω :=
      shannonH_map_eq_self_of_bij Ω _
        (fun q => ((q.2.2, q.1.2), q.2.2 - q.1.1))
        (fun ⟨⟨x₁, x₂⟩, x₃⟩ => by
          refine Prod.ext (Prod.ext rfl rfl) ?_
          dsimp only [S, T]; abel)
    rw [hbij, shannonH_prod, shannonH_prod]; ring
  have hS : shannonH (Ω.map S) = shannonH (X.convSub X) + shannonH X := by
    let eS : ((G × G) × G) ≃ ((G × G) × G) :=
      { toFun := fun t => ((t.1.1, t.2), t.1.2)
        invFun := fun t => ((t.1.1, t.2), t.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heS : Ω.map eS = (X.prod X).prod X := by
      ext ⟨⟨a, b⟩, c⟩
      rw [FinLaw.map_p_of_equiv]
      change (X.p a * X.p c) * X.p b = (X.p a * X.p b) * X.p c
      ring
    have hmap : Ω.map S = (Ω.map eS).map (fun t => (t.1.1 - t.1.2, t.2)) := by
      rw [FinLaw.map_comp]; rfl
    rw [hmap, heS]
    have hprod := FinLaw.map_prod_map (X.prod X) X (fun p : G × G => p.1 - p.2) id
    rw [FinLaw.map_id] at hprod
    change shannonH (((X.prod X).prod X).map (Prod.map (fun p : G × G => p.1 - p.2) id)) = _
    rw [hprod, shannonH_prod]; rfl
  have hT : shannonH (Ω.map T) = shannonH (X.convSub X) + shannonH X := by
    let eT : ((G × G) × G) ≃ ((G × G) × G) :=
      { toFun := fun t => ((t.1.2, t.2), t.1.1)
        invFun := fun t => ((t.2, t.1.1), t.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heT : Ω.map eT = (X.prod X).prod X := by
      ext ⟨⟨a, b⟩, c⟩
      rw [FinLaw.map_p_of_equiv]
      change (X.p c * X.p a) * X.p b = (X.p a * X.p b) * X.p c
      ring
    have hmap : Ω.map T = (Ω.map eT).map (fun t => (t.1.1 - t.1.2, t.2)) := by
      rw [FinLaw.map_comp]; rfl
    rw [hmap, heT]
    have hprod := FinLaw.map_prod_map (X.prod X) X (fun p : G × G => p.1 - p.2) id
    rw [FinLaw.map_id] at hprod
    change shannonH (((X.prod X).prod X).map (Prod.map (fun p : G × G => p.1 - p.2) id)) = _
    rw [hprod, shannonH_prod]; rfl
  have hW : Ω.map W = (X.convAdd X).convSub X := by
    unfold FinLaw.convAdd FinLaw.convSub Ω W
    have hprod := FinLaw.map_prod_map (X.prod X) X (fun p : G × G => p.1 + p.2) id
    rw [FinLaw.map_id] at hprod
    rw [← hprod, FinLaw.map_comp]; rfl
  have hle : shannonH (X.convAdd X) ≤ shannonH (Ω.map W) := by
    rw [hW]; exact shannonH_le_convSub_left (X.convAdd X) X
  rw [hST, hS, hT] at hsub
  linarith

/-- For any independent `X₁, X₂ ~ X`, `H(X₁ + 2 • X₂) - H(X) ≤ 3 * (H(X + X') - H(X))`. -/
lemma shannonH_add_two_smul_le_sum (X : FinLaw G) :
    shannonH (X.convAdd (X.map (fun x => (2 : ℕ) • x))) - shannonH X ≤
      3 * (shannonH (X.convAdd X) - shannonH X) := by
  let Ω : FinLaw ((G × G) × G) := (X.prod X).prod X
  let A : ((G × G) × G) → G × G := fun t => (t.1.1 + t.1.2, t.1.2 + t.2)
  let B : ((G × G) × G) → G × G := fun t => (t.1.1 + t.2, t.1.2)
  let W : ((G × G) × G) → G := fun t => t.1.1 + (2 : ℕ) • t.1.2 + t.2
  have hsub := common_function_submod Ω A B W
    (fun p => p.1 + p.2) (fun p => p.1 + (2 : ℕ) • p.2)
    (fun t => by simp only [A, W, two_nsmul]; abel)
    (fun t => by simp only [B, W, two_nsmul]; abel)
  have hAB : shannonH (Ω.map (fun t => (A t, B t))) = 3 * shannonH X := by
    have hbij : shannonH (Ω.map (fun t => (A t, B t))) = shannonH Ω :=
      shannonH_map_eq_self_of_bij Ω _
        (fun q => ((q.1.1 - q.2.2, q.2.2), q.1.2 - q.2.2))
        (fun ⟨⟨x₁, x₂⟩, x₃⟩ => by
          refine Prod.ext (Prod.ext ?_ rfl) ?_
          · dsimp only [A, B]; abel
          · dsimp only [A, B]; abel)
    rw [hbij, shannonH_prod, shannonH_prod]; ring
  have hA : shannonH (Ω.map A) ≤ 2 * shannonH (X.convAdd X) := by
    have h1 := shannonH_le_fst_add_snd (Ω.map A)
    have hfst : (Ω.map A).fst = X.convAdd X := by
      have hm : (Ω.map A).fst = ((X.prod X).prod X).fst.map (fun p => p.1 + p.2) := by
        unfold FinLaw.fst Ω A; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      rw [hm, FinLaw.prod_fst]; rfl
    have hsnd : (Ω.map A).snd = X.convAdd X := by
      let e : ((G × G) × G) ≃ (G × (G × G)) :=
        { toFun := fun t => (t.1.1, (t.1.2, t.2))
          invFun := fun t => ((t.1, t.2.1), t.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have he : Ω.map e = X.prod (X.prod X) := by
        ext ⟨a, b, c⟩
        rw [FinLaw.map_p_of_equiv]
        change (X.p a * X.p b) * X.p c = X.p a * (X.p b * X.p c)
        ring
      have hm : (Ω.map A).snd = (Ω.map e).snd.map (fun p => p.1 + p.2) := by
        unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp, FinLaw.map_comp]; rfl
      rw [hm, he, FinLaw.prod_snd]; rfl
    rw [hfst, hsnd] at h1; linarith
  have hB : shannonH (Ω.map B) = shannonH (X.convAdd X) + shannonH X := by
    let eB : ((G × G) × G) ≃ ((G × G) × G) :=
      { toFun := fun t => ((t.1.1, t.2), t.1.2)
        invFun := fun t => ((t.1.1, t.2), t.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heB : Ω.map eB = (X.prod X).prod X := by
      ext ⟨⟨a, b⟩, c⟩
      rw [FinLaw.map_p_of_equiv]
      change (X.p a * X.p c) * X.p b = (X.p a * X.p b) * X.p c
      ring
    have hmap : Ω.map B = (Ω.map eB).map (fun t => (t.1.1 + t.1.2, t.2)) := by
      rw [FinLaw.map_comp]; rfl
    rw [hmap, heB]
    have hprod := FinLaw.map_prod_map (X.prod X) X (fun p : G × G => p.1 + p.2) id
    rw [FinLaw.map_id] at hprod
    change shannonH (((X.prod X).prod X).map (Prod.map (fun p : G × G => p.1 + p.2) id)) = _
    rw [hprod, shannonH_prod]; rfl
  have hW : Ω.map W = (X.convAdd (X.map (fun x => (2 : ℕ) • x))).convAdd X := by
    unfold FinLaw.convAdd Ω W
    have h1 : (X.prod X).map (fun p : G × G => p.1 + (2 : ℕ) • p.2) =
        (X.prod (X.map (fun x => (2 : ℕ) • x))).map (fun p : G × G => p.1 + p.2) := by
      have hm := FinLaw.map_prod_map X X id (fun x => (2 : ℕ) • x)
      rw [FinLaw.map_id] at hm
      rw [← hm, FinLaw.map_comp]; rfl
    have hprod := FinLaw.map_prod_map (X.prod X) X (fun p : G × G => p.1 + (2 : ℕ) • p.2) id
    rw [FinLaw.map_id, h1] at hprod
    rw [← hprod, FinLaw.map_comp]; rfl
  have hle : shannonH (X.convAdd (X.map (fun x => (2 : ℕ) • x))) ≤ shannonH (Ω.map W) := by
    rw [hW]; exact shannonH_le_convAdd_left _ _
  rw [hAB, hB] at hsub
  linarith

/-- For any independent `X₁, X₂ ~ X`, `H(X₁ + 2 • X₂) - H(X) ≤ 4 * (H(X - X') - H(X))`. -/
lemma shannonH_add_two_smul_le_diff (X : FinLaw G) :
    shannonH (X.convAdd (X.map (fun x => (2 : ℕ) • x))) - shannonH X ≤
      4 * (shannonH (X.convSub X) - shannonH X) := by
  let Ω : FinLaw ((G × G) × G) := (X.prod X).prod X
  let A : ((G × G) × G) → G × G := fun t => (t.1.1 + t.1.2, t.1.2 - t.2)
  let B : ((G × G) × G) → G × G := fun t => (t.1.1 - t.2, t.1.2)
  let W : ((G × G) × G) → G := fun t => t.1.1 + (2 : ℕ) • t.1.2 - t.2
  have hsub := common_function_submod Ω A B W
    (fun p => p.1 + p.2) (fun p => p.1 + (2 : ℕ) • p.2)
    (fun t => by simp only [A, W, two_nsmul]; abel)
    (fun t => by simp only [B, W, two_nsmul]; abel)
  have hAB : shannonH (Ω.map (fun t => (A t, B t))) = 3 * shannonH X := by
    have hbij : shannonH (Ω.map (fun t => (A t, B t))) = shannonH Ω :=
      shannonH_map_eq_self_of_bij Ω _
        (fun q => ((q.1.1 - q.2.2, q.2.2), q.2.2 - q.1.2))
        (fun ⟨⟨x₁, x₂⟩, x₃⟩ => by
          refine Prod.ext (Prod.ext ?_ rfl) ?_
          · dsimp only [A, B]; abel
          · dsimp only [A, B]; abel)
    rw [hbij, shannonH_prod, shannonH_prod]; ring
  have hA : shannonH (Ω.map A) ≤ shannonH (X.convAdd X) + shannonH (X.convSub X) := by
    have h1 := shannonH_le_fst_add_snd (Ω.map A)
    have hfst : (Ω.map A).fst = X.convAdd X := by
      have hm : (Ω.map A).fst = ((X.prod X).prod X).fst.map (fun p => p.1 + p.2) := by
        unfold FinLaw.fst Ω A; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      rw [hm, FinLaw.prod_fst]; rfl
    have hsnd : (Ω.map A).snd = X.convSub X := by
      let e : ((G × G) × G) ≃ (G × (G × G)) :=
        { toFun := fun t => (t.1.1, (t.1.2, t.2))
          invFun := fun t => ((t.1, t.2.1), t.2.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have he : Ω.map e = X.prod (X.prod X) := by
        ext ⟨a, b, c⟩
        rw [FinLaw.map_p_of_equiv]
        change (X.p a * X.p b) * X.p c = X.p a * (X.p b * X.p c)
        ring
      have hm : (Ω.map A).snd = (Ω.map e).snd.map (fun p => p.1 - p.2) := by
        unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp, FinLaw.map_comp]; rfl
      rw [hm, he, FinLaw.prod_snd]; rfl
    rw [hfst, hsnd] at h1; linarith
  have hB : shannonH (Ω.map B) = shannonH (X.convSub X) + shannonH X := by
    let eB : ((G × G) × G) ≃ ((G × G) × G) :=
      { toFun := fun t => ((t.1.1, t.2), t.1.2)
        invFun := fun t => ((t.1.1, t.2), t.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have heB : Ω.map eB = (X.prod X).prod X := by
      ext ⟨⟨a, b⟩, c⟩
      rw [FinLaw.map_p_of_equiv]
      change (X.p a * X.p c) * X.p b = (X.p a * X.p b) * X.p c
      ring
    have hmap : Ω.map B = (Ω.map eB).map (fun t => (t.1.1 - t.1.2, t.2)) := by
      rw [FinLaw.map_comp]; rfl
    rw [hmap, heB]
    have hprod := FinLaw.map_prod_map (X.prod X) X (fun p : G × G => p.1 - p.2) id
    rw [FinLaw.map_id] at hprod
    change shannonH (((X.prod X).prod X).map (Prod.map (fun p : G × G => p.1 - p.2) id)) = _
    rw [hprod, shannonH_prod]; rfl
  have hW : Ω.map W = (X.convAdd (X.map (fun x => (2 : ℕ) • x))).convSub X := by
    unfold FinLaw.convAdd FinLaw.convSub Ω W
    have h1 : (X.prod X).map (fun p : G × G => p.1 + (2 : ℕ) • p.2) =
        (X.prod (X.map (fun x => (2 : ℕ) • x))).map (fun p : G × G => p.1 + p.2) := by
      have hm := FinLaw.map_prod_map X X id (fun x => (2 : ℕ) • x)
      rw [FinLaw.map_id] at hm
      rw [← hm, FinLaw.map_comp]; rfl
    have hprod := FinLaw.map_prod_map (X.prod X) X (fun p : G × G => p.1 + (2 : ℕ) • p.2) id
    rw [FinLaw.map_id, h1] at hprod
    rw [← hprod, FinLaw.map_comp]; rfl
  have hle : shannonH (X.convAdd (X.map (fun x => (2 : ℕ) • x))) ≤ shannonH (Ω.map W) := by
    rw [hW]; exact shannonH_le_convSub_left _ _
  have hsum_le := shannonH_convAdd_self_le_two_convSub X
  rw [hAB, hB] at hsub
  linarith

end AuxEntropy

/-! ## Section 2: Modulus-Four Factorization (`b(4) ≤ 2 b + 6`) -/

section Mod4Factorization

open Classical

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Quotient-lifting an admissible penalty along a subgroup `H ≤ K ≤ G`:
    every probability law `U` on `K ⧸ H_K` lifts uniformly across cosets of `H` inside `K ⊆ G`,
    producing a two-sided-admissible penalty on `K ⧸ H_K` whose subgroup minimum is at least
    `penMinSubgroup F`. -/
private noncomputable def liftLawFromQuot
    (K : AddSubgroup G) (H : AddSubgroup K) (U : FinLaw (K ⧸ H)) : FinLaw G :=
  let uH : FinLaw H := FinLaw.uniform Finset.univ Finset.univ_nonempty
  (U.prod uH).map (fun qh => ((Quotient.out qh.1 + (qh.2 : K) : K) : G))

private lemma liftLawFromQuot_p (K : AddSubgroup G) (H : AddSubgroup K)
    (U : FinLaw (K ⧸ H)) (g : G) :
    (liftLawFromQuot K H U).p g =
      if hg : g ∈ K then U.p (QuotientAddGroup.mk ⟨g, hg⟩) * (Fintype.card H : ℝ)⁻¹ else 0 := by
  unfold liftLawFromQuot
  dsimp only
  rw [FinLaw.map_p]
  split_ifs with hg
  · set q₀ : K ⧸ H := QuotientAddGroup.mk ⟨g, hg⟩
    have hdiff' : (⟨g, hg⟩ : K) - Quotient.out q₀ ∈ H := by
      have hq : (QuotientAddGroup.mk (Quotient.out q₀) : K ⧸ H) = QuotientAddGroup.mk ⟨g, hg⟩ :=
        QuotientAddGroup.out_eq' q₀
      rw [QuotientAddGroup.eq] at hq
      rwa [neg_add_eq_sub] at hq
    set h₀ : H := ⟨⟨g, hg⟩ - Quotient.out q₀, hdiff'⟩
    have hfilt : Finset.univ.filter (fun qh : (K ⧸ H) × H =>
        ((Quotient.out qh.1 + (qh.2 : K) : K) : G) = g) = {(q₀, h₀)} := by
      ext ⟨q, h⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro heq
        have heqK : Quotient.out q + (h : K) = ⟨g, hg⟩ := Subtype.ext heq
        have hq_eq : q = q₀ := by
          have := congrArg (QuotientAddGroup.mk (s := H)) heqK
          rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq' q,
            (QuotientAddGroup.eq_zero_iff (h : K)).mpr h.2, add_zero] at this
          exact this
        subst hq_eq
        refine ⟨rfl, Subtype.ext ?_⟩
        change (h : K) = ⟨g, hg⟩ - Quotient.out q₀
        exact eq_sub_of_add_eq' heqK
      · rintro ⟨rfl, rfl⟩
        change ((Quotient.out q₀ + (⟨g, hg⟩ - Quotient.out q₀) : K) : G) = g
        simp
    rw [hfilt, Finset.sum_singleton]
    change U.p q₀ * (FinLaw.uniform Finset.univ Finset.univ_nonempty).p h₀ = _
    rw [FinLaw.uniform_p]
    simp [Finset.card_univ]
  · refine Finset.sum_eq_zero (fun qh hqh => ?_)
    rw [Finset.mem_filter] at hqh
    exfalso
    exact hg (hqh.2 ▸ ((Quotient.out qh.1 : K) + (qh.2 : K)).2)

private lemma liftLawFromQuot_translate (K : AddSubgroup G) (H : AddSubgroup K)
    (U : FinLaw (K ⧸ H)) (a : K ⧸ H) :
    liftLawFromQuot K H (U.translate a) =
      (liftLawFromQuot K H U).translate ((Quotient.out a : K) : G) := by
  ext g
  rw [FinLaw.translate_p, liftLawFromQuot_p, liftLawFromQuot_p]
  have hmem : g - ((Quotient.out a : K) : G) ∈ K ↔ g ∈ K := by
    constructor
    · intro h
      have h2 := K.add_mem h (Quotient.out a).2
      simpa using h2
    · intro h
      exact K.sub_mem h (Quotient.out a).2
  by_cases hg : g ∈ K
  · have hg' : g - ((Quotient.out a : K) : G) ∈ K := hmem.mpr hg
    simp only [hg, hg', ↓reduceDIte, FinLaw.translate_p]
    congr 2
    have hsub : (⟨g - ((Quotient.out a : K) : G), hg'⟩ : K) = ⟨g, hg⟩ - Quotient.out a :=
      Subtype.ext rfl
    rw [hsub, QuotientAddGroup.mk_sub, QuotientAddGroup.out_eq' a]
  · have hg' : g - ((Quotient.out a : K) : G) ∉ K := fun h => hg (hmem.mp h)
    simp only [hg, hg', ↓reduceDIte]

private lemma shannonH_liftLawFromQuot (K : AddSubgroup G) (H : AddSubgroup K)
    (U : FinLaw (K ⧸ H)) :
    shannonH (liftLawFromQuot K H U) = shannonH U + Real.logb 2 (Fintype.card H : ℝ) := by
  let uH : FinLaw H := FinLaw.uniform Finset.univ Finset.univ_nonempty
  have hinj : Function.Injective
      (fun qh : (K ⧸ H) × H => ((Quotient.out qh.1 + (qh.2 : K) : K) : G)) := by
    rintro ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ heq
    have heqK : Quotient.out q₁ + (h₁ : K) = Quotient.out q₂ + (h₂ : K) := Subtype.ext heq
    have hq : q₁ = q₂ := by
      have := congrArg (QuotientAddGroup.mk (s := H)) heqK
      simp only [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
        (QuotientAddGroup.eq_zero_iff _).mpr h₁.2,
        (QuotientAddGroup.eq_zero_iff _).mpr h₂.2, add_zero] at this
      exact this
    subst hq
    exact Prod.ext rfl (Subtype.ext (add_left_cancel heqK))
  unfold liftLawFromQuot
  dsimp only
  rw [shannonH_map_eq_of_inj (U.prod uH) _ hinj, shannonH_prod, shannonH_uniform]
  simp [Finset.card_univ]

private noncomputable def liftPenaltyToQuot (F : AdmissiblePenalty G)
    (K : AddSubgroup G) (H : AddSubgroup K) : AdmissiblePenalty (K ⧸ H) where
  val := fun U => F.val (liftLawFromQuot K H U)
  translate_inv := fun U a => by
    rw [liftLawFromQuot_translate, F.translate_inv]
  admissible := fun {γ} _ J => by
    let uH : FinLaw H := FinLaw.uniform Finset.univ Finset.univ_nonempty
    let Jtilde : FinLaw (G × γ) :=
      (J.prod uH).map (fun qch => (((Quotient.out qch.1.1 + (qch.2 : K) : K) : G), qch.1.2))
    have hfst : Jtilde.fst = liftLawFromQuot K H J.fst := by
      have hm := FinLaw.map_prod_map J uH Prod.fst id
      rw [FinLaw.map_id] at hm
      change ((J.prod uH).map (fun qch => (((Quotient.out qch.1.1 + (qch.2 : K) : K) : G), qch.1.2))).map Prod.fst =
        ((J.map Prod.fst).prod uH).map (fun qh => ((Quotient.out qh.1 + (qh.2 : K) : K) : G))
      rw [FinLaw.map_comp, ← hm, FinLaw.map_comp]; rfl
    have hsnd : Jtilde.snd = J.snd := by
      have h1 : Jtilde.snd = (J.prod uH).fst.map Prod.snd := by
        unfold Jtilde FinLaw.snd FinLaw.fst
        rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      rw [h1, FinLaw.prod_fst]; rfl
    have hcond : ∀ c : γ, 0 < J.snd.p c → Jtilde.condSnd c = liftLawFromQuot K H (J.condSnd c) := by
      intro c hc
      have hc' : 0 < Jtilde.snd.p c := by rwa [hsnd]
      ext g
      rw [Jtilde.condSnd_p_of_pos hc', hsnd, liftLawFromQuot_p]
      have hJp : Jtilde.p (g, c) =
          if hg : g ∈ K then J.p (QuotientAddGroup.mk ⟨g, hg⟩, c) * (Fintype.card H : ℝ)⁻¹ else 0 := by
        unfold Jtilde
        rw [FinLaw.map_p]
        split_ifs with hg
        · set q₀ : K ⧸ H := QuotientAddGroup.mk ⟨g, hg⟩
          have hdiff' : (⟨g, hg⟩ : K) - Quotient.out q₀ ∈ H := by
            have hq : (QuotientAddGroup.mk (Quotient.out q₀) : K ⧸ H) = QuotientAddGroup.mk ⟨g, hg⟩ :=
              QuotientAddGroup.out_eq' q₀
            rw [QuotientAddGroup.eq] at hq
            rwa [neg_add_eq_sub] at hq
          set h₀ : H := ⟨⟨g, hg⟩ - Quotient.out q₀, hdiff'⟩
          have hfilt : Finset.univ.filter (fun qch : ((K ⧸ H) × γ) × H =>
              (((Quotient.out qch.1.1 + (qch.2 : K) : K) : G), qch.1.2) = (g, c)) =
              {((q₀, c), h₀)} := by
            ext ⟨⟨q, c'⟩, h⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Prod.mk.injEq]
            constructor
            · rintro ⟨heq, rfl⟩
              have heqK : Quotient.out q + (h : K) = ⟨g, hg⟩ := Subtype.ext heq
              have hq_eq : q = q₀ := by
                have := congrArg (QuotientAddGroup.mk (s := H)) heqK
                rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq' q,
                  (QuotientAddGroup.eq_zero_iff (h : K)).mpr h.2, add_zero] at this
                exact this
              subst hq_eq
              refine ⟨⟨rfl, rfl⟩, Subtype.ext ?_⟩
              change (h : K) = ⟨g, hg⟩ - Quotient.out q₀
              exact eq_sub_of_add_eq' heqK
            · rintro ⟨⟨rfl, rfl⟩, rfl⟩
              exact ⟨by change ((Quotient.out q₀ + (⟨g, hg⟩ - Quotient.out q₀) : K) : G) = g; simp, rfl⟩
          rw [hfilt, Finset.sum_singleton]
          change J.p (q₀, c) * uH.p h₀ = _
          rw [FinLaw.uniform_p]
          simp [Finset.card_univ]
        · refine Finset.sum_eq_zero (fun qch hqch => ?_)
          rw [Finset.mem_filter] at hqch
          exfalso
          exact hg ((Prod.mk.inj hqch.2).1 ▸ ((Quotient.out qch.1.1 : K) + (qch.2 : K)).2)
      rw [hJp]
      split_ifs with hg
      · rw [J.condSnd_p_of_pos hc]; ring
      · simp
    have hcondVal : (∑ c : γ, J.snd.p c * F.val (liftLawFromQuot K H (J.condSnd c))) =
        ∑ c : γ, Jtilde.snd.p c * F.val (Jtilde.condSnd c) := by
      rw [hsnd]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rcases eq_or_lt_of_le (J.snd.nonneg c) with hc0 | hcpos
      · simp [← hc0]
      · rw [hcond c hcpos]
    have hmut : mutInfo Jtilde = mutInfo J := by
      have hinj : Function.Injective
          (fun qch : ((K ⧸ H) × γ) × H =>
            (((Quotient.out qch.1.1 + (qch.2 : K) : K) : G), qch.1.2)) := by
        rintro ⟨⟨q₁, c₁⟩, h₁⟩ ⟨⟨q₂, c₂⟩, h₂⟩ heq
        have ⟨heqG, hc⟩ := Prod.mk.inj heq
        subst hc
        have heqK : Quotient.out q₁ + (h₁ : K) = Quotient.out q₂ + (h₂ : K) := Subtype.ext heqG
        have hq : q₁ = q₂ := by
          have := congrArg (QuotientAddGroup.mk (s := H)) heqK
          simp only [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
            (QuotientAddGroup.eq_zero_iff _).mpr h₁.2,
            (QuotientAddGroup.eq_zero_iff _).mpr h₂.2, add_zero] at this
          exact this
        subst hq
        exact Prod.ext rfl (Subtype.ext (add_left_cancel heqK))
      have hHJ : shannonH Jtilde = shannonH J + Real.logb 2 (Fintype.card H : ℝ) := by
        unfold Jtilde
        rw [shannonH_map_eq_of_inj (J.prod uH) _ hinj, shannonH_prod, shannonH_uniform]
        simp [Finset.card_univ]
      unfold mutInfo
      rw [hfst, hsnd, hHJ, shannonH_liftLawFromQuot]; ring
    have hadm := F.admissible Jtilde
    rw [← hcondVal, hfst, hmut] at hadm
    exact hadm

private lemma penMinSubgroup_le_liftPenaltyToQuot (F : AdmissiblePenalty G)
    (K : AddSubgroup G) (H : AddSubgroup K) :
    penMinSubgroup F ≤ penMinSubgroup (liftPenaltyToQuot F K H) := by
  refine le_penMinSubgroup (fun S => ?_)
  let S_K : AddSubgroup K := S.comap (QuotientAddGroup.mk' H)
  let S_G : AddSubgroup G := S_K.map K.subtype
  have hcard : Fintype.card S_G = Fintype.card S * Fintype.card H := by
    have h1' : Fintype.card S_G = Fintype.card S_K :=
      (Fintype.card_congr (AddSubgroup.equivMapOfInjective S_K K.subtype Subtype.val_injective).toEquiv).symm
    have h2 : Fintype.card S_K = Fintype.card S * Fintype.card H := by
      let e : S × H ≃ S_K :=
        { toFun := fun sh => ⟨Quotient.out sh.1.1 + sh.2.1, by
            change QuotientAddGroup.mk (Quotient.out sh.1.1 + sh.2.1) ∈ S
            rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
              (QuotientAddGroup.eq_zero_iff sh.2.1).mpr sh.2.2, add_zero]
            exact sh.1.2⟩
          invFun := fun x =>
            (⟨QuotientAddGroup.mk x.1, x.2⟩,
             ⟨x.1 - Quotient.out (QuotientAddGroup.mk x.1 : K ⧸ H), by
                have hq : (QuotientAddGroup.mk (Quotient.out (QuotientAddGroup.mk x.1 : K ⧸ H)) : K ⧸ H) =
                    QuotientAddGroup.mk x.1 := QuotientAddGroup.out_eq' _
                rw [QuotientAddGroup.eq] at hq
                rwa [neg_add_eq_sub] at hq⟩)
          left_inv := fun ⟨⟨s, hs⟩, ⟨h, hh⟩⟩ => by
            apply Prod.ext
            · apply Subtype.ext
              simp only [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
                (QuotientAddGroup.eq_zero_iff h).mpr hh, add_zero]
            · apply Subtype.ext
              have hq : (QuotientAddGroup.mk (Quotient.out s + h) : K ⧸ H) = s := by
                rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
                  (QuotientAddGroup.eq_zero_iff h).mpr hh, add_zero]
              change Quotient.out s + h - Quotient.out (QuotientAddGroup.mk (Quotient.out s + h)) = h
              rw [hq]; abel
          right_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext
            simp }
      rw [← Fintype.card_prod]
      exact (Fintype.card_congr e).symm
    rw [h1', h2]
  have hlaw : liftLawFromQuot K H (FinLaw.uniformSubgroup S) = FinLaw.uniformSubgroup S_G := by
    ext g
    rw [liftLawFromQuot_p]
    simp only [FinLaw.uniformSubgroup, FinLaw.uniform_p, mem_subgroupFinset, card_subgroupFinset,
      Nat.card_eq_fintype_card]
    by_cases hg : g ∈ K
    · simp only [hg, ↓reduceDIte]
      have hiff : g ∈ S_G ↔ QuotientAddGroup.mk (⟨g, hg⟩ : K) ∈ S := by
        constructor
        · rintro ⟨x, hx, hxg⟩
          have hx' : x = ⟨g, hg⟩ := Subtype.ext hxg
          rwa [← hx']
        · intro hs
          exact ⟨⟨g, hg⟩, hs, rfl⟩
      by_cases hs : QuotientAddGroup.mk (⟨g, hg⟩ : K) ∈ S
      · have hgS : g ∈ S_G := hiff.mpr hs
        simp only [hs, hgS, ↓reduceIte, hcard, Nat.cast_mul, mul_inv]
      · have hgS : g ∉ S_G := fun h => hs (hiff.mp h)
        simp [hs, hgS]
    · have hgS : g ∉ S_G := by
        rintro ⟨x, _, rfl⟩
        exact hg x.2
      simp [hg, hgS]
  change penMinSubgroup F ≤ F.val (liftLawFromQuot K H (FinLaw.uniformSubgroup S))
  rw [hlaw]
  exact penMinSubgroup_le F S_G

/-- Core sign-parametric modulus-4 factorization theorem:
    for any binary difference cap `IsDiffCap 2 b` and any finite abelian group `G` killed by `4`,
    both the difference and sum diagonal penalty bounds hold with constant `2 * b + 6`. -/
private theorem mod4_factorization_sign {b : ℝ} (hb : IsDiffCap 2 b)
    (G : Type) [AddCommGroup G] [Fintype G] (ht4 : IsTorsion 4 G)
    (F : AdmissiblePenalty G) (X : FinLaw G) (useSum : Bool) :
    penMinSubgroup F - F.val X ≤
      (2 * b + 6) * (if useSum then ruzsaSum X X else ruzsaDiff X X) := by
  classical
  have hb0 : 0 ≤ b := isDiffCap_nonneg (by norm_num) hb
  set k : ℝ := if useSum then ruzsaSum X X else ruzsaDiff X X
  have hk_eq : k = (if useSum then shannonH (X.convAdd X) else shannonH (X.convSub X)) - shannonH X := by
    dsimp only [k]
    cases useSum <;> simp [ruzsaSum_self, ruzsaDiff_self]
  have hk0 : 0 ≤ k := by
    rw [hk_eq]; cases useSum
    · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [shannonH_le_convSub_left X X]
    · simp only [↓reduceIte]; linarith [shannonH_le_convAdd_left X X]
  -- Subgroup 2G (which is 2-torsion) and doubling homomorphism dbl : G →+ 2G
  let dblG : G →+ G := nsmulAddMonoidHom 2
  let twoG : AddSubgroup G := dblG.range
  have htwoG_tors : IsTorsion 2 twoG := by
    intro ⟨y, x, hx⟩
    apply Subtype.ext
    change (2 : ℕ) • y = 0
    rw [← hx]
    change (2 : ℕ) • ((2 : ℕ) • x) = 0
    rw [← mul_nsmul]
    exact ht4 x
  have htwo_neg' : ∀ y : twoG, -y = y := fun y => by
    have h : y + y = 0 := by simpa [two_nsmul] using htwoG_tors y
    exact neg_eq_iff_add_eq_zero.mpr h
  let dbl : G →+ twoG := dblG.rangeRestrict
  let Y : FinLaw twoG := X.map dbl
  let YG : FinLaw G := Y.map twoG.subtype
  have hYG_eq : YG = X.map (fun x => (2 : ℕ) • x) := by
    unfold YG Y; rw [FinLaw.map_comp]; rfl
  -- Homomorphism data processing: ruzsaDiff Y Y ≤ k
  have hY_neg : Y.neg = Y := by
    unfold FinLaw.neg
    have hfun : (fun y : twoG => -y) = id := funext htwo_neg'
    rw [hfun, FinLaw.map_id]
  have hY_sub_eq_add : Y.convSub Y = Y.convAdd Y := by
    rw [FinLaw.convSub_eq_convAdd_neg, hY_neg]
  have hdY_le : ruzsaDiff Y Y ≤ k := by
    rw [ruzsaDiff_self, hk_eq]
    cases useSum
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact shannonH_map_convSub_sub_le dbl X X
    · simp only [↓reduceIte]
      rw [hY_sub_eq_add]
      have h := shannonH_map_convAdd_sub_le dbl X X
      rwa [shannonH_map_convAdd_eq] at h
  -- Step 1: Apply binary one-law bound to Y ∈ twoG
  obtain ⟨H, hH⟩ := one_law_of_diffCap hb htwoG_tors Y
  let H_G : AddSubgroup G := H.map twoG.subtype
  have hH_card : Fintype.card H_G = Fintype.card H :=
    (Fintype.card_congr (AddSubgroup.equivMapOfInjective H twoG.subtype Subtype.val_injective).toEquiv).symm
  have hUH_map : (FinLaw.uniformSubgroup H).map twoG.subtype = FinLaw.uniformSubgroup H_G := by
    ext g
    rw [FinLaw.map_p]
    simp only [FinLaw.uniformSubgroup, FinLaw.uniform_p]
    by_cases hg : g ∈ H_G
    · rcases hg with ⟨y, hy, rfl⟩
      have hfilt : Finset.univ.filter (fun z : twoG => twoG.subtype z = twoG.subtype y) = {y} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => Subtype.ext h, fun h => congrArg twoG.subtype h⟩
      rw [hfilt, Finset.sum_singleton]
      have hyH : y ∈ H := hy
      have hyHG : twoG.subtype y ∈ H_G := ⟨y, hy, rfl⟩
      simp only [mem_subgroupFinset, hyH, hyHG, ↓reduceIte, card_subgroupFinset,
        Nat.card_eq_fintype_card, hH_card]
    · simp only [mem_subgroupFinset, hg, ↓reduceIte]
      refine Finset.sum_eq_zero (fun z hz => ?_)
      rw [Finset.mem_filter] at hz
      have hznot : z ∉ H := fun hzH => hg ⟨z, hzH, hz.2⟩
      simp [hznot]
  have hY_UH_sub_eq_add : Y.convSub (FinLaw.uniformSubgroup H) = Y.convAdd (FinLaw.uniformSubgroup H) := by
    rw [FinLaw.convSub_eq_convAdd_neg]
    have hnegH : (FinLaw.uniformSubgroup H).neg = FinLaw.uniformSubgroup H := by
      unfold FinLaw.neg
      have hfun : (fun y : twoG => -y) = id := funext htwo_neg'
      rw [hfun, FinLaw.map_id]
    rw [hnegH]
  have hY_H_bound : 2 * shannonH (Y.convAdd (FinLaw.uniformSubgroup H)) - shannonH Y -
      Real.logb 2 (Fintype.card H : ℝ) ≤ (b + 2) * k := by
    have h1 : ruzsaDiff Y (FinLaw.uniformSubgroup H) ≤ (1 + b / 2) * k :=
      le_trans hH (mul_le_mul_of_nonneg_left hdY_le (by linarith))
    unfold ruzsaDiff at h1
    rw [hY_UH_sub_eq_add, shannonH_uniformSubgroup, Nat.card_eq_fintype_card] at h1
    linarith
  -- Step 2: Ruzsa triangle inequality for H(X + U_{H_G}) - H(X)
  have hX_twoX_le : shannonH (X.convAdd YG) - shannonH X ≤ 4 * k := by
    rw [hYG_eq, hk_eq]
    cases useSum
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact shannonH_add_two_smul_le_diff X
    · simp only [↓reduceIte]
      have h3 := shannonH_add_two_smul_le_sum X
      have h0 : 0 ≤ shannonH (X.convAdd X) - shannonH X := by
        linarith [shannonH_le_convAdd_left X X]
      linarith
  have hX_UH_le : shannonH (X.convAdd (FinLaw.uniformSubgroup H_G)) - shannonH X ≤
      4 * k + shannonH (Y.convAdd (FinLaw.uniformSubgroup H)) - shannonH Y := by
    have htri := ruzsa_triangle_indep X (FinLaw.uniformSubgroup H_G) YG
    -- Note: -U_{H_G} = U_{H_G} and -YG = YG (since YG is supported in twoG!)
    have hneg_UH : (FinLaw.uniformSubgroup H_G).neg = FinLaw.uniformSubgroup H_G := by
      ext g
      rw [FinLaw.neg_p]
      simp only [FinLaw.uniformSubgroup, FinLaw.uniform_p, mem_subgroupFinset, neg_mem_iff]
    have hneg_YG : YG.neg = YG := by
      unfold YG FinLaw.neg
      rw [FinLaw.map_comp]
      have hcomp : (fun g : G => -g) ∘ (twoG.subtype : twoG → G) =
          (twoG.subtype : twoG → G) ∘ (fun y : twoG => -y) := by
        funext y; simp
      rw [hcomp, ← FinLaw.map_comp]
      change Y.neg.map twoG.subtype = Y.map twoG.subtype
      rw [hY_neg]
    have h1 : X.convSub (FinLaw.uniformSubgroup H_G) = X.convAdd (FinLaw.uniformSubgroup H_G) := by
      rw [FinLaw.convSub_eq_convAdd_neg, hneg_UH]
    have h2 : X.convSub YG = X.convAdd YG := by
      rw [FinLaw.convSub_eq_convAdd_neg, hneg_YG]
    have h3 : (FinLaw.uniformSubgroup H_G).convSub YG =
        (Y.convAdd (FinLaw.uniformSubgroup H)).map twoG.subtype := by
      rw [FinLaw.convSub_eq_convAdd_neg, hneg_YG, FinLaw.convAdd_comm, ← hUH_map]
      exact (shannonH_map_convAdd_eq twoG.subtype Y (FinLaw.uniformSubgroup H)).symm
    rw [h1, h2, h3] at htri
    have hH_Y : shannonH YG = shannonH Y :=
      shannonH_map_eq_of_inj Y twoG.subtype Subtype.val_injective
    have hH_YUH : shannonH ((Y.convAdd (FinLaw.uniformSubgroup H)).map twoG.subtype) =
        shannonH (Y.convAdd (FinLaw.uniformSubgroup H)) :=
      shannonH_map_eq_of_inj _ twoG.subtype Subtype.val_injective
    rw [hH_Y, hH_YUH] at htri
    linarith
  -- Step 3: T = Y mod H and H(Y + U_H) = H(T) + log_2 |H|
  let piH : twoG →+ twoG ⧸ H := QuotientAddGroup.mk' H
  let T : FinLaw (twoG ⧸ H) := Y.map piH
  have hYUH_eq_T : shannonH (Y.convAdd (FinLaw.uniformSubgroup H)) =
      shannonH T + Real.logb 2 (Fintype.card H : ℝ) := by
    let uH : FinLaw H := FinLaw.uniform Finset.univ Finset.univ_nonempty
    have hlaw : Y.convAdd (FinLaw.uniformSubgroup H) =
        (T.prod uH).map (fun th => Quotient.out th.1 + (th.2 : twoG)) := by
      ext y
      rw [FinLaw.convAdd_p, FinLaw.map_p]
      -- Compute RHS: unique pair (piH y, y - out(piH y))
      set t₀ : twoG ⧸ H := piH y
      have hdiff : y - Quotient.out t₀ ∈ H := by
        have hq : (QuotientAddGroup.mk (Quotient.out t₀) : twoG ⧸ H) = QuotientAddGroup.mk y :=
          QuotientAddGroup.out_eq' t₀
        rw [QuotientAddGroup.eq] at hq
        rwa [neg_add_eq_sub] at hq
      set h₀ : H := ⟨y - Quotient.out t₀, hdiff⟩
      have hfilt : Finset.univ.filter (fun th : (twoG ⧸ H) × H =>
          Quotient.out th.1 + (th.2 : twoG) = y) = {(t₀, h₀)} := by
        ext ⟨t, h⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · intro heq
          have ht : t = t₀ := by
            have := congrArg (QuotientAddGroup.mk (s := H)) heq
            rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
              (QuotientAddGroup.eq_zero_iff (h : twoG)).mpr h.2, add_zero] at this
            exact this
          subst ht
          exact ⟨rfl, Subtype.ext (eq_sub_of_add_eq' heq)⟩
        · rintro ⟨rfl, rfl⟩
          change Quotient.out t₀ + (y - Quotient.out t₀) = y; abel
      rw [hfilt, Finset.sum_singleton]
      change _ = T.p t₀ * uH.p h₀
      rw [FinLaw.uniform_p]
      simp only [Finset.mem_univ, ↓reduceIte, Finset.card_univ]
      -- Compute LHS: ∑ z, Y.p (y - z) * U_H.p z = (∑ z ∈ H, Y.p (y - z)) * |H|⁻¹
      have hU : ∀ z : twoG, (FinLaw.uniformSubgroup H).p z =
          if z ∈ H then (Fintype.card H : ℝ)⁻¹ else 0 := fun z => by
        rw [FinLaw.uniformSubgroup, FinLaw.uniform_p]
        simp [mem_subgroupFinset, card_subgroupFinset]
      simp_rw [hU, mul_ite, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1
      unfold T
      rw [FinLaw.map_p]
      refine Finset.sum_bij (fun z _ => y - z) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z hz
        rw [Finset.mem_filter] at hz ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        change QuotientAddGroup.mk (y - z) = QuotientAddGroup.mk y
        rw [QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff z).mpr hz.2, sub_zero]
      · intro z₁ _ z₂ _ h; exact sub_right_injective h
      · intro w hw
        rw [Finset.mem_filter] at hw
        refine ⟨y - w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
        have hq : QuotientAddGroup.mk w = QuotientAddGroup.mk y := hw.2
        rw [QuotientAddGroup.eq] at hq
        rwa [neg_add_eq_sub] at hq
    have hinj : Function.Injective (fun th : (twoG ⧸ H) × H => Quotient.out th.1 + (th.2 : twoG)) := by
      rintro ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ heq
      have ht : t₁ = t₂ := by
        have := congrArg (QuotientAddGroup.mk (s := H)) heq
        simp only [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq',
          (QuotientAddGroup.eq_zero_iff _).mpr h₁.2,
          (QuotientAddGroup.eq_zero_iff _).mpr h₂.2, add_zero] at this
        exact this
      subst ht
      exact Prod.ext rfl (Subtype.ext (add_left_cancel heq))
    rw [hlaw, shannonH_map_eq_of_inj (T.prod uH) _ hinj, shannonH_prod, shannonH_uniform]
    simp [Finset.card_univ]
  -- Combine Steps 1-3: H(T) + H(X + U_{H_G}) - H(X) ≤ (b + 6) * k
  have hcost_bound : shannonH T + shannonH (X.convAdd (FinLaw.uniformSubgroup H_G)) - shannonH X ≤
      (b + 6) * k := by
    linarith
  -- Step 4: Construct K = {x : G | 2 • x ∈ H_G} = H.comap dbl, H_K = H_G.subgroupOf K, Q = K ⧸ H_K
  let K : AddSubgroup G := H.comap dbl
  have hHG_le_K : H_G ≤ K := by
    intro g hg
    rcases hg with ⟨y, hy, rfl⟩
    change dbl (y : G) ∈ H
    have hzero : dbl (y : G) = 0 := by
      apply Subtype.ext
      change (2 : ℕ) • (y : G) = 0
      exact congrArg Subtype.val (htwoG_tors y)
    rw [hzero]
    exact H.zero_mem
  let H_K : AddSubgroup K := H_G.comap K.subtype
  have hHK_card : Fintype.card H_K = Fintype.card H_G := by
    let e : H_K ≃ H_G :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hHG_le_K y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Fintype.card_congr e
  let Q := K ⧸ H_K
  have hQ_tors : IsTorsion 2 Q := by
    intro q
    induction q using QuotientAddGroup.induction_on with
    | H x =>
      change QuotientAddGroup.mk ((2 : ℕ) • x) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      change ((2 : ℕ) • x.1 : G) ∈ H_G
      exact ⟨dbl x.1, x.2, rfl⟩
  let F_Q : AdmissiblePenalty Q := liftPenaltyToQuot F K H_K
  -- Step 5: Define the conditioned ensemble {U_t} on Q indexed by t : twoG ⧸ H
  let J_XT : FinLaw (G × (twoG ⧸ H)) := X.map (fun x => (x, piH (dbl x)))
  have hJXT_fst : J_XT.fst = X := by
    unfold J_XT FinLaw.fst; rw [FinLaw.map_comp]; exact FinLaw.map_id X
  have hJXT_snd : J_XT.snd = T := by
    unfold J_XT T Y FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
  -- For each t with T.p t > 0, pick a witness x_t ∈ G with piH (dbl x_t) = t
  have hex_rep : ∀ t : twoG ⧸ H, 0 < T.p t → ∃ x : G, piH (dbl x) = t := by
    intro t ht
    rw [← hJXT_snd] at ht
    by_contra hnone
    push Not at hnone
    have h0 : T.p t = 0 := by
      unfold T Y
      rw [FinLaw.map_comp, FinLaw.map_p]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      rw [Finset.mem_filter] at hx
      exact absurd hx.2 (hnone x)
    linarith [hJXT_snd ▸ ht]
  let rep : (twoG ⧸ H) → G := fun t =>
    if ht : 0 < T.p t then (hex_rep t ht).choose else 0
  have hrep_spec : ∀ t : twoG ⧸ H, 0 < T.p t → piH (dbl (rep t)) = t := fun t ht => by
    simp only [rep, ht, ↓reduceDIte]
    exact (hex_rep t ht).choose_spec
  -- Project each fiber X_t = J_XT.condSnd t into Q by translating by -rep t
  let projQ (t : twoG ⧸ H) (x : G) : Q :=
    if hx : x - rep t ∈ K then QuotientAddGroup.mk ⟨x - rep t, hx⟩ else 0
  let U : (twoG ⧸ H) → FinLaw Q := fun t => (J_XT.condSnd t).map (projQ t)
  -- For every t with T.p t > 0, liftLawFromQuot K H_K (U t) = (X_t.convAdd U_{H_G}).translate (-rep t)
  have hsupp_Xt : ∀ (t : twoG ⧸ H) (x : G), 0 < T.p t → 0 < (J_XT.condSnd t).p x →
      x - rep t ∈ K := by
    intro t x ht hx
    have ht' : 0 < J_XT.snd.p t := by rwa [hJXT_snd]
    rw [J_XT.condSnd_p_of_pos ht'] at hx
    have hJpos : 0 < J_XT.p (x, t) := by
      by_contra hle; push Not at hle
      have h0 : J_XT.p (x, t) / J_XT.snd.p t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (le_of_lt ht')
      linarith
    have hpi : piH (dbl x) = t := by
      by_contra hne
      have h0 : J_XT.p (x, t) = 0 := by
        unfold J_XT; rw [FinLaw.map_p]
        refine Finset.sum_eq_zero (fun a ha => ?_)
        rw [Finset.mem_filter] at ha
        exact absurd (Prod.mk.inj ha.2).2 ((Prod.mk.inj ha.2).1 ▸ hne)
      linarith
    change dbl (x - rep t) ∈ H
    rw [map_sub]
    have hq : piH (dbl x) = piH (dbl (rep t)) := hpi.trans (hrep_spec t ht).symm
    change QuotientAddGroup.mk (dbl x) = QuotientAddGroup.mk (dbl (rep t)) at hq
    rw [QuotientAddGroup.eq] at hq
    have := H.neg_mem hq
    simpa [neg_add_rev, sub_eq_add_neg, add_comm] using this
  have hlift_Ut : ∀ t : twoG ⧸ H, 0 < T.p t →
      liftLawFromQuot K H_K (U t) =
        ((J_XT.condSnd t).convAdd (FinLaw.uniformSubgroup H_G)).translate (-rep t) := by
    intro t ht
    ext g
    rw [liftLawFromQuot_p, FinLaw.translate_p, sub_neg_eq_add, FinLaw.convAdd_p]
    have hUH : ∀ z : G, (FinLaw.uniformSubgroup H_G).p z =
        if z ∈ H_G then (Fintype.card H_G : ℝ)⁻¹ else 0 := fun z => by
      rw [FinLaw.uniformSubgroup, FinLaw.uniform_p]
      simp [mem_subgroupFinset, card_subgroupFinset]
    simp_rw [hUH, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    split_ifs with hg
    · rw [hHK_card]
      congr 1
      unfold U
      rw [FinLaw.map_p]
      -- Both sides sum (J_XT.condSnd t).p x over x such that x - (g + rep t) ∈ H_G!
      have hsum_rhs : ∑ z ∈ Finset.univ.filter (fun z : G => z ∈ H_G), (J_XT.condSnd t).p (g + rep t - z) =
          ∑ x ∈ Finset.univ.filter (fun x : G => x - (g + rep t) ∈ H_G), (J_XT.condSnd t).p x := by
        refine Finset.sum_bij (fun z _ => g + rep t - z) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro z hz
          rw [Finset.mem_filter] at hz ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have h1 : g + rep t - z - (g + rep t) = -z := by abel
          rw [h1]; exact H_G.neg_mem hz.2
        · intro z₁ _ z₂ _ h; exact sub_right_injective h
        · intro x hx
          rw [Finset.mem_filter] at hx
          refine ⟨g + rep t - x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
          have h1 : g + rep t - x = -(x - (g + rep t)) := by abel
          rw [h1]; exact H_G.neg_mem hx.2
      rw [hsum_rhs]
      -- Match the two filter sums (all nonzero terms have x - rep t ∈ K!)
      refine (Finset.sum_subset_zero_on_sdiff (s₁ := Finset.univ.filter (fun x : G => x - (g + rep t) ∈ H_G))
        (s₂ := Finset.univ.filter (fun x : G => projQ t x = QuotientAddGroup.mk ⟨g, hg⟩)) ?_ ?_
        (fun _ _ => rfl)).symm
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hxK : x - rep t ∈ K := by
          have h1 : x - rep t = (x - (g + rep t)) + g := by abel
          rw [h1]; exact K.add_mem (hHG_le_K hx.2) hg
        simp only [projQ, hxK, ↓reduceDIte]
        rw [QuotientAddGroup.eq]
        change (-(x - rep t) + g : G) ∈ H_G
        have h2 : -(x - rep t) + g = -(x - (g + rep t)) := by abel
        rw [h2]; exact H_G.neg_mem hx.2
      · intro x hx
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hx
        rcases eq_or_lt_of_le ((J_XT.condSnd t).nonneg x) with h0 | hpos
        · exact h0.symm
        · exfalso
          have hxK : x - rep t ∈ K := hsupp_Xt t x ht hpos
          have hq := hx.1.2
          simp only [projQ, hxK, ↓reduceDIte] at hq
          rw [QuotientAddGroup.eq] at hq
          have hmem : x - (g + rep t) ∈ H_G := by
            have h1 : x - (g + rep t) = -(-(x - rep t) + g) := by abel
            rw [h1]; exact H_G.neg_mem hq
          exact hx.2 ⟨Finset.mem_univ _, hmem⟩
    · symm
      refine mul_eq_zero_of_left (Finset.sum_eq_zero (fun z hz => ?_)) _
      rw [Finset.mem_filter] at hz
      rcases eq_or_lt_of_le ((J_XT.condSnd t).nonneg (g + rep t - z)) with h0 | hpos
      · exact h0.symm
      · exfalso
        have hxK : (g + rep t - z) - rep t ∈ K := hsupp_Xt t _ ht hpos
        have hgK : g ∈ K := by
          have h1 : g = ((g + rep t - z) - rep t) + z := by abel
          rw [h1]; exact K.add_mem hxK (hHG_le_K hz.2)
        exact hg hgK
  -- Step 6: Penalty increase ∑ T(t) F_Q(U_t) - F(X) ≤ (b + 6) * k
  have hF_diff_le : (∑ t : twoG ⧸ H, T.p t * F_Q.val (U t)) - F.val X ≤ (b + 6) * k := by
    have hcond_step : F.condVal J_XT - F.val X ≤ shannonH T := by
      have hadm := (abs_le.mp (F.admissible J_XT)).2
      rw [hJXT_fst] at hadm
      have hmut : mutInfo J_XT = shannonH T := by
        unfold mutInfo
        have hHJ : shannonH J_XT = shannonH X :=
          (shannonH_pair_self_map X id (fun x => piH (dbl x))).trans (by rw [FinLaw.map_id])
        rw [hJXT_fst, hJXT_snd, hHJ]; ring
      unfold AdmissiblePenalty.condVal
      linarith
    have hsmooth_step : (∑ t : twoG ⧸ H, T.p t * F_Q.val (U t)) - F.condVal J_XT ≤
        shannonH (X.convAdd (FinLaw.uniformSubgroup H_G)) - shannonH X := by
      unfold AdmissiblePenalty.condVal
      rw [hJXT_snd, ← Finset.sum_sub_distrib]
      have hterm : ∑ t : twoG ⧸ H, (T.p t * F_Q.val (U t) - T.p t * F.val (J_XT.condSnd t)) ≤
          ∑ t : twoG ⧸ H, T.p t * (shannonH ((J_XT.condSnd t).convAdd (FinLaw.uniformSubgroup H_G)) -
            shannonH (J_XT.condSnd t)) := by
        refine Finset.sum_le_sum (fun t _ => ?_)
        rw [← mul_sub]
        rcases eq_or_lt_of_le (T.nonneg t) with ht0 | htpos
        · simp [← ht0]
        · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt htpos)
          change F.val (liftLawFromQuot K H_K (U t)) - F.val (J_XT.condSnd t) ≤ _
          rw [hlift_Ut t htpos, F.translate_inv]
          exact (abs_le.mp (F.admissible_convAdd (J_XT.condSnd t) (FinLaw.uniformSubgroup H_G))).2
      -- Relate the RHS conditional entropy sum to H(X + U_{H_G}) - H(X)!
      -- Let J_XUH := (X.prod U_{H_G}).map (fun xu => (xu.1 + xu.2, piH (dbl xu.1)))
      let J_XUH : FinLaw (G × (twoG ⧸ H)) :=
        (X.prod (FinLaw.uniformSubgroup H_G)).map (fun xu => (xu.1 + xu.2, piH (dbl xu.1)))
      have hJXUH_fst : J_XUH.fst = X.convAdd (FinLaw.uniformSubgroup H_G) := by
        unfold J_XUH FinLaw.fst FinLaw.convAdd; rw [FinLaw.map_comp]; rfl
      have hJXUH_snd : J_XUH.snd = T := by
        have h1 : J_XUH.snd = (X.prod (FinLaw.uniformSubgroup H_G)).fst.map (fun x => piH (dbl x)) := by
          unfold J_XUH FinLaw.snd FinLaw.fst; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
        rw [h1, FinLaw.prod_fst]
        unfold T Y; rw [FinLaw.map_comp]; rfl
      have hJXUH_det : ∀ x u : G, u ∈ H_G → piH (dbl (x + u)) = piH (dbl x) := by
        intro x u hu
        rcases hu with ⟨y, _, rfl⟩
        have h2y : dbl (twoG.subtype y) = 0 := by
          apply Subtype.ext; change (2 : ℕ) • (y : G) = 0
          exact congrArg Subtype.val (htwoG_tors y)
        rw [map_add, map_add, h2y, map_zero, add_zero]
      have hJXUH_H : shannonH J_XUH = shannonH (X.convAdd (FinLaw.uniformSubgroup H_G)) := by
        have heq' : J_XUH = (X.convAdd (FinLaw.uniformSubgroup H_G)).map (fun g => (g, piH (dbl g))) := by
          ext ⟨g, t⟩
          unfold J_XUH FinLaw.convAdd
          rw [FinLaw.map_comp, FinLaw.map_p, FinLaw.map_p]
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun xu _ => ?_)
          dsimp only [Function.comp]
          by_cases hu : xu.2 ∈ H_G
          · simp only [hJXUH_det xu.1 xu.2 hu]
          · have h0 : (FinLaw.uniformSubgroup H_G).p xu.2 = 0 := by
              rw [FinLaw.uniformSubgroup, FinLaw.uniform_p]; simp [mem_subgroupFinset, hu]
            have hp0 : (X.prod (FinLaw.uniformSubgroup H_G)).p xu = 0 := by
              change X.p xu.1 * (FinLaw.uniformSubgroup H_G).p xu.2 = 0; rw [h0, mul_zero]
            simp [hp0]
        rw [heq']
        exact (shannonH_pair_self_map (X.convAdd (FinLaw.uniformSubgroup H_G)) id (fun g => piH (dbl g))).trans
          (by rw [FinLaw.map_id])
      have hJXUH_cond : ∀ t : twoG ⧸ H, 0 < T.p t →
          J_XUH.condSnd t = (J_XT.condSnd t).convAdd (FinLaw.uniformSubgroup H_G) := by
        intro t ht
        have ht1 : 0 < J_XUH.snd.p t := by rwa [hJXUH_snd]
        have ht2 : 0 < J_XT.snd.p t := by rwa [hJXT_snd]
        ext g
        rw [J_XUH.condSnd_p_of_pos ht1, hJXUH_snd, FinLaw.convAdd_p]
        unfold J_XUH
        rw [FinLaw.map_p, Finset.sum_filter]
        have hLHS : (∑ xu : G × G, if (xu.1 + xu.2, piH (dbl xu.1)) = (g, t)
            then (X.prod (FinLaw.uniformSubgroup H_G)).p xu else 0) / T.p t =
            ∑ u : G, (J_XT.p (g - u, t) / T.p t) * (FinLaw.uniformSubgroup H_G).p u := by
          rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          have hinner : ∑ x : G, (if (x + u, piH (dbl x)) = (g, t)
              then X.p x * (FinLaw.uniformSubgroup H_G).p u else 0) =
              J_XT.p (g - u, t) * (FinLaw.uniformSubgroup H_G).p u := by
            unfold J_XT; rw [FinLaw.map_p, Finset.sum_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have hiff : (x + u, piH (dbl x)) = (g, t) ↔ (x, piH (dbl x)) = (g - u, t) := by
              simp only [Prod.mk.injEq, eq_sub_iff_add_eq]
            by_cases h : (x + u, piH (dbl x)) = (g, t)
            · simp [h, hiff.mp h]
            · have h2 : ¬ ((x, piH (dbl x)) = (g - u, t)) := fun h' => h (hiff.mpr h')
              simp [h, h2]
          change (∑ x : G, if (x + u, piH (dbl x)) = (g, t)
              then X.p x * (FinLaw.uniformSubgroup H_G).p u else 0) / T.p t = _
          rw [hinner]; ring
        rw [hLHS]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        rw [J_XT.condSnd_p_of_pos ht2, hJXT_snd]
      have hrhs_eq : (∑ t : twoG ⧸ H, T.p t * (shannonH ((J_XT.condSnd t).convAdd (FinLaw.uniformSubgroup H_G)) -
            shannonH (J_XT.condSnd t))) =
          shannonH (X.convAdd (FinLaw.uniformSubgroup H_G)) - shannonH X := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ t : twoG ⧸ H, T.p t * shannonH ((J_XT.condSnd t).convAdd (FinLaw.uniformSubgroup H_G)) =
            condH J_XUH := by
          unfold condH; rw [hJXUH_snd]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rcases eq_or_lt_of_le (T.nonneg t) with ht0 | htpos
          · simp [← ht0]
          · rw [hJXUH_cond t htpos]
        have h2 : ∑ t : twoG ⧸ H, T.p t * shannonH (J_XT.condSnd t) = condH J_XT := by
          unfold condH; rw [hJXT_snd]
        rw [h1, h2, condH_eq_sub, condH_eq_sub, hJXUH_H, hJXUH_snd, hJXT_snd]
        have hJXT_H : shannonH J_XT = shannonH X :=
          (shannonH_pair_self_map X id (fun x => piH (dbl x))).trans (by rw [FinLaw.map_id])
        rw [hJXT_H]; ring
      linarith
    linarith
  -- Step 7: Apply binary ensemble rule to (F_Q, T, U) on 2-torsion quotient Q
  have hens := ensemble_rule_of_diffCap (by norm_num) hb hQ_tors F_Q T U
  have hmin := penMinSubgroup_le_liftPenaltyToQuot F K H_K
  -- Step 8: Bound average quotient distance ≤ k
  let piG : G →+ G ⧸ H_G := QuotientAddGroup.mk' H_G
  have hdist_le : (∑ t₁ : twoG ⧸ H, ∑ t₂ : twoG ⧸ H, T.p t₁ * T.p t₂ * ruzsaDiff (U t₁) (U t₂)) ≤ k := by
    -- Map Q →+ G ⧸ H_G is injective!
    let embQ : Q →+ G ⧸ H_G :=
      QuotientAddGroup.lift H_K (piG.comp K.subtype) (fun x hx => by
        change piG (x : G) = 0
        exact (QuotientAddGroup.eq_zero_iff (x : G)).mpr hx)
    have hembQ_inj : Function.Injective embQ := by
      intro q₁ q₂ heq
      induction q₁ using QuotientAddGroup.induction_on with
      | H x₁ =>
        induction q₂ using QuotientAddGroup.induction_on with
        | H x₂ =>
          change (QuotientAddGroup.mk (x₁ : G) : G ⧸ H_G) = QuotientAddGroup.mk (x₂ : G) at heq
          rw [QuotientAddGroup.eq] at heq ⊢
          exact heq
    -- For every t with T.p t > 0, (U t).map embQ = ((J_XT.condSnd t).map piG).translate (-piG (rep t))
    have hU_emb : ∀ t : twoG ⧸ H, 0 < T.p t →
        (U t).map embQ = ((J_XT.condSnd t).map piG).translate (-piG (rep t)) := by
      intro t ht
      unfold U
      rw [FinLaw.map_comp, FinLaw.translate, FinLaw.map_comp]
      ext q
      rw [FinLaw.map_p, FinLaw.map_p, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only [Function.comp]
      rcases eq_or_lt_of_le ((J_XT.condSnd t).nonneg x) with h0 | hpos
      · simp [← h0]
      · have hxK : x - rep t ∈ K := hsupp_Xt t x ht hpos
        have hval : embQ (projQ t x) = piG x + (-piG (rep t)) := by
          simp only [projQ, hxK, ↓reduceDIte]
          change piG (x - rep t) = piG x + (-piG (rep t))
          rw [map_sub, sub_eq_add_neg]
        simp only [hval]
    have hHU : ∀ t : twoG ⧸ H, 0 < T.p t →
        shannonH (U t) = shannonH ((J_XT.condSnd t).map piG) := by
      intro t ht
      rw [← shannonH_map_eq_of_inj (U t) embQ hembQ_inj, hU_emb t ht, shannonH_translate]
    -- Also for both signs, H(U t₁ - U t₂) = H((X_{t₁}.map piG) ± (X_{t₂}.map piG))!
    have hU_conv : ∀ t₁ t₂ : twoG ⧸ H, 0 < T.p t₁ → 0 < T.p t₂ →
        shannonH ((U t₁).convSub (U t₂)) =
          shannonH (if useSum then ((J_XT.condSnd t₁).map piG).convAdd ((J_XT.condSnd t₂).map piG)
                    else ((J_XT.condSnd t₁).map piG).convSub ((J_XT.condSnd t₂).map piG)) := by
      intro t₁ t₂ ht₁ ht₂
      have hU2_neg : (U t₂).neg = U t₂ := by
        unfold FinLaw.neg
        have hfun : (fun q : Q => -q) = id := funext (fun q => by
          have h : q + q = 0 := by simpa [two_nsmul] using hQ_tors q
          exact neg_eq_iff_add_eq_zero.mpr h)
        rw [hfun, FinLaw.map_id]
      cases useSum
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← shannonH_map_eq_of_inj _ embQ hembQ_inj, shannonH_map_convSub_eq,
          hU_emb t₁ ht₁, hU_emb t₂ ht₂]
        have htr : (((J_XT.condSnd t₁).map piG).translate (-piG (rep t₁))).convSub
              (((J_XT.condSnd t₂).map piG).translate (-piG (rep t₂))) =
            (((J_XT.condSnd t₁).map piG).convSub ((J_XT.condSnd t₂).map piG)).translate
              (-piG (rep t₁) - (-piG (rep t₂))) := by
          unfold FinLaw.convSub FinLaw.translate
          rw [← FinLaw.map_prod_map, FinLaw.map_comp, FinLaw.map_comp]
          congr 1; funext p; dsimp only [Function.comp, Prod.map]; abel
        rw [htr, shannonH_translate]
      · simp only [↓reduceIte]
        rw [FinLaw.convSub_eq_convAdd_neg, hU2_neg,
          ← shannonH_map_eq_of_inj _ embQ hembQ_inj, shannonH_map_convAdd_eq,
          hU_emb t₁ ht₁, hU_emb t₂ ht₂]
        have htr : (((J_XT.condSnd t₁).map piG).translate (-piG (rep t₁))).convAdd
              (((J_XT.condSnd t₂).map piG).translate (-piG (rep t₂))) =
            (((J_XT.condSnd t₁).map piG).convAdd ((J_XT.condSnd t₂).map piG)).translate
              (-piG (rep t₁) + (-piG (rep t₂))) := by
          unfold FinLaw.convAdd FinLaw.translate
          rw [← FinLaw.map_prod_map, FinLaw.map_comp, FinLaw.map_comp]
          congr 1; funext p; dsimp only [Function.comp, Prod.map]; abel
        rw [htr, shannonH_translate]
    -- Rewrite the double sum in terms of condH of (π_G(X₁ ± X₂) | T₁, T₂) and (π_G(X) | T)
    let Ω2 : FinLaw (G × G) := X.prod X
    let opG : G → G → G := if useSum then (· + ·) else (· - ·)
    let opT : (twoG ⧸ H) → (twoG ⧸ H) → (twoG ⧸ H) := if useSum then (· + ·) else (· - ·)
    let J_pi : FinLaw ((G ⧸ H_G) × (twoG ⧸ H)) := X.map (fun x => (piG x, piH (dbl x)))
    let J_sum : FinLaw ((G ⧸ H_G) × ((twoG ⧸ H) × (twoG ⧸ H))) :=
      Ω2.map (fun p => (piG (opG p.1 p.2), (piH (dbl p.1), piH (dbl p.2))))
    have hJpi_snd : J_pi.snd = T := by
      unfold J_pi FinLaw.snd T Y; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    have hJpi_cond : ∀ t : twoG ⧸ H, 0 < T.p t → J_pi.condSnd t = (J_XT.condSnd t).map piG := by
      intro t ht
      have ht1 : 0 < J_pi.snd.p t := by rwa [hJpi_snd]
      have ht2 : 0 < J_XT.snd.p t := by rwa [hJXT_snd]
      ext q
      rw [J_pi.condSnd_p_of_pos ht1, hJpi_snd]
      unfold J_pi
      conv_lhs => arg 1; rw [FinLaw.map_p, Finset.sum_filter]
      conv_rhs => rw [FinLaw.map_p, Finset.sum_filter]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hq : piG x = q
      · simp only [hq, ↓reduceIte]
        rw [J_XT.condSnd_p_of_pos ht2, hJXT_snd]
        unfold J_XT
        conv_rhs => arg 1; rw [FinLaw.map_p, Finset.sum_filter]
        have hsingle : (∑ a : G, if (a, piH (dbl a)) = (x, t) then X.p a else 0) =
            if piH (dbl x) = t then X.p x else 0 := by
          have : ∑ a : G, (if (a, piH (dbl a)) = (x, t) then X.p a else 0) =
              ∑ a : G, (if a = x then (if piH (dbl x) = t then X.p a else 0) else 0) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            by_cases ha : a = x
            · subst ha; simp
            · simp [ha]
          rw [this, Finset.sum_ite_eq']
          simp
        rw [hsingle]
        by_cases ht' : piH (dbl x) = t
        · simp [ht']
        · simp [ht']
      · simp [hq]
    have hJsum_snd : J_sum.snd = T.prod T := by
      unfold J_sum Ω2 FinLaw.snd
      rw [FinLaw.map_comp]
      have h := FinLaw.map_prod_map X X (fun x => piH (dbl x)) (fun x => piH (dbl x))
      have hT : X.map (fun x => piH (dbl x)) = T := by
        unfold T Y; rw [FinLaw.map_comp]; rfl
      rw [hT] at h; exact h
    have hJsum_cond : ∀ t₁ t₂ : twoG ⧸ H, 0 < T.p t₁ → 0 < T.p t₂ →
        J_sum.condSnd (t₁, t₂) =
          if useSum then ((J_XT.condSnd t₁).map piG).convAdd ((J_XT.condSnd t₂).map piG)
          else ((J_XT.condSnd t₁).map piG).convSub ((J_XT.condSnd t₂).map piG) := by
      intro t₁ t₂ ht₁ ht₂
      have hpos : 0 < J_sum.snd.p (t₁, t₂) := by rw [hJsum_snd]; exact mul_pos ht₁ ht₂
      have hpos1 : 0 < J_XT.snd.p t₁ := by rwa [hJXT_snd]
      have hpos2 : 0 < J_XT.snd.p t₂ := by rwa [hJXT_snd]
      have hJXT_p : ∀ x t, J_XT.p (x, t) = if piH (dbl x) = t then X.p x else 0 := fun x t => by
        unfold J_XT; rw [FinLaw.map_p, Finset.sum_filter]
        have : ∑ a : G, (if (a, piH (dbl a)) = (x, t) then X.p a else 0) =
            ∑ a : G, (if a = x then (if piH (dbl x) = t then X.p a else 0) else 0) := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          by_cases ha : a = x
          · subst ha; simp
          · simp [ha]
        rw [this, Finset.sum_ite_eq']; simp
      ext q
      rw [J_sum.condSnd_p_of_pos hpos, hJsum_snd]
      change J_sum.p (q, (t₁, t₂)) / (T.p t₁ * T.p t₂) = _
      unfold J_sum Ω2
      rw [FinLaw.map_p, Finset.sum_filter]
      have hrhs_law : (if useSum then ((J_XT.condSnd t₁).map piG).convAdd ((J_XT.condSnd t₂).map piG)
            else ((J_XT.condSnd t₁).map piG).convSub ((J_XT.condSnd t₂).map piG)) =
          ((J_XT.condSnd t₁).prod (J_XT.condSnd t₂)).map (fun p => piG (opG p.1 p.2)) := by
        cases useSum
        · simp only [Bool.false_eq_true, ↓reduceIte, opG]
          rw [← shannonH_map_convSub_eq]; unfold FinLaw.convSub; rw [FinLaw.map_comp]; rfl
        · simp only [↓reduceIte, opG]
          rw [← shannonH_map_convAdd_eq]; unfold FinLaw.convAdd; rw [FinLaw.map_comp]; rfl
      rw [hrhs_law]
      conv_rhs => rw [FinLaw.map_p, Finset.sum_filter]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rcases p with ⟨x₁, x₂⟩
      change (if (piG (opG x₁ x₂), (piH (dbl x₁), piH (dbl x₂))) = (q, (t₁, t₂))
          then X.p x₁ * X.p x₂ else 0) / (T.p t₁ * T.p t₂) =
        if piG (opG x₁ x₂) = q then (J_XT.condSnd t₁).p x₁ * (J_XT.condSnd t₂).p x₂ else 0
      rw [J_XT.condSnd_p_of_pos hpos1, J_XT.condSnd_p_of_pos hpos2, hJXT_snd, hJXT_p, hJXT_p]
      by_cases hq : piG (opG x₁ x₂) = q <;> by_cases h1 : piH (dbl x₁) = t₁ <;>
        by_cases h2 : piH (dbl x₂) = t₂ <;> simp [hq, h1, h2]; ring
    have hsum_eq : (∑ t₁ : twoG ⧸ H, ∑ t₂ : twoG ⧸ H, T.p t₁ * T.p t₂ * ruzsaDiff (U t₁) (U t₂)) =
        condH J_sum - condH J_pi := by
      unfold ruzsaDiff
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have hterm1 : ∑ t₁ : twoG ⧸ H, ∑ t₂ : twoG ⧸ H, T.p t₁ * T.p t₂ * shannonH ((U t₁).convSub (U t₂)) =
          condH J_sum := by
        unfold condH
        rw [hJsum_snd, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun t₁ _ => Finset.sum_congr rfl (fun t₂ _ => ?_))
        change T.p t₁ * T.p t₂ * shannonH ((U t₁).convSub (U t₂)) =
          (T.p t₁ * T.p t₂) * shannonH (J_sum.condSnd (t₁, t₂))
        rcases eq_or_lt_of_le (T.nonneg t₁) with h1 | h1pos
        · simp [← h1]
        · rcases eq_or_lt_of_le (T.nonneg t₂) with h2 | h2pos
          · simp [← h2]
          · rw [hU_conv t₁ t₂ h1pos h2pos, hJsum_cond t₁ t₂ h1pos h2pos]
      have hterm2 : ∑ t₁ : twoG ⧸ H, ∑ t₂ : twoG ⧸ H,
            T.p t₁ * T.p t₂ * ((shannonH (U t₁) + shannonH (U t₂)) / 2) = condH J_pi := by
        have hsplit : ∀ t₁ t₂ : twoG ⧸ H,
            T.p t₁ * T.p t₂ * ((shannonH (U t₁) + shannonH (U t₂)) / 2) =
            (1 / 2) * (T.p t₂ * (T.p t₁ * shannonH (U t₁))) +
            (1 / 2) * (T.p t₁ * (T.p t₂ * shannonH (U t₂))) := fun _ _ => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        have havg : ∑ t : twoG ⧸ H, T.p t * shannonH (U t) = condH J_pi := by
          unfold condH; rw [hJpi_snd]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rcases eq_or_lt_of_le (T.nonneg t) with ht0 | htpos
          · simp [← ht0]
          · rw [hHU t htpos, hJpi_cond t htpos]
        have hs1 : ∑ t₁ : twoG ⧸ H, ∑ t₂ : twoG ⧸ H, T.p t₂ * (T.p t₁ * shannonH (U t₁)) = condH J_pi := by
          simp_rw [← Finset.sum_mul, T.sum_eq_one, one_mul]; exact havg
        have hs2 : ∑ t₁ : twoG ⧸ H, T.p t₁ * ∑ t₂ : twoG ⧸ H, T.p t₂ * shannonH (U t₂) = condH J_pi := by
          rw [← Finset.sum_mul, T.sum_eq_one, one_mul]; exact havg
        rw [hs1, hs2]; ring
      rw [hterm1, hterm2]
    -- Now bound condH J_sum ≤ H(π_G(X₁ ± X₂)) - H(T₁ ± T₂) and condH J_pi = H(π_G(X)) - H(T)
    -- Key: piH (dbl x) is a deterministic function of piG x (since 2 • H_G = 0)!
    let qDbl : (G ⧸ H_G) →+ (twoG ⧸ H) :=
      QuotientAddGroup.lift H_G (piH.comp dbl) (fun g hg => by
        rcases hg with ⟨y, _, rfl⟩
        change piH (dbl (y : G)) = 0
        have h2y : dbl (y : G) = 0 := by
          apply Subtype.ext; change (2 : ℕ) • (y : G) = 0
          exact congrArg Subtype.val (htwoG_tors y)
        rw [h2y, map_zero])
    have hqDbl_eq : ∀ x : G, qDbl (piG x) = piH (dbl x) := fun _ => rfl
    have hJpi_condH : condH J_pi = shannonH (X.map piG) - shannonH T := by
      rw [condH_eq_sub, hJpi_snd]
      have hH : shannonH J_pi = shannonH (X.map piG) := by
        have h1 : J_pi = (X.map piG).map (fun q => (q, qDbl q)) := by
          unfold J_pi; rw [FinLaw.map_comp]; rfl
        rw [h1]; exact (shannonH_pair_self_map (X.map piG) id qDbl).trans (by rw [FinLaw.map_id])
      rw [hH]
    have hJsum_condH : condH J_sum ≤
        shannonH (Ω2.map (fun p => piG (opG p.1 p.2))) -
        shannonH (Ω2.map (fun p => opT (piH (dbl p.1)) (piH (dbl p.2)))) := by
      have hdp := condH_le_of_more_cond Ω2
        (fun p => piG (opG p.1 p.2))
        (fun p => (piH (dbl p.1), piH (dbl p.2)))
        (fun p => opT (piH (dbl p.1)) (piH (dbl p.2)))
      have h1 : shannonH (Ω2.map (fun p => ((piG (opG p.1 p.2), (piH (dbl p.1), piH (dbl p.2))),
            opT (piH (dbl p.1)) (piH (dbl p.2))))) = shannonH J_sum :=
        shannonH_pair_self_map Ω2 (fun p => (piG (opG p.1 p.2), (piH (dbl p.1), piH (dbl p.2))))
          (fun q => opT q.2.1 q.2.2)
      have h2 : shannonH (Ω2.map (fun p => ((piH (dbl p.1), piH (dbl p.2)),
            opT (piH (dbl p.1)) (piH (dbl p.2))))) = shannonH J_sum.snd := by
        have h := shannonH_pair_self_map Ω2 (fun p => (piH (dbl p.1), piH (dbl p.2)))
          (fun q => opT q.1 q.2)
        have hsnd : Ω2.map (fun p => (piH (dbl p.1), piH (dbl p.2))) = J_sum.snd := by
          unfold J_sum FinLaw.snd; rw [FinLaw.map_comp]; rfl
        rwa [hsnd] at h
      have h3 : shannonH (Ω2.map (fun p => (piG (opG p.1 p.2), opT (piH (dbl p.1)) (piH (dbl p.2))))) =
          shannonH (Ω2.map (fun p => piG (opG p.1 p.2))) := by
        have hfun : ∀ p : G × G, opT (piH (dbl p.1)) (piH (dbl p.2)) = qDbl (piG (opG p.1 p.2)) := by
          intro p
          cases useSum
          · simp only [Bool.false_eq_true, ↓reduceIte, opG, opT, hqDbl_eq, map_sub]
          · simp only [↓reduceIte, opG, opT, hqDbl_eq, map_add]
        have hrew : Ω2.map (fun p => (piG (opG p.1 p.2), opT (piH (dbl p.1)) (piH (dbl p.2)))) =
            (Ω2.map (fun p => piG (opG p.1 p.2))).map (fun q => (q, qDbl q)) := by
          rw [FinLaw.map_comp]; congr 1; funext p; exact Prod.ext rfl (hfun p)
        rw [hrew]
        exact (shannonH_pair_self_map _ id qDbl).trans (by rw [FinLaw.map_id])
      rw [h1, h2, h3] at hdp
      rw [condH_eq_sub]
      linarith
    have hT_nonneg : shannonH T ≤ shannonH (Ω2.map (fun p => opT (piH (dbl p.1)) (piH (dbl p.2)))) := by
      have hlaw : Ω2.map (fun p => opT (piH (dbl p.1)) (piH (dbl p.2))) =
          if useSum then T.convAdd T else T.convSub T := by
        have hT : X.map (fun x => piH (dbl x)) = T := by
          unfold T Y; rw [FinLaw.map_comp]; rfl
        have hprod := FinLaw.map_prod_map X X (fun x => piH (dbl x)) (fun x => piH (dbl x))
        rw [hT] at hprod
        cases useSum
        · simp only [Bool.false_eq_true, ↓reduceIte, opT]
          unfold FinLaw.convSub Ω2; rw [← hprod, FinLaw.map_comp]; rfl
        · simp only [↓reduceIte, opT]
          unfold FinLaw.convAdd Ω2; rw [← hprod, FinLaw.map_comp]; rfl
      rw [hlaw]
      cases useSum
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact shannonH_le_convSub_left T T
      · simp only [↓reduceIte]; exact shannonH_le_convAdd_left T T
    have hpiG_le : shannonH (Ω2.map (fun p => piG (opG p.1 p.2))) - shannonH (X.map piG) ≤ k := by
      rw [hk_eq]
      cases useSum
      · simp only [Bool.false_eq_true, ↓reduceIte, opG]
        have hrew : Ω2.map (fun p => piG (p.1 - p.2)) = (X.map piG).convSub (X.map piG) := by
          rw [← shannonH_map_convSub_eq]; unfold FinLaw.convSub Ω2; rw [FinLaw.map_comp]; rfl
        rw [hrew]; exact shannonH_map_convSub_sub_le piG X X
      · simp only [↓reduceIte, opG]
        have hrew : Ω2.map (fun p => piG (p.1 + p.2)) = (X.map piG).convAdd (X.map piG) := by
          rw [← shannonH_map_convAdd_eq]; unfold FinLaw.convAdd Ω2; rw [FinLaw.map_comp]; rfl
        rw [hrew, ← shannonH_map_convAdd_eq]; exact shannonH_map_convAdd_sub_le piG X X
    rw [hsum_eq, hJpi_condH]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdist_le hb0
  linarith

/-- **Modulus-4 factorization (Section 6)**:
    Any binary difference cap `IsDiffCap 2 b` yields both `IsDiffCap 4 (2 * b + 6)`
    and `IsSumCap 4 (2 * b + 6)`. With `b = 11/2`, this gives `b(4) ≤ 17`. -/
theorem mod4_factorization {b : ℝ} (hb : IsDiffCap 2 b) :
    IsDiffCap 4 (2 * b + 6) ∧ IsSumCap 4 (2 * b + 6) := by
  constructor
  · intro G _ _ ht4 F X
    simpa using mod4_factorization_sign hb G ht4 F X false
  · intro G _ _ ht4 F X
    simpa using mod4_factorization_sign hb G ht4 F X true

end Mod4Factorization

/-! ## Section 3: Multinomial Type-Class Cardinality and Exact Type-Class Equality -/

section TypeClassEquality

variable {G : Type} [AddCommGroup G] [Fintype G]

/-- Elementary factorial-power inequality: for all `a b : ℕ`,
    `(a! : ℝ) * (a : ℝ) ^ b ≤ (b! : ℝ) * (a : ℝ) ^ a`. -/
private lemma factorial_mul_pow_le (a b : ℕ) :
    (Nat.factorial a : ℝ) * (a : ℝ) ^ b ≤ (Nat.factorial b : ℝ) * (a : ℝ) ^ a := by
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb; simp
    · simp [zero_pow hb]
  · have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ha)
    rcases le_total a b with hab | hba
    · -- a ≤ b: b! ≥ a! * a^(b - a)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      have hfac : (Nat.factorial a : ℝ) * (a : ℝ) ^ d ≤ (Nat.factorial (a + d) : ℝ) := by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [pow_succ, ← mul_assoc, Nat.add_succ, Nat.factorial_succ, Nat.cast_mul]
          have hle : (a : ℝ) ≤ ((a + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ a + d + 1)
          have h1 : ((Nat.factorial a : ℝ) * (a : ℝ) ^ d) * (a : ℝ) ≤
              (Nat.factorial (a + d) : ℝ) * ((a + d + 1 : ℕ) : ℝ) :=
            mul_le_mul ih hle (le_of_lt ha_pos) (by positivity)
          linarith
      calc (Nat.factorial a : ℝ) * (a : ℝ) ^ (a + d)
          = ((Nat.factorial a : ℝ) * (a : ℝ) ^ d) * (a : ℝ) ^ a := by rw [pow_add]; ring
        _ ≤ (Nat.factorial (a + d) : ℝ) * (a : ℝ) ^ a :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
    · -- b ≤ a: a! ≤ b! * a^(a - b)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
      have hfac : (Nat.factorial (b + d) : ℝ) ≤ (Nat.factorial b : ℝ) * ((b + d : ℕ) : ℝ) ^ d := by
        suffices h : ∀ k : ℕ, k ≤ d →
            (Nat.factorial (b + k) : ℝ) ≤ (Nat.factorial b : ℝ) * ((b + d : ℕ) : ℝ) ^ k from
          h d (le_refl d)
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [pow_succ, ← mul_assoc, Nat.add_succ, Nat.factorial_succ, Nat.cast_mul]
          have hle : ((b + k + 1 : ℕ) : ℝ) ≤ ((b + d : ℕ) : ℝ) := by exact_mod_cast (by omega : b + k + 1 ≤ b + d)
          have h1 := mul_le_mul (ih (Nat.le_of_succ_le hk)) hle (by positivity) (by positivity)
          linarith
      calc (Nat.factorial (b + d) : ℝ) * ((b + d : ℕ) : ℝ) ^ b
          ≤ ((Nat.factorial b : ℝ) * ((b + d : ℕ) : ℝ) ^ d) * ((b + d : ℕ) : ℝ) ^ b :=
            mul_le_mul_of_nonneg_right hfac (by positivity)
        _ = (Nat.factorial b : ℝ) * ((b + d : ℕ) : ℝ) ^ (b + d) := by rw [pow_add]; ring

/-- Type class of length-`N` sequences with exact empirical counts `c : G → ℕ`. -/
private noncomputable def typeClass (N : ℕ) (c : G → ℕ) : Finset (Fin N → G) := by
  classical
  exact Finset.univ.filter (fun v => ∀ x : G, (Finset.univ.filter (fun i : Fin N => v i = x)).card = c x)

omit [AddCommGroup G] in
/-- Multinomial cardinality formula: `|typeClass N c| * ∏ x, (c x)! = N!` whenever `∑ x, c x = N`. -/
private lemma card_typeClass_mul_prod_factorial (N : ℕ) (c : G → ℕ)
    (hsum : ∑ x : G, c x = N) :
    (typeClass N c).card * (∏ x : G, Nat.factorial (c x)) = Nat.factorial N := by
  classical
  -- Count pairs (v, σ) via Equiv.Perm (Fin N) acting transitively on typeClass N c!
  -- First show typeClass N c is nonempty by induction on N.
  have hne : (typeClass N c).Nonempty := by
    revert c
    induction N with
    | zero =>
      intro c hsum
      refine ⟨Fin.elim0, ?_⟩
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      have h0 : c x = 0 := by
        have := Finset.single_le_sum (fun y _ => Nat.zero_le (c y)) (Finset.mem_univ x)
        omega
      simp [h0]
    | succ N ih =>
      intro c hsum
      have hex : ∃ x₀ : G, 0 < c x₀ := by
        by_contra hnone; push Not at hnone
        have h0 : ∑ x : G, c x = 0 := Finset.sum_eq_zero (fun x _ => Nat.le_zero.mp (hnone x))
        omega
      rcases hex with ⟨x₀, hx₀⟩
      let c' : G → ℕ := fun x => if x = x₀ then c x - 1 else c x
      have hsum' : ∑ x : G, c' x = N := by
        have hsplit := Finset.add_sum_erase Finset.univ c (Finset.mem_univ x₀)
        have hsplit' := Finset.add_sum_erase Finset.univ c' (Finset.mem_univ x₀)
        have hrest : ∑ x ∈ Finset.univ.erase x₀, c' x = ∑ x ∈ Finset.univ.erase x₀, c x :=
          Finset.sum_congr rfl (fun x hx => by simp [c', Finset.ne_of_mem_erase hx])
        have hc'0 : c' x₀ = c x₀ - 1 := by simp [c']
        rw [hc'0, hrest] at hsplit'
        rw [hsum] at hsplit
        omega
      obtain ⟨v', hv'⟩ := ih c' hsum'
      rw [typeClass, Finset.mem_filter] at hv'
      let v : Fin (N + 1) → G := Fin.cons x₀ v'
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩⟩
      have hcard : (Finset.univ.filter (fun i : Fin (N + 1) => v i = x)).card =
          (Finset.univ.filter (fun i : Fin N => v' i = x)).card + (if x₀ = x then 1 else 0) := by
        rw [Fin.card_filter_univ_succ]
        simp only [v, Fin.cons_zero, Fin.cons_succ]
        split_ifs <;> omega
      rw [hcard, hv'.2 x]
      by_cases hx : x = x₀
      · subst hx; simp [c']; omega
      · simp [c', hx, Ne.symm hx]
  obtain ⟨v₀, hv₀⟩ := hne
  rw [typeClass, Finset.mem_filter] at hv₀
  -- Define the canonical map φ : Equiv.Perm (Fin N) → typeClass N c sending σ ↦ v₀ ∘ σ.
  -- Show every fiber has size ∏ x, (c x)!
  have hfiber_card : ∀ v ∈ typeClass N c,
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => v₀ ∘ σ = v)).card =
        ∏ x : G, Nat.factorial (c x) := by
    intro v hv
    rw [typeClass, Finset.mem_filter] at hv
    -- Fiber is in bijection with ∏ x : G, Equiv.Perm {i : Fin N // v₀ i = x}
    let fib (w : Fin N → G) (x : G) := {i : Fin N // w i = x}
    have hcard_fib : ∀ (w : Fin N → G) (x : G),
        Fintype.card (fib w x) = (Finset.univ.filter (fun i : Fin N => w i = x)).card :=
      fun w x => Fintype.card_subtype _
    have hcard_eq : ∀ x : G, Fintype.card (fib v x) = Fintype.card (fib v₀ x) := fun x => by
      rw [hcard_fib, hcard_fib, hv.2 x, hv₀.2 x]
    let eFib : ∀ x : G, (fib v x) ≃ (fib v₀ x) := fun x => Fintype.equivOfCardEq (hcard_eq x)
    let toPerms : {σ : Equiv.Perm (Fin N) // v₀ ∘ σ = v} → (∀ x : G, Equiv.Perm (fib v₀ x)) :=
      fun ⟨σ, hσ⟩ x =>
        { toFun := fun a =>
            ⟨σ ((eFib x).symm a).1, by
              have h1 := congrFun hσ ((eFib x).symm a).1
              dsimp only [Function.comp] at h1
              exact h1.trans ((eFib x).symm a).2⟩
          invFun := fun b =>
            eFib x ⟨σ.symm b.1, by
              have h1 := congrFun hσ (σ.symm b.1)
              simp only [Function.comp, Equiv.apply_symm_apply] at h1
              exact h1.symm.trans b.2⟩
          left_inv := fun a => by apply Subtype.ext; simp
          right_inv := fun b => by apply Subtype.ext; simp }
    let fromPerms : (∀ x : G, Equiv.Perm (fib v₀ x)) → {σ : Equiv.Perm (Fin N) // v₀ ∘ σ = v} :=
      fun τ =>
        ⟨{ toFun := fun i => (τ (v i) (eFib (v i) ⟨i, rfl⟩)).1
           invFun := fun j => ((eFib (v₀ j)).symm ((τ (v₀ j)).symm ⟨j, rfl⟩)).1
           left_inv := fun i => by
             set a : fib v₀ (v i) := τ (v i) (eFib (v i) ⟨i, rfl⟩)
             have hmem : ∀ (x y : G) (hxy : y = x) (b : fib v₀ x),
                 ((eFib y).symm ((τ y).symm ⟨b.1, b.2.trans hxy.symm⟩)).1 =
                 ((eFib x).symm ((τ x).symm b)).1 := by
               intro x y hxy b; subst hxy; rfl
             have hstep := hmem (v i) (v₀ a.1) a.2 a
             change ((eFib (v₀ a.1)).symm ((τ (v₀ a.1)).symm ⟨a.1, rfl⟩)).1 = i
             rw [hstep]; simp [a]
           right_inv := fun j => by
             set b : fib v (v₀ j) := (eFib (v₀ j)).symm ((τ (v₀ j)).symm ⟨j, rfl⟩)
             have hmem : ∀ (x y : G) (hxy : y = x) (a : fib v x),
                 (τ y (eFib y ⟨a.1, a.2.trans hxy.symm⟩)).1 =
                 (τ x (eFib x a)).1 := by
               intro x y hxy a; subst hxy; rfl
             have hstep := hmem (v₀ j) (v b.1) b.2 b
             change (τ (v b.1) (eFib (v b.1) ⟨b.1, rfl⟩)).1 = j
             rw [hstep]; simp [b] },
         by
           funext i
           exact (τ (v i) (eFib (v i) ⟨i, rfl⟩)).2⟩
    have hbij : Fintype.card {σ : Equiv.Perm (Fin N) // v₀ ∘ σ = v} =
        Fintype.card (∀ x : G, Equiv.Perm (fib v₀ x)) := by
      refine Fintype.card_congr
        { toFun := toPerms
          invFun := fromPerms
          left_inv := fun ⟨σ, hσ⟩ => by
            apply Subtype.ext; ext i
            dsimp only [fromPerms, toPerms]
            simp
          right_inv := fun τ => by
            funext x; ext a
            set b : fib v x := (eFib x).symm a
            have hmem : ∀ (y : G) (hy : y = x) (u : fib v x),
                (τ y (eFib y ⟨u.1, u.2.trans hy.symm⟩)).1 =
                (τ x (eFib x u)).1 := by
              intro y hy u; subst hy; rfl
            have hstep := hmem (v b.1) b.2 b
            have hsimp : ((toPerms (fromPerms τ) x) a).1 =
                (τ (v b.1) (eFib (v b.1) ⟨b.1, rfl⟩)).1 := rfl
            rw [hsimp, hstep]
            simp [b] }
    have hcard_lhs : (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => v₀ ∘ σ = v)).card =
        Fintype.card {σ : Equiv.Perm (Fin N) // v₀ ∘ σ = v} :=
      (Fintype.card_subtype _).symm
    rw [hcard_lhs, hbij, Fintype.card_pi]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    rw [Fintype.card_perm, hcard_fib]
    exact congrArg Nat.factorial (hv₀.2 x)
  -- Partition Equiv.Perm (Fin N) by v₀ ∘ σ ∈ typeClass N c!
  have hmaps : ∀ σ : Equiv.Perm (Fin N), v₀ ∘ σ ∈ typeClass N c := by
    intro σ
    rw [typeClass, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun x => ?_⟩
    rw [← hv₀.2 x]
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro i₁ _ i₂ _ h; exact σ.injective h
    · intro j hj; refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩; simpa using hj
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm (Fin N) => v₀ ∘ σ)
    (s := Finset.univ) (t := typeClass N c) (fun σ _ => hmaps σ)
  rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hpart
  have hsum_const : ∑ v ∈ typeClass N c,
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => v₀ ∘ σ = v)).card =
      (typeClass N c).card * (∏ x : G, Nat.factorial (c x)) := by
    rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
  omega

omit [AddCommGroup G] in
/-- Key method-of-types lower bound (no Stirling required!):
    For any rational law `P` with exact counts `c x = N * P.p x` (`N ≥ 1`),
    `log_2 |typeClass N c| ≥ N * shannonH P - |G| * log_2 (N + 1)`. -/
private lemma log_card_typeClass_ge (P : FinLaw G) (N : ℕ) (hN : 0 < N)
    (c : G → ℕ) (hc : ∀ x : G, P.p x = (c x : ℝ) / (N : ℝ)) :
    (typeClass N c).Nonempty ∧
    (N : ℝ) * shannonH P - (Fintype.card G : ℝ) * Real.logb 2 ((N : ℝ) + 1) ≤
      Real.logb 2 ((typeClass N c).card : ℝ) := by
  classical
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_c : ∑ x : G, c x = N := by
    have h1 : (∑ x : G, (c x : ℝ)) / (N : ℝ) = 1 := by
      rw [Finset.sum_div]
      simpa [hc] using P.sum_eq_one
    have h2 : (∑ x : G, (c x : ℝ)) = (N : ℝ) := (div_eq_one_iff_eq (ne_of_gt hNpos)).mp h1
    exact_mod_cast (by simpa [Nat.cast_sum] using h2 : ((∑ x : G, c x : ℕ) : ℝ) = (N : ℝ))
  have hfac_c := card_typeClass_mul_prod_factorial N c hsum_c
  have hcard_pos : 0 < (typeClass N c).card := by
    by_contra h0; push Not at h0
    have h0' : (typeClass N c).card = 0 := Nat.le_zero.mp h0
    rw [h0', zero_mul] at hfac_c
    exact Nat.factorial_ne_zero N hfac_c.symm
  have hne : (typeClass N c).Nonempty := Finset.card_pos.mp hcard_pos
  refine ⟨hne, ?_⟩
  -- Compare P^N(typeClass N n) ≤ P^N(typeClass N c) for EVERY empirical count vector n!
  let PN : FinLaw (Fin N → G) := FinLaw.pi (fun _ : Fin N => P)
  have hPN_on_type : ∀ (n : G → ℕ) (v : Fin N → G), v ∈ typeClass N n →
      PN.p v = ∏ x : G, (P.p x) ^ (n x) := by
    intro n v hv
    rw [typeClass, Finset.mem_filter] at hv
    change ∏ i : Fin N, P.p (v i) = _
    rw [← Finset.prod_fiberwise_of_maps_to (t := Finset.univ) (g := v) (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl (fun x _ => ?_)
    have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin N => v i = x), P.p (v i) = P.p x := by
      intro i hi; rw [Finset.mem_filter] at hi; rw [hi.2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hv.2 x]
  have hmass_eq : ∀ (n : G → ℕ),
      ∑ v ∈ typeClass N n, PN.p v = ((typeClass N n).card : ℝ) * ∏ x : G, (P.p x) ^ (n x) := by
    intro n
    rw [Finset.sum_congr rfl (fun v hv => hPN_on_type n v hv), Finset.sum_const, nsmul_eq_mul]
  have hmode : ∀ (n : G → ℕ), ∑ x : G, n x = N →
      ∑ v ∈ typeClass N n, PN.p v ≤ ∑ v ∈ typeClass N c, PN.p v := by
    intro n hsum_n
    rw [hmass_eq n, hmass_eq c]
    have hfac_n : ((typeClass N n).card : ℝ) * (∏ x : G, (Nat.factorial (n x) : ℝ)) =
        (Nat.factorial N : ℝ) := by
      exact_mod_cast card_typeClass_mul_prod_factorial N n hsum_n
    have hfac_cR : ((typeClass N c).card : ℝ) * (∏ x : G, (Nat.factorial (c x) : ℝ)) =
        (Nat.factorial N : ℝ) := by
      exact_mod_cast hfac_c
    have hprod_fac_n_pos : 0 < ∏ x : G, (Nat.factorial (n x) : ℝ) :=
      Finset.prod_pos (fun x _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hprod_fac_c_pos : 0 < ∏ x : G, (Nat.factorial (c x) : ℝ) :=
      Finset.prod_pos (fun x _ => Nat.cast_pos.mpr (Nat.factorial_pos _))
    have hcard_n_eq : ((typeClass N n).card : ℝ) =
        (Nat.factorial N : ℝ) / (∏ x : G, (Nat.factorial (n x) : ℝ)) :=
      eq_div_of_mul_eq (ne_of_gt hprod_fac_n_pos) hfac_n
    have hcard_c_eq : ((typeClass N c).card : ℝ) =
        (Nat.factorial N : ℝ) / (∏ x : G, (Nat.factorial (c x) : ℝ)) :=
      eq_div_of_mul_eq (ne_of_gt hprod_fac_c_pos) hfac_cR
    rw [hcard_n_eq, hcard_c_eq]
    -- Clear positive denominators and factor out N! / N^N!
    have hPN_pow : ∀ (m : G → ℕ), ∑ x : G, m x = N →
        ∏ x : G, (P.p x) ^ (m x) = (∏ x : G, (c x : ℝ) ^ (m x)) / (N : ℝ) ^ N := by
      intro m hsm
      simp_rw [hc, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, hsm]
    rw [hPN_pow n hsum_n, hPN_pow c hsum_c]
    have hscale_nonneg : 0 ≤ (Nat.factorial N : ℝ) / (N : ℝ) ^ N := by positivity
    have hstep : (∏ x : G, (c x : ℝ) ^ (n x)) / (∏ x : G, (Nat.factorial (n x) : ℝ)) ≤
        (∏ x : G, (c x : ℝ) ^ (c x)) / (∏ x : G, (Nat.factorial (c x) : ℝ)) := by
      rw [div_le_div_iff₀ hprod_fac_n_pos hprod_fac_c_pos, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun x _ => by positivity) (fun x _ => ?_)
      have h := factorial_mul_pow_le (c x) (n x)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hstep hscale_nonneg
    calc (Nat.factorial N : ℝ) / (∏ x : G, (Nat.factorial (n x) : ℝ)) *
          ((∏ x : G, (c x : ℝ) ^ (n x)) / (N : ℝ) ^ N)
        = (Nat.factorial N : ℝ) / (N : ℝ) ^ N *
          ((∏ x : G, (c x : ℝ) ^ (n x)) / (∏ x : G, (Nat.factorial (n x) : ℝ))) := by ring
      _ ≤ (Nat.factorial N : ℝ) / (N : ℝ) ^ N *
          ((∏ x : G, (c x : ℝ) ^ (c x)) / (∏ x : G, (Nat.factorial (c x) : ℝ))) := hmul
      _ = (Nat.factorial N : ℝ) / (∏ x : G, (Nat.factorial (c x) : ℝ)) *
          ((∏ x : G, (c x : ℝ) ^ (c x)) / (N : ℝ) ^ N) := by ring
  -- Partition Fin N → G by empirical type ∈ (G → Fin (N + 1)), of cardinality (N + 1)^|G|!
  let empType (v : Fin N → G) : G → Fin (N + 1) :=
    fun x => ⟨(Finset.univ.filter (fun i : Fin N => v i = x)).card,
      Nat.lt_succ_of_le (le_trans (Finset.card_le_univ _) (by simp))⟩
  have hsum_all : (1 : ℝ) = ∑ t : G → Fin (N + 1),
      ∑ v ∈ Finset.univ.filter (fun v : Fin N → G => empType v = t), PN.p v := by
    rw [← PN.sum_eq_one, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := empType)
      (fun _ _ => Finset.mem_univ _)]
  have hbound_type : ∀ t : G → Fin (N + 1),
      ∑ v ∈ Finset.univ.filter (fun v : Fin N → G => empType v = t), PN.p v ≤
      ∑ v ∈ typeClass N c, PN.p v := by
    intro t
    by_cases hne_t : (Finset.univ.filter (fun v : Fin N → G => empType v = t)).Nonempty
    · obtain ⟨v, hv⟩ := hne_t
      rw [Finset.mem_filter] at hv
      have hsum_t : ∑ x : G, (t x).1 = N := by
        have hv_sum : ∑ x : G, (Finset.univ.filter (fun i : Fin N => v i = x)).card = N := by
          have := Finset.card_eq_sum_card_fiberwise (f := v) (s := Finset.univ) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)
          simpa using this.symm
        calc ∑ x : G, (t x).1
            = ∑ x : G, (Finset.univ.filter (fun i : Fin N => v i = x)).card := by
                refine Finset.sum_congr rfl (fun x _ => ?_)
                exact (congrArg (fun f : G → Fin (N + 1) => (f x).1) hv.2).symm
          _ = N := hv_sum
      have hfilt_eq : Finset.univ.filter (fun v : Fin N → G => empType v = t) =
          typeClass N (fun x => (t x).1) := by
        ext w; simp only [typeClass, empType, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h x; exact congrArg (fun f : G → Fin (N + 1) => (f x).1) h
        · intro h; funext x; exact Fin.ext (h x)
      rw [hfilt_eq]
      exact hmode (fun x => (t x).1) hsum_t
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne_t, Finset.sum_empty]
      exact Finset.sum_nonneg (fun v _ => PN.nonneg v)
  have h1_le : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (Fintype.card G) * (∑ v ∈ typeClass N c, PN.p v) := by
    calc (1 : ℝ)
        = ∑ t : G → Fin (N + 1),
            ∑ v ∈ Finset.univ.filter (fun v : Fin N → G => empType v = t), PN.p v := hsum_all
      _ ≤ ∑ _t : G → Fin (N + 1), (∑ v ∈ typeClass N c, PN.p v) :=
            Finset.sum_le_sum (fun t _ => hbound_type t)
      _ = (Fintype.card (G → Fin (N + 1)) : ℝ) * (∑ v ∈ typeClass N c, PN.p v) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((N + 1 : ℕ) : ℝ) ^ (Fintype.card G) * (∑ v ∈ typeClass N c, PN.p v) := by
            rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  -- Evaluate log_2 of both sides!
  have hprod_pos : 0 < ∏ x : G, (P.p x) ^ (c x) := by
    refine Finset.prod_pos (fun x _ => ?_)
    by_cases hcx : c x = 0
    · simp [hcx]
    · exact pow_pos (by rw [hc]; exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcx)) hNpos) _
  have hmass_pos : 0 < ∑ v ∈ typeClass N c, PN.p v := by
    rw [hmass_eq c]; exact mul_pos (Nat.cast_pos.mpr hcard_pos) hprod_pos
  have hlog_prod : Real.logb 2 (∏ x : G, (P.p x) ^ (c x)) = -(N : ℝ) * shannonH P := by
    rw [Real.logb_prod Finset.univ (fun x : G => (P.p x) ^ (c x)) (fun x _ => by
      by_cases hcx : c x = 0
      · rw [hcx, pow_zero]; exact one_ne_zero
      · exact ne_of_gt (pow_pos (by rw [hc]; exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcx)) hNpos) _))]
    unfold shannonH eta
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hcx : c x = 0
    · have hpx : P.p x = 0 := by rw [hc, hcx]; simp
      simp [hcx, hpx]
    · rw [Real.logb_pow]
      have hcx_eq : (c x : ℝ) = (N : ℝ) * P.p x := by rw [hc]; field_simp [ne_of_gt hNpos]
      rw [hcx_eq]; ring
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hlog_ineq : 0 ≤ Real.logb 2 (((N : ℝ) + 1) ^ (Fintype.card G) * (∑ v ∈ typeClass N c, PN.p v)) := by
    rw [← Real.logb_one (b := 2)]
    refine Real.logb_le_logb_of_le (by norm_num) zero_lt_one ?_
    simpa [Nat.cast_add, Nat.cast_one] using h1_le
  rw [Real.logb_mul (ne_of_gt (pow_pos hN1_pos _)) (ne_of_gt hmass_pos),
    Real.logb_pow, hmass_eq c,
    Real.logb_mul (ne_of_gt (Nat.cast_pos.mpr hcard_pos)) (ne_of_gt hprod_pos),
    hlog_prod] at hlog_ineq
  linarith

/-- Type-class implication for a single rational law `P` (sign-parametric). -/
private theorem typeClass_rational_law {m : ℕ} (hm : 2 ≤ m) {b : ℝ}
    (G : Type) [AddCommGroup G] [Fintype G] (ht : IsTorsion m G)
    (F : AdmissiblePenalty G) (useSum : Bool)
    (hcap : if useSum then IsKLSumCap m b else IsKLDiffCap m b)
    (P : FinLaw G) (D : ℕ) (hD : 0 < D) (c₀ : G → ℕ)
    (hc₀ : ∀ x : G, P.p x = (c₀ x : ℝ) / (D : ℝ)) :
    penMinSubgroup F - F.val P ≤
      b * (if useSum then ruzsaSum P P else ruzsaDiff P P) := by
  classical
  have hb0 : 0 ≤ b := by
    cases useSum
    · simp only [Bool.false_eq_true, ↓reduceIte] at hcap
      exact isKLDiffCap_nonneg hm hcap
    · simp only [↓reduceIte] at hcap
      exact isKLSumCap_nonneg hm hcap
  -- Prove for every k ≥ 1 that the error is at most (b + 1) * |G| * log_2(k*D + 1) / (k*D)
  have hstep : ∀ k : ℕ, 0 < k →
      penMinSubgroup F - F.val P ≤
        b * (if useSum then ruzsaSum P P else ruzsaDiff P P) +
        (b + 1) * (Fintype.card G : ℝ) * Real.logb 2 ((k * D : ℝ) + 1) / (k * D : ℝ) := by
    intro k hk
    set N : ℕ := k * D
    have hN : 0 < N := Nat.mul_pos hk hD
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let c : G → ℕ := fun x => k * c₀ x
    have hc : ∀ x : G, P.p x = (c x : ℝ) / (N : ℝ) := fun x => by
      rw [hc₀ x]
      simp only [c, N, Nat.cast_mul]
      field_simp [ne_of_gt (Nat.cast_pos.mpr hk : (0 : ℝ) < k),
        ne_of_gt (Nat.cast_pos.mpr hD : (0 : ℝ) < D)]
    obtain ⟨hA_ne, hlog_A⟩ := log_card_typeClass_ge P N hN c hc
    set A : Finset (Fin N → G) := typeClass N c
    let Y : FinLaw (Fin N → G) := FinLaw.uniform A hA_ne
    have hHY : shannonH Y = Real.logb 2 (A.card : ℝ) := shannonH_uniform A hA_ne
    -- Every coordinate marginal of Y equals P (by permutation symmetry of A)!
    have hY_coord : ∀ i : Fin N, Y.map (fun v => v i) = P := by
      intro i
      -- First show the count of v ∈ A with v i = x is independent of i
      have hcount_eq : ∀ j : Fin N, ∀ x : G,
          (A.filter (fun v => v j = x)).card = (A.filter (fun v => v i = x)).card := by
        intro j x
        let sw : Equiv.Perm (Fin N) := Equiv.swap i j
        refine Finset.card_bij (fun v _ => v ∘ sw) ?_ ?_ ?_
        · intro v hv
          rw [Finset.mem_filter] at hv ⊢
          refine ⟨?_, ?_⟩
          · rw [show A = typeClass N c from rfl, typeClass, Finset.mem_filter] at hv ⊢
            refine ⟨Finset.mem_univ _, fun y => ?_⟩
            rw [← hv.1.2 y]
            refine Finset.card_bij (fun r _ => sw r) ?_ ?_ ?_
            · intro r hr; simpa using hr
            · intro r₁ _ r₂ _ h; exact sw.injective h
            · intro r hr; refine ⟨sw.symm r, ?_, sw.apply_symm_apply r⟩; simpa using hr
          · simp [sw, hv.2]
        · intro v₁ _ v₂ _ h
          funext r
          have := congrFun h (sw.symm r)
          simpa using this
        · intro w hw
          rw [Finset.mem_filter] at hw
          refine ⟨w ∘ sw, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · rw [show A = typeClass N c from rfl, typeClass, Finset.mem_filter] at hw ⊢
            refine ⟨Finset.mem_univ _, fun y => ?_⟩
            rw [← hw.1.2 y]
            refine Finset.card_bij (fun r _ => sw r) ?_ ?_ ?_
            · intro r hr; simpa using hr
            · intro r₁ _ r₂ _ h; exact sw.injective h
            · intro r hr; refine ⟨sw.symm r, ?_, sw.apply_symm_apply r⟩; simpa using hr
          · simp [sw, hw.2]
          · funext r; simp [sw]
      ext x
      rw [FinLaw.map_p]
      have hsum_A : ∑ v ∈ Finset.univ.filter (fun v : Fin N → G => v i = x), Y.p v =
          ((A.filter (fun v => v i = x)).card : ℝ) / (A.card : ℝ) := by
        have h1 : ∑ v ∈ Finset.univ.filter (fun v : Fin N → G => v i = x), Y.p v =
            ∑ v ∈ A.filter (fun v => v i = x), (A.card : ℝ)⁻¹ := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine (Finset.sum_subset (Finset.subset_univ A) (fun v _ hvA => ?_)).symm.trans ?_
          · have h0 : Y.p v = 0 := by unfold Y; rw [FinLaw.uniform_p]; simp [hvA]
            simp [h0]
          · refine Finset.sum_congr rfl (fun v hvA => ?_)
            have hYp : Y.p v = (A.card : ℝ)⁻¹ := by unfold Y; rw [FinLaw.uniform_p]; simp [hvA]
            rw [hYp]
        rw [h1, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [hsum_A, hc x]
      -- Double count ∑ j, |{v ∈ A | v j = x}| = ∑ v ∈ A, |{j | v j = x}| = |A| * c x
      have hdouble : N * (A.filter (fun v => v i = x)).card = A.card * c x := by
        calc N * (A.filter (fun v => v i = x)).card
            = ∑ j : Fin N, (A.filter (fun v => v j = x)).card := by
                simp_rw [hcount_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          _ = ∑ j : Fin N, ∑ v ∈ A, if v j = x then 1 else 0 := by
                simp_rw [Finset.card_filter]
          _ = ∑ v ∈ A, ∑ j : Fin N, if v j = x then 1 else 0 := Finset.sum_comm
          _ = ∑ v ∈ A, c x := by
                refine Finset.sum_congr rfl (fun v hv => ?_)
                rw [← Finset.card_filter]
                exact (Finset.mem_filter.mp hv).2 x
          _ = A.card * c x := by rw [Finset.sum_const, smul_eq_mul]
      have hdoubleR : (N : ℝ) * ((A.filter (fun v => v i = x)).card : ℝ) = (A.card : ℝ) * (c x : ℝ) := by
        exact_mod_cast hdouble
      have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_ne.card_pos
      field_simp [ne_of_gt hApos, ne_of_gt hNpos]
      linarith
    -- Subadditivity: H(Y ± Y') ≤ N * H(P ± P')
    have hY_op_le : (if useSum then shannonH (Y.convAdd Y) else shannonH (Y.convSub Y)) ≤
        (N : ℝ) * (if useSum then shannonH (P.convAdd P) else shannonH (P.convSub P)) := by
      -- For any law Z on Fin N → G, H(Z) ≤ ∑ j, H(Z.map (· j)) by shannonH_chain_pi!
      have hsubadd : ∀ Z : FinLaw (Fin N → G),
          shannonH Z ≤ ∑ j : Fin N, shannonH (Z.map (fun v => v j)) := by
        intro Z
        rw [shannonH_chain_pi Z]
        refine Finset.sum_le_sum (fun j _ => ?_)
        have h := condH_le_fst (Z.map (fun v => (v j, tuplePrefix j.1 (Nat.le_of_lt j.2) v)))
        have hfst : (Z.map (fun v => (v j, tuplePrefix j.1 (Nat.le_of_lt j.2) v))).fst =
            Z.map (fun v => v j) := by
          unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
        rwa [hfst] at h
      cases useSum
      · simp only [Bool.false_eq_true, ↓reduceIte]
        calc shannonH (Y.convSub Y)
            ≤ ∑ j : Fin N, shannonH ((Y.convSub Y).map (fun v => v j)) := hsubadd _
          _ = ∑ _j : Fin N, shannonH (P.convSub P) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                have hj : (Y.convSub Y).map (fun v => v j) = P.convSub P := by
                  have h := shannonH_map_convSub_eq (Pi.evalAddMonoidHom (fun _ : Fin N => G) j) Y Y
                  change (Y.convSub Y).map (Pi.evalAddMonoidHom (fun _ : Fin N => G) j) = P.convSub P
                  rw [h]
                  have hyj : Y.map (Pi.evalAddMonoidHom (fun _ : Fin N => G) j) = P := hY_coord j
                  rw [hyj]
                rw [hj]
          _ = (N : ℝ) * shannonH (P.convSub P) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · simp only [↓reduceIte]
        calc shannonH (Y.convAdd Y)
            ≤ ∑ j : Fin N, shannonH ((Y.convAdd Y).map (fun v => v j)) := hsubadd _
          _ = ∑ _j : Fin N, shannonH (P.convAdd P) := by
                refine Finset.sum_congr rfl (fun j _ => ?_)
                have hj : (Y.convAdd Y).map (fun v => v j) = P.convAdd P := by
                  have h := shannonH_map_convAdd_eq (Pi.evalAddMonoidHom (fun _ : Fin N => G) j) Y Y
                  change (Y.convAdd Y).map (Pi.evalAddMonoidHom (fun _ : Fin N => G) j) = P.convAdd P
                  rw [h]
                  have hyj : Y.map (Pi.evalAddMonoidHom (fun _ : Fin N => G) j) = P := hY_coord j
                  rw [hyj]
                rw [hj]
          _ = (N : ℝ) * shannonH (P.convAdd P) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- Apply IsKLDiffCap / IsKLSumCap to Y on the m-torsion group Fin N → G!
    have htN : IsTorsion m (Fin N → G) := fun v => funext (fun i => ht (v i))
    have hKL : subgroupKL Y ≤
        b * ((if useSum then shannonH (Y.convAdd Y) else shannonH (Y.convSub Y)) - shannonH Y) := by
      cases useSum
      · simp only [Bool.false_eq_true, ↓reduceIte] at hcap ⊢
        exact hcap.apply htN Y
      · simp only [↓reduceIte] at hcap ⊢
        exact hcap.apply htN Y
    obtain ⟨W, hW⟩ := exists_subgroupKL Y
    obtain ⟨t, ht_max⟩ := exists_maxCosetMass Y.toSubLaw W
    set S : Finset (Fin N → G) := A.filter (fun v => v - t ∈ W)
    have hcoset_eq : cosetMass Y.toSubLaw W t = (S.card : ℝ) / (A.card : ℝ) := by
      unfold cosetMass FinLaw.toSubLaw
      have hbij : ∑ h ∈ subgroupFinset W, Y.p (t + h) =
          ∑ v ∈ Finset.univ.filter (fun v => v - t ∈ W), Y.p v := by
        refine Finset.sum_bij (fun h _ => t + h) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro h hh
          rw [mem_subgroupFinset] at hh
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by simpa using hh⟩
        · intro h₁ _ h₂ _ h; exact add_left_cancel h
        · intro v hv
          rw [Finset.mem_filter] at hv
          exact ⟨v - t, (mem_subgroupFinset W _).mpr hv.2, by abel⟩
      change ∑ h ∈ subgroupFinset W, Y.p (t + h) = _
      rw [hbij]
      have h1 : ∑ v ∈ Finset.univ.filter (fun v => v - t ∈ W), Y.p v =
          ∑ v ∈ S, (A.card : ℝ)⁻¹ := by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine (Finset.sum_subset (Finset.subset_univ A) (fun v _ hvA => ?_)).symm.trans ?_
        · have h0 : Y.p v = 0 := by unfold Y; rw [FinLaw.uniform_p]; simp [hvA]
          simp [h0]
        · refine Finset.sum_congr rfl (fun v hvA => ?_)
          have hYp : Y.p v = (A.card : ℝ)⁻¹ := by unfold Y; rw [FinLaw.uniform_p]; simp [hvA]
          rw [hYp]
      rw [h1, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hMpos : 0 < S.card := by
      have hpos := maxCosetMass_pos Y.toSubLaw W
      rw [← ht_max, hcoset_eq] at hpos
      have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_ne.card_pos
      have hSpos : (0 : ℝ) < S.card := (div_pos_iff_of_pos_right hApos).mp hpos
      exact_mod_cast hSpos
    have hS_ne : S.Nonempty := Finset.card_pos.mp hMpos
    have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_ne.card_pos
    have hMposR : (0 : ℝ) < S.card := Nat.cast_pos.mpr hMpos
    have hKL_expanded :
        Real.logb 2 (Fintype.card W : ℝ) + Real.logb 2 (A.card : ℝ) -
          2 * Real.logb 2 (S.card : ℝ) ≤
        b * ((if useSum then shannonH (Y.convAdd Y) else shannonH (Y.convSub Y)) -
          Real.logb 2 (A.card : ℝ)) := by
      rw [← hW, klObjective, Nat.card_eq_fintype_card, ← ht_max, hcoset_eq, hHY,
        Real.logb_div (ne_of_gt hMposR) (ne_of_gt hApos)] at hKL
      linarith
    -- Chain lift F^[N] on Z = uniform S!
    let Z : FinLaw (Fin N → G) := FinLaw.uniform S hS_ne
    have hHZ : shannonH Z = Real.logb 2 (S.card : ℝ) := shannonH_uniform S hS_ne
    -- Z + U_W = (U_W).translate t because every v ∈ S lies in t + W!
    have hZ_conv : Z.convAdd (FinLaw.uniformSubgroup W) = (FinLaw.uniformSubgroup W).translate t := by
      ext u
      rw [FinLaw.convAdd_p, FinLaw.translate_p]
      have hUW : ∀ w : Fin N → G, (FinLaw.uniformSubgroup W).p w =
          if w ∈ W then (Fintype.card W : ℝ)⁻¹ else 0 := fun w => by
        rw [FinLaw.uniformSubgroup, FinLaw.uniform_p]
        simp [mem_subgroupFinset, card_subgroupFinset]
      have hZp : ∀ v : Fin N → G, Z.p v = if v ∈ S then (S.card : ℝ)⁻¹ else 0 := fun v => by
        unfold Z; rw [FinLaw.uniform_p]
      simp_rw [hUW, mul_ite, mul_zero]
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      by_cases hu : u - t ∈ W
      · simp only [hu, ↓reduceIte]
        have hsum1 : ∑ w ∈ Finset.univ.filter (fun w => w ∈ W), Z.p (u - w) = 1 := by
          calc ∑ w ∈ Finset.univ.filter (fun w => w ∈ W), Z.p (u - w)
              = ∑ w : Fin N → G, Z.p (u - w) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_congr rfl (fun w _ => ?_)
                  by_cases hw : w ∈ W
                  · simp [hw]
                  · simp only [hw, ↓reduceIte]
                    rw [hZp]
                    have hnotS : u - w ∉ S := by
                      intro hvS
                      have hvt : (u - w) - t ∈ W := (Finset.mem_filter.mp hvS).2
                      have hwW : w ∈ W := by
                        have h1 : w = (u - t) - ((u - w) - t) := by abel
                        rw [h1]; exact W.sub_mem hu hvt
                      exact hw hwW
                    simp [hnotS]
            _ = ∑ v : Fin N → G, Z.p v :=
                  Fintype.sum_equiv (Equiv.subLeft u) _ _ (fun _ => rfl)
            _ = 1 := Z.sum_eq_one
        rw [hsum1, one_mul]
      · simp only [hu, ↓reduceIte]
        refine mul_eq_zero_of_left (Finset.sum_eq_zero (fun w hw => ?_)) _
        rw [Finset.mem_filter] at hw
        rw [hZp]
        have hnotS : u - w ∉ S := by
          intro hvS
          have hvt : (u - w) - t ∈ W := (Finset.mem_filter.mp hvS).2
          have huW : u - t ∈ W := by
            have h1 : u - t = ((u - w) - t) + w := by abel
            rw [h1]; exact W.add_mem hvt hw.2
          exact hu huW
        simp [hnotS]
    -- Smoothing cost of Z by U_W under F^[N]:
    have hsmooth_FN : (N : ℝ) * penMinSubgroup F - (F.chainLift N).val Z ≤
        Real.logb 2 (Fintype.card W : ℝ) - Real.logb 2 (S.card : ℝ) := by
      have h1 := penMinSubgroup_chainLift_ge F N
      have h2 := penMinSubgroup_le (F.chainLift N) W
      have h3 := (abs_le.mp ((F.chainLift N).admissible_convAdd Z (FinLaw.uniformSubgroup W))).2
      rw [hZ_conv, (F.chainLift N).translate_inv, shannonH_translate,
        shannonH_uniformSubgroup, Nat.card_eq_fintype_card, hHZ] at h3
      linarith
    -- Concavity of F + H on the coordinate marginals of Z (whose average is P!):
    have hconc_FN : (F.chainLift N).val Z + Real.logb 2 (S.card : ℝ) ≤
        (N : ℝ) * (F.val P + shannonH P) := by
      have hcl := F.chainLift_val_add_shannonH_le N Z
      rw [hHZ] at hcl
      -- Build J_avg : FinLaw (G × Fin N) with J_avg.snd = uniform (Fin N) and condSnd j = Z.map (· j)
      have hFinN_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
        ⟨⟨0, hN⟩, Finset.mem_univ _⟩
      let uN : FinLaw (Fin N) := FinLaw.uniform Finset.univ hFinN_ne
      let J_avg : FinLaw (G × Fin N) :=
        (uN.bind (fun j => Z.map (fun v => v j))).map Prod.swap
      have hJ_snd : J_avg.snd = uN := by
        ext j
        unfold J_avg FinLaw.snd
        rw [FinLaw.map_comp, FinLaw.map_p]
        have hfilt : Finset.univ.filter (fun p : Fin N × G => (Prod.snd ∘ Prod.swap) p = j) =
            Finset.univ.image (fun x : G => (j, x)) := by
          ext ⟨j', x⟩; simp [eq_comm]
        rw [hfilt, Finset.sum_image (fun x₁ _ x₂ _ h => (Prod.mk.inj h).2)]
        change ∑ x : G, uN.p j * (Z.map (fun v => v j)).p x = uN.p j
        rw [← Finset.mul_sum, (Z.map (fun v => v j)).sum_eq_one, mul_one]
      have hJ_cond : ∀ j : Fin N, J_avg.condSnd j = Z.map (fun v => v j) := by
        intro j
        have hjpos : 0 < J_avg.snd.p j := by
          rw [hJ_snd]; unfold uN; rw [FinLaw.uniform_p]
          simp [Finset.card_univ, hNpos]
        ext x
        rw [J_avg.condSnd_p_of_pos hjpos, hJ_snd]
        unfold J_avg
        have hswap : ((uN.bind (fun j => Z.map (fun v => v j))).map Prod.swap).p (x, j) =
            (uN.bind (fun j => Z.map (fun v => v j))).p (j, x) :=
          FinLaw.map_p_of_equiv _ (Equiv.prodComm _ _) (x, j)
        rw [hswap]
        change uN.p j * (Z.map (fun v => v j)).p x / uN.p j = _
        have hu_pos : 0 < uN.p j := by rwa [← hJ_snd]
        exact mul_div_cancel_left₀ _ (ne_of_gt hu_pos)
      have hJ_fst : J_avg.fst = P := by
        ext x
        rw [FinLaw.fst_p]
        have hterm : ∀ j : Fin N, J_avg.p (x, j) = (N : ℝ)⁻¹ * (Z.map (fun v => v j)).p x := fun j => by
          have hswap : J_avg.p (x, j) = (uN.bind (fun j => Z.map (fun v => v j))).p (j, x) :=
            FinLaw.map_p_of_equiv _ (Equiv.prodComm _ _) (x, j)
          rw [hswap]
          change uN.p j * _ = _
          unfold uN; rw [FinLaw.uniform_p]; simp [Finset.card_univ]
        simp_rw [hterm, ← Finset.mul_sum]
        -- Compute ∑ j, (Z.map (· j)).p x = (1 / |S|) * ∑ v ∈ S, count(v, x) = c x!
        have hsum_Z : ∑ j : Fin N, (Z.map (fun v => v j)).p x = (c x : ℝ) := by
          have h1 : ∀ j : Fin N, (Z.map (fun v => v j)).p x =
              ∑ v ∈ S, if v j = x then (S.card : ℝ)⁻¹ else 0 := fun j => by
            rw [FinLaw.map_p, Finset.sum_filter]
            refine (Finset.sum_subset (Finset.subset_univ S) (fun v _ hvS => ?_)).symm.trans ?_
            · have h0 : Z.p v = 0 := by unfold Z; rw [FinLaw.uniform_p]; simp [hvS]
              simp [h0]
            · refine Finset.sum_congr rfl (fun v hvS => ?_)
              have hZp : Z.p v = (S.card : ℝ)⁻¹ := by unfold Z; rw [FinLaw.uniform_p]; simp [hvS]
              rw [hZp]
          simp_rw [h1]
          rw [Finset.sum_comm]
          have hinner : ∀ v ∈ S, (∑ j : Fin N, if v j = x then (S.card : ℝ)⁻¹ else 0) =
              (c x : ℝ) * (S.card : ℝ)⁻¹ := by
            intro v hv
            have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
            have hcnt := (Finset.mem_filter.mp hvA).2 x
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
          rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
          rw [mul_left_comm, mul_inv_cancel₀ (ne_of_gt hMposR), mul_one]
        rw [hsum_Z, hc x, div_eq_inv_mul]
      have hcv := F.condVal_add_condH_le J_avg
      rw [hJ_fst] at hcv
      have hlhs_cv : F.condVal J_avg + condH J_avg =
          (N : ℝ)⁻¹ * ∑ j : Fin N, (F.val (Z.map (fun v => v j)) + shannonH (Z.map (fun v => v j))) := by
        unfold AdmissiblePenalty.condVal condH
        rw [hJ_snd, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hJ_cond j]
        have hu : uN.p j = (N : ℝ)⁻¹ := by unfold uN; rw [FinLaw.uniform_p]; simp [Finset.card_univ]
        rw [hu]; ring
      rw [hlhs_cv] at hcv
      have hmul := mul_le_mul_of_nonneg_left hcv (le_of_lt hNpos)
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hNpos), one_mul] at hmul
      linarith
    -- Combine hsmooth_FN, hconc_FN, hKL_expanded, hY_op_le, hlog_A!
    have hcomb : (N : ℝ) * (penMinSubgroup F - F.val P) ≤
        b * (N : ℝ) * (if useSum then ruzsaSum P P else ruzsaDiff P P) +
        (b + 1) * (Fintype.card G : ℝ) * Real.logb 2 ((N : ℝ) + 1) := by
      have h1 : (N : ℝ) * (penMinSubgroup F - F.val P) ≤
          (Real.logb 2 (Fintype.card W : ℝ) + Real.logb 2 (A.card : ℝ) - 2 * Real.logb 2 (S.card : ℝ)) +
          ((N : ℝ) * shannonH P - Real.logb 2 (A.card : ℝ)) := by linarith
      have h2 : (if useSum then shannonH (Y.convAdd Y) else shannonH (Y.convSub Y)) -
            Real.logb 2 (A.card : ℝ) ≤
          (N : ℝ) * (if useSum then ruzsaSum P P else ruzsaDiff P P) +
          ((N : ℝ) * shannonH P - Real.logb 2 (A.card : ℝ)) := by
        cases useSum
        · simp only [Bool.false_eq_true, ↓reduceIte, ruzsaDiff_self] at hY_op_le ⊢; linarith
        · simp only [↓reduceIte, ruzsaSum_self] at hY_op_le ⊢; linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hb0
      have h4 : (b + 1) * ((N : ℝ) * shannonH P - Real.logb 2 (A.card : ℝ)) ≤
          (b + 1) * ((Fintype.card G : ℝ) * Real.logb 2 ((N : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    have hdiv := (div_le_div_iff_of_pos_right hNpos).mpr hcomb
    have hcast : (N : ℝ) = (k * D : ℝ) := by simp [N]
    rw [hcast] at hdiv
    have hNne : (k * D : ℝ) ≠ 0 := by rw [← hcast]; exact ne_of_gt hNpos
    have hlhs : (k * D : ℝ) * (penMinSubgroup F - F.val P) / (k * D : ℝ) =
        penMinSubgroup F - F.val P := mul_div_cancel_left₀ _ hNne
    have hrhs : (b * (k * D : ℝ) * (if useSum then ruzsaSum P P else ruzsaDiff P P) +
          (b + 1) * (Fintype.card G : ℝ) * Real.logb 2 ((k * D : ℝ) + 1)) / (k * D : ℝ) =
        b * (if useSum then ruzsaSum P P else ruzsaDiff P P) +
        (b + 1) * (Fintype.card G : ℝ) * Real.logb 2 ((k * D : ℝ) + 1) / (k * D : ℝ) := by
      rw [add_div]; congr 1; field_simp [hNne]
    rw [hlhs, hrhs] at hdiv
    exact hdiv
  -- Take k → ∞ using elementary log_2(x + 1) / x ≤ 2 / √x (or log(1 + u) ≤ u on √x)!
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (penMinSubgroup F - F.val P) -
    b * (if useSum then ruzsaSum P P else ruzsaDiff P P)
  have hε : 0 < ε := sub_pos.mpr hlt
  -- Elementary bound: for any y ≥ 1, logb 2 (y + 1) ≤ 4 * √y (since ln(y + 1) = 2 ln(√(y+1)) ≤ 2 √(y+1) ≤ 2 √(2y))
  have hlog_sqrt : ∀ y : ℝ, 1 ≤ y → Real.logb 2 (y + 1) / y ≤ 6 / Real.sqrt y := by
    intro y hy
    have hypos : 0 < y := lt_of_lt_of_le zero_lt_one hy
    have hsq : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
    have hln2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hln : Real.log (y + 1) ≤ 2 * Real.sqrt (y + 1) := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < y + 1))
      have hsq2 : Real.log (y + 1) = 2 * Real.log (Real.sqrt (y + 1)) := by
        rw [Real.log_sqrt (by linarith)]; ring
      linarith
    have hsqrt_le : Real.sqrt (y + 1) ≤ 3 / 2 * Real.sqrt y := by
      have h1 : y + 1 ≤ (3 / 2) ^ 2 * y := by nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)] at h2
      exact h2
    have hlogb_le : Real.logb 2 (y + 1) ≤ 6 * Real.sqrt y := by
      rw [Real.logb]
      have h1 : Real.log (y + 1) ≤ 3 * Real.sqrt y := by linarith
      have h2 : Real.log (y + 1) / Real.log 2 ≤ (3 * Real.sqrt y) / (1 / 2) := by
        calc Real.log (y + 1) / Real.log 2
            ≤ (3 * Real.sqrt y) / Real.log 2 := div_le_div_of_nonneg_right h1 (by linarith)
          _ ≤ (3 * Real.sqrt y) / (1 / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hln2
      linarith
    calc Real.logb 2 (y + 1) / y
        ≤ (6 * Real.sqrt y) / y := div_le_div_of_nonneg_right hlogb_le (le_of_lt hypos)
      _ = 6 / Real.sqrt y := by
            calc (6 * Real.sqrt y) / y
                = (6 * Real.sqrt y) / (Real.sqrt y * Real.sqrt y) := by
                    rw [Real.mul_self_sqrt (le_of_lt hypos)]
              _ = 6 / Real.sqrt y := mul_div_mul_right 6 (Real.sqrt y) (ne_of_gt hsq)
  -- Pick k large enough so (b + 1) * |G| * 6 / √(k * D) < ε
  set C : ℝ := (b + 1) * (Fintype.card G : ℝ) * 6
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt ((C / ε) ^ 2 + 1)
  have hk_pos : 0 < k := by
    have h0 : (0 : ℝ) < (C / ε) ^ 2 + 1 := by positivity
    exact_mod_cast lt_trans h0 hk
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hkD_ge1 : (1 : ℝ) ≤ (k * D : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    nlinarith
  have hstep_k := hstep k hk_pos
  have hls := hlog_sqrt (k * D : ℝ) hkD_ge1
  have herr_le : (b + 1) * (Fintype.card G : ℝ) * Real.logb 2 ((k * D : ℝ) + 1) / (k * D : ℝ) ≤
      C / Real.sqrt (k * D : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hls (by positivity : 0 ≤ (b + 1) * (Fintype.card G : ℝ))
    calc (b + 1) * (Fintype.card G : ℝ) * Real.logb 2 ((k * D : ℝ) + 1) / (k * D : ℝ)
        = (b + 1) * (Fintype.card G : ℝ) * (Real.logb 2 ((k * D : ℝ) + 1) / (k * D : ℝ)) := by ring
      _ ≤ (b + 1) * (Fintype.card G : ℝ) * (6 / Real.sqrt (k * D : ℝ)) := hmul
      _ = C / Real.sqrt (k * D : ℝ) := by dsimp only [C]; ring
  have hsq_gt : C / ε < Real.sqrt (k * D : ℝ) := by
    have h1 : (C / ε) ^ 2 < (k * D : ℝ) := by
      have hk1 : (C / ε) ^ 2 < (k : ℝ) := by linarith
      nlinarith
    calc C / ε = Real.sqrt ((C / ε) ^ 2) := (Real.sqrt_sq (div_nonneg hC0 (le_of_lt hε))).symm
      _ < Real.sqrt (k * D : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  have hC_lt : C / Real.sqrt (k * D : ℝ) < ε := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    have := (div_lt_iff₀ hε).mp hsq_gt
    linarith
  linarith

/-- Rational approximation on the finite probability simplex: for any law `X : FinLaw G`
    and `K ≥ 1`, there exists a rational law `P` with denominator `K` satisfying
    `‖P.p x - X.p x‖ ≤ |G| / K` for every `x : G`. -/
private lemma exists_rational_approx (X : FinLaw G) (K : ℕ) (hK : 0 < K) :
    ∃ (P : FinLaw G) (c : G → ℕ),
      (∀ x : G, P.p x = (c x : ℝ) / (K : ℝ)) ∧
      (∀ x : G, |P.p x - X.p x| ≤ (Fintype.card G : ℝ) / (K : ℝ)) := by
  classical
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let x₀ : G := 0
  let cRest : G → ℕ := fun x => Nat.floor ((K : ℝ) * X.p x)
  have hsum_le : ∑ x ∈ Finset.univ.erase x₀, cRest x ≤ K := by
    have h1 : ∑ x ∈ Finset.univ.erase x₀, (cRest x : ℝ) ≤ (K : ℝ) := by
      calc ∑ x ∈ Finset.univ.erase x₀, (cRest x : ℝ)
          ≤ ∑ x ∈ Finset.univ.erase x₀, (K : ℝ) * X.p x :=
            Finset.sum_le_sum (fun x _ => Nat.floor_le (mul_nonneg (le_of_lt hKpos) (X.nonneg x)))
        _ ≤ ∑ x : G, (K : ℝ) * X.p x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun x _ _ => mul_nonneg (le_of_lt hKpos) (X.nonneg x))
        _ = (K : ℝ) := by rw [← Finset.mul_sum, X.sum_eq_one, mul_one]
    exact_mod_cast (by simpa [Nat.cast_sum] using h1 :
      ((∑ x ∈ Finset.univ.erase x₀, cRest x : ℕ) : ℝ) ≤ (K : ℝ))
  let c : G → ℕ := fun x => if x = x₀ then K - ∑ y ∈ Finset.univ.erase x₀, cRest y else cRest x
  have hsum_c : ∑ x : G, c x = K := by
    rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ x₀)]
    have hrest : ∑ x ∈ Finset.univ.erase x₀, c x = ∑ x ∈ Finset.univ.erase x₀, cRest x :=
      Finset.sum_congr rfl (fun x hx => by simp [c, Finset.ne_of_mem_erase hx])
    simp only [c, ↓reduceIte, hrest]
    omega
  let P : FinLaw G :=
    { p := fun x => (c x : ℝ) / (K : ℝ)
      nonneg := fun x => by positivity
      sum_eq_one := by
        rw [← Finset.sum_div, ← Nat.cast_sum, hsum_c, div_self (ne_of_gt hKpos)] }
  refine ⟨P, c, fun _ => rfl, fun x => ?_⟩
  have hrest_err : ∀ y : G, y ≠ x₀ → |(cRest y : ℝ) - (K : ℝ) * X.p y| ≤ 1 := by
    intro y _
    have hlo : (cRest y : ℝ) ≤ (K : ℝ) * X.p y :=
      Nat.floor_le (mul_nonneg (le_of_lt hKpos) (X.nonneg y))
    have hhi : (K : ℝ) * X.p y < (cRest y : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    rw [abs_le]; constructor <;> linarith
  by_cases hx : x = x₀
  · subst hx
    have hdiff : (c x₀ : ℝ) - (K : ℝ) * X.p x₀ =
        ∑ y ∈ Finset.univ.erase x₀, ((K : ℝ) * X.p y - (cRest y : ℝ)) := by
      have hK_eq : (K : ℝ) = ∑ y : G, (K : ℝ) * X.p y := by
        rw [← Finset.mul_sum, X.sum_eq_one, mul_one]
      have hsplit := Finset.add_sum_erase Finset.univ (fun y => (K : ℝ) * X.p y) (Finset.mem_univ x₀)
      have hc0 : (c x₀ : ℝ) = (K : ℝ) - ∑ y ∈ Finset.univ.erase x₀, (cRest y : ℝ) := by
        simp only [c, ↓reduceIte]
        rw [Nat.cast_sub hsum_le, Nat.cast_sum]
      rw [hc0, Finset.sum_sub_distrib]; linarith
    have habs : |(c x₀ : ℝ) - (K : ℝ) * X.p x₀| ≤ (Fintype.card G : ℝ) := by
      rw [hdiff]
      calc |∑ y ∈ Finset.univ.erase x₀, ((K : ℝ) * X.p y - (cRest y : ℝ))|
          ≤ ∑ y ∈ Finset.univ.erase x₀, |(K : ℝ) * X.p y - (cRest y : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ Finset.univ.erase x₀, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun y hy => ?_)
            rw [abs_sub_comm]
            exact hrest_err y (Finset.ne_of_mem_erase hy)
        _ = ((Finset.univ.erase x₀).card : ℝ) := by simp
        _ ≤ (Fintype.card G : ℝ) := by
            exact_mod_cast (le_trans (Finset.card_le_univ _) (by simp))
    have hPdiff : P.p x₀ - X.p x₀ = ((c x₀ : ℝ) - (K : ℝ) * X.p x₀) / (K : ℝ) := by
      change (c x₀ : ℝ) / (K : ℝ) - X.p x₀ = _
      field_simp [ne_of_gt hKpos]
    rw [hPdiff, abs_div, abs_of_pos hKpos]
    exact div_le_div_of_nonneg_right habs (le_of_lt hKpos)
  · have hPdiff : P.p x - X.p x = ((cRest x : ℝ) - (K : ℝ) * X.p x) / (K : ℝ) := by
      change (c x : ℝ) / (K : ℝ) - X.p x = _
      simp only [c, hx, ↓reduceIte]
      field_simp [ne_of_gt hKpos]
    rw [hPdiff, abs_div, abs_of_pos hKpos]
    have hcard1 : (1 : ℝ) ≤ (Fintype.card G : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := G)
    exact div_le_div_of_nonneg_right (le_trans (hrest_err x hx) hcard1) (le_of_lt hKpos)

private lemma continuous_finset_sum_real {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | insert a s ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have h2 : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = (fun x => f a x + ∑ i ∈ s, f i x) :=
      funext (fun x => Finset.sum_insert ha)
    rw [heq]
    exact Continuous.add h1 h2

/-- Continuity of diagonal `ruzsaDiff` on the probability simplex (direct, no product topology). -/
private lemma continuous_ruzsaDiff_self :
    Continuous (fun s : Simplex G => ruzsaDiff (simplexToLaw s.2) (simplexToLaw s.2)) := by
  have hrw : (fun s : Simplex G => ruzsaDiff (simplexToLaw s.2) (simplexToLaw s.2)) =
      (fun s : Simplex G =>
        (∑ z : G, eta (∑ y : G, s.1 (z + y) * s.1 y)) - shannonH (simplexToLaw s.2)) := by
    funext s
    rw [ruzsaDiff_self]
    congr 1
    unfold shannonH
    refine Finset.sum_congr rfl (fun z _ => congrArg eta ?_)
    rw [FinLaw.convSub_eq_convAdd_neg, FinLaw.convAdd_p]
    refine (Fintype.sum_equiv (Equiv.neg G) _ _ (fun y => ?_)).symm
    rw [FinLaw.neg_p]
    change s.1 (z + y) * s.1 y = s.1 (z - -y) * s.1 (- -y)
    simp [sub_neg_eq_add]
  rw [hrw]
  refine (continuous_finset_sum_real _ _ (fun z _ => continuous_eta.comp
    (continuous_finset_sum_real _ _ (fun y _ =>
      ((continuous_apply (z + y)).comp continuous_subtypeVal).mul
      ((continuous_apply y).comp continuous_subtypeVal))))).sub continuous_shannonH_on_simplex

/-- Continuity of diagonal `ruzsaSum` on the probability simplex (direct, no product topology). -/
private lemma continuous_ruzsaSum_self :
    Continuous (fun s : Simplex G => ruzsaSum (simplexToLaw s.2) (simplexToLaw s.2)) := by
  have hrw : (fun s : Simplex G => ruzsaSum (simplexToLaw s.2) (simplexToLaw s.2)) =
      (fun s : Simplex G =>
        (∑ z : G, eta (∑ y : G, s.1 (z - y) * s.1 y)) - shannonH (simplexToLaw s.2)) := by
    funext s
    rw [ruzsaSum_self]
    congr 1
    unfold shannonH
    refine Finset.sum_congr rfl (fun z _ => congrArg eta ?_)
    rw [FinLaw.convAdd_p]
    rfl
  rw [hrw]
  refine (continuous_finset_sum_real _ _ (fun z _ => continuous_eta.comp
    (continuous_finset_sum_real _ _ (fun y _ =>
      ((continuous_apply (z - y)).comp continuous_subtypeVal).mul
      ((continuous_apply y).comp continuous_subtypeVal))))).sub continuous_shannonH_on_simplex

/-- Sign-parametric type-class equality: any KL cap implies the corresponding
    two-sided-admissible diagonal penalty cap. -/
private theorem isKLCap_to_diagCap {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (useSum : Bool)
    (hcap : if useSum then IsKLSumCap m b else IsKLDiffCap m b)
    (G : Type) [AddCommGroup G] [Fintype G] (ht : IsTorsion m G)
    (F : AdmissiblePenalty G) (X : FinLaw G) :
    penMinSubgroup F - F.val X ≤
      b * (if useSum then ruzsaSum X X else ruzsaDiff X X) := by
  classical
  -- Construct a sequence P_k of rational laws converging to X in Simplex G!
  let seqP : ℕ → FinLaw G := fun k => (exists_rational_approx X (k + 1) (Nat.succ_pos k)).choose
  have hseqP_rat : ∀ k : ℕ,
      penMinSubgroup F - F.val (seqP k) ≤
        b * (if useSum then ruzsaSum (seqP k) (seqP k) else ruzsaDiff (seqP k) (seqP k)) := by
    intro k
    obtain ⟨c, hc, _⟩ := (exists_rational_approx X (k + 1) (Nat.succ_pos k)).choose_spec
    exact typeClass_rational_law hm G ht F useSum hcap (seqP k) (k + 1) (Nat.succ_pos k) c hc
  have hseqP_err : ∀ k : ℕ, ∀ x : G,
      |(seqP k).p x - X.p x| ≤ (Fintype.card G : ℝ) / ((k + 1 : ℕ) : ℝ) := fun k =>
    (exists_rational_approx X (k + 1) (Nat.succ_pos k)).choose_spec.choose_spec.2
  -- Convergence in Simplex G (subtype of G → ℝ)
  let seqS : ℕ → Simplex G := fun k => ⟨(seqP k).p, law_mem_simplex (seqP k)⟩
  let limS : Simplex G := ⟨X.p, law_mem_simplex X⟩
  have htendS : Filter.Tendsto seqS Filter.atTop (nhds limS) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card G : ℝ) / ε)
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have h1 := hseqP_err k x
    have hk_gt : (Fintype.card G : ℝ) / ε < ((k + 1 : ℕ) : ℝ) := by
      have hkR : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      push_cast; linarith
    have h2 : (Fintype.card G : ℝ) / ((k + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k))]
      have := (div_lt_iff₀ hε).mp hk_gt
      linarith
    exact lt_of_le_of_lt h1 h2
  -- Define continuous functional φ on Simplex G
  let φ : Simplex G → ℝ := fun s =>
    let U := simplexToLaw s.2
    (penMinSubgroup F - F.val U) -
      b * (if useSum then ruzsaSum U U else ruzsaDiff U U)
  have hcont_φ : Continuous φ := by
    have hF : Continuous (fun s : Simplex G => F.val (simplexToLaw s.2)) :=
      continuous_penalty_on_simplex F
    have hdiag : Continuous (fun s : Simplex G =>
        if useSum then ruzsaSum (simplexToLaw s.2) (simplexToLaw s.2)
        else ruzsaDiff (simplexToLaw s.2) (simplexToLaw s.2)) := by
      cases useSum
      · simpa using continuous_ruzsaDiff_self (G := G)
      · simpa using continuous_ruzsaSum_self (G := G)
    exact (continuous_const.sub hF).sub (continuous_const.mul hdiag)
  have hφ_le : ∀ k : ℕ, φ (seqS k) ≤ 0 := fun k => by
    have hlaw : simplexToLaw (seqS k).2 = seqP k := by ext x; rfl
    dsimp only [φ]
    rw [hlaw]
    linarith [hseqP_rat k]
  have hlim_le : φ limS ≤ 0 :=
    le_of_tendsto (hcont_φ.continuousAt.tendsto.comp htendS) (Filter.Eventually.of_forall hφ_le)
  have hlawX : simplexToLaw limS.2 = X := by ext x; rfl
  dsimp only [φ] at hlim_le
  rw [hlawX] at hlim_le
  linarith

/-- **Type-class equivalence (difference sign)**: `IsKLDiffCap m b → IsDiffCap m b`. -/
theorem isKLDiffCap_to_isDiffCap {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLDiffCap m b) :
    IsDiffCap m b :=
  fun G _ _ ht F X => by
    simpa using isKLCap_to_diagCap hm false (by simpa using hb) G ht F X

/-- **Type-class equivalence (sum sign)**: `IsKLSumCap m b → IsSumCap m b`. -/
theorem isKLSumCap_to_isSumCap {m : ℕ} (hm : 2 ≤ m) {b : ℝ} (hb : IsKLSumCap m b) :
    IsSumCap m b :=
  fun G _ _ ht F X => by
    simpa using isKLCap_to_diagCap hm true (by simpa using hb) G ht F X

/-- **Exact type-class equality (difference sign)**: `c_KL,-(m) = B(m)` for every `m ≥ 2`. -/
theorem constCKLDiff_eq_constB {m : ℕ} (hm : 2 ≤ m) :
    constCKLDiff m = constB m := by
  have hset : {b : ℝ | IsKLDiffCap m b} = {b : ℝ | IsDiffCap m b} := by
    ext b; exact ⟨isKLDiffCap_to_isDiffCap hm, IsDiffCap.to_klDiffCap⟩
  unfold constCKLDiff constB
  rw [hset]

/-- **Exact type-class equality (sum sign)**: `c_KL,+(m) = B_+(m)` for every `m ≥ 2`. -/
theorem constCKLSum_eq_constBPlus {m : ℕ} (hm : 2 ≤ m) :
    constCKLSum m = constBPlus m := by
  have hset : {b : ℝ | IsKLSumCap m b} = {b : ℝ | IsSumCap m b} := by
    ext b; exact ⟨isKLSumCap_to_isSumCap hm, IsSumCap.to_klSumCap⟩
  unfold constCKLSum constBPlus
  rw [hset]

/-- **Exact type-class equality (two-sided)**: `c_KL(m) = max (B(m), B_+(m))` for every `m ≥ 2`. -/
theorem constCKL_eq_max_constB {m : ℕ} (hm : 2 ≤ m)
    (hneD : {b : ℝ | IsDiffCap m b}.Nonempty)
    (hneS : {b : ℝ | IsSumCap m b}.Nonempty) :
    constCKL m = max (constB m) (constBPlus m) := by
  have hneKLD : {b : ℝ | IsKLDiffCap m b}.Nonempty := hneD.imp (fun _ h => h.to_klDiffCap)
  have hneKLS : {b : ℝ | IsKLSumCap m b}.Nonempty := hneS.imp (fun _ h => h.to_klSumCap)
  rw [constCKL_eq_max m hm hneKLD hneKLS, constCKLDiff_eq_constB hm,
    constCKLSum_eq_constBPlus hm]

end TypeClassEquality

end PFRShear
