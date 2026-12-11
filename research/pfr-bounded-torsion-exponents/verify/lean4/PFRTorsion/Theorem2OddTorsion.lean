import PFRTorsion.Theorem1Factorization
import Mathlib.Data.Nat.Log

/-!
# O(p^2) Multidistance Penalty Theorem for Odd Torsion (Theorem 2) and Unified O(m^2) Corollary

This module proves:
- **Lemma 2.3 (`multidistance_chain_rule`)**: Self-contained proof of the GGMT2 Corollary 4.4
  multidistance chain rule for any `m ≥ 2` and independent `m × m` array.
- **Claim 2 (`balanced_dilate_bound`)**: Linear-in-`p` entropy estimate for balanced weighted
  dilates `Z_2 = T_q - T'_q`, yielding `H(Z_2) - H(S) ≤ (3p - 7 + 2L) Δ` with `L = ⌈log_2((p-1)/2)⌉`.
- **Theorem 2 (`theorem_2_odd_torsion_multi`, `theorem_2_odd_torsion_pfr`,
  `theorem_2_odd_torsion_covering`, `theorem_2_odd_prime_covering`)**: Unconditional `O(p^2)`
  multidistance, diagonal, sum-doubling, and covering bounds for all odd integers `p ≥ 3`
  (`B(p) ≤ 9p^2 - 11p + 2pL < 10p^2` and `B_+(p) ≤ ((p - 1) / p) * B(p)`).
- **Corollary (`corollary_f3_world_record`)**: Unconditional `p = 3` world record:
  `η_3 = 1/24`, `B(3) ≤ 48`, `B_+(3) ≤ 32`, and covering bound `3 * K^33` in `(Fin n → ZMod 3)`.
- **Corollary 2.1 (`corollary_unified_all_torsion`)**: Unified `O(m^2)` bound (`B(m) < 10m^2`,
  `B(m) < 5m^2` for composite `m`, covering bound `m * K^(20m^2)`) for all `m ≥ 2` given
  `hB2 : ValidDiagBound 2 8`.
-/

namespace PFRTorsion

open scoped BigOperators Pointwise

/-! ### Entropy Helpers for Independent Product Arrays and Conditional Chain Rules -/

section ArrayEntropyHelpers

/-- Coordinatewise pushforward of an independent product distribution `Dist.pi`. -/
theorem pi_map_coord {κ α β : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [Fintype β]
    (X : κ → Dist α) (f : κ → α → β) :
    (Dist.pi X).map (fun g i => f i (g i)) = Dist.pi (fun i => (X i).map (f i)) := by
  classical
  ext h
  simp only [Dist.map_p, Dist.pi_p, Finset.sum_filter]
  let hfun : ∀ i : κ, α → ℝ := fun i x => if f i x = h i then (X i).p x else 0
  have h1 : (∑ g : κ → α, if (fun i => f i (g i)) = h then ∏ i : κ, (X i).p (g i) else 0) =
      ∑ g : κ → α, ∏ i : κ, hfun i (g i) := by
    refine Finset.sum_congr rfl (fun g _ => ?_)
    by_cases hg : (fun i => f i (g i)) = h
    · rw [if_pos hg]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      simp [hfun, congrFun hg i]
    · rw [if_neg hg]
      have hex : ∃ i, f i (g i) ≠ h i := by
        by_contra hall; push Not at hall; exact hg (funext hall)
      rcases hex with ⟨i, hi⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by dsimp [hfun]; rw [if_neg hi])
  have h2 : (∏ i : κ, ∑ x : α, hfun i x) =
      ∏ i : κ, ∑ x : α, if f i x = h i then (X i).p x else 0 :=
    Finset.prod_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => by
      by_cases hx : f i x = h i <;> simp [hfun, hx]))
  exact (Finset.sum_congr rfl (fun g _ => by
      by_cases hg : (fun i => f i (g i)) = h <;> simp [hg])).trans
    (h1.trans ((Fintype.prod_sum hfun).symm.trans (h2.trans
      (Finset.prod_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => by
        by_cases hx : f i x = h i <;> simp [hx]))))))

/-- Single-coordinate marginal of an independent product distribution `Dist.pi`. -/
theorem pi_map_eval {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]
    (X : κ → Dist α) (i₀ : κ) :
    (Dist.pi X).map (fun g => g i₀) = X i₀ := by
  classical
  ext x
  simp only [Dist.map_p, Dist.pi_p, Finset.sum_filter]
  let hfun : ∀ i : κ, α → ℝ :=
    fun i y => if i = i₀ then (if y = x then (X i).p y else 0) else (X i).p y
  have hterm : ∀ g : κ → α,
      (if g i₀ = x then ∏ i : κ, (X i).p (g i) else 0) = ∏ i : κ, hfun i (g i) := by
    intro g
    by_cases hg : g i₀ = x
    · rw [if_pos hg]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases hi : i = i₀
      · subst hi; simp [hfun, hg]
      · simp [hfun, hi]
    · rw [if_neg hg]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hfun, hg])
  simp_rw [hterm]
  rw [← Fintype.prod_sum hfun, Finset.prod_eq_single i₀]
  · simp [hfun]
  · intro i _ hi
    have hsum : ∑ y : α, hfun i y = ∑ y : α, (X i).p y :=
      Finset.sum_congr rfl (fun y _ => by simp [hfun, hi])
    rw [hsum, (X i).sum_eq_one]
  · intro h; exact absurd (Finset.mem_univ i₀) h

theorem pi_pair_fst {κ α β : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [Fintype β]
    (ν : κ → Dist (α × β)) :
    ((Dist.pi ν).map (fun f => (fun i => (f i).1, fun i => (f i).2))).fst =
      Dist.pi (fun i => (ν i).fst) := by
  rw [← Dist.map_fst_eq_fst, Dist.map_comp]
  change (Dist.pi ν).map (fun g i => (g i).1) = Dist.pi (fun i => (ν i).fst)
  simpa [Dist.map_fst_eq_fst] using pi_map_coord ν (fun _ => Prod.fst)

theorem pi_pair_snd {κ α β : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [Fintype β]
    (ν : κ → Dist (α × β)) :
    ((Dist.pi ν).map (fun f => (fun i => (f i).1, fun i => (f i).2))).snd =
      Dist.pi (fun i => (ν i).snd) := by
  rw [← Dist.map_snd_eq_snd, Dist.map_comp]
  change (Dist.pi ν).map (fun g i => (g i).2) = Dist.pi (fun i => (ν i).snd)
  simpa [Dist.map_snd_eq_snd] using pi_map_coord ν (fun _ => Prod.snd)

private theorem sum_filter_eq_sum_subtype {α β : Type*} [Fintype α] [AddCommMonoid β]
    (P : α → Prop) [DecidablePred P] (f : α → β) :
    ∑ a ∈ Finset.univ.filter P, f a = ∑ a : {a : α // P a}, f a.1 :=
  Finset.sum_subtype (Finset.univ.filter P) (fun a => by simp [Finset.mem_filter]) f

private theorem sum_erase_eq_sum_subtype {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (a₀ : α) (f : α → β) :
    ∑ a ∈ Finset.univ.erase a₀, f a = ∑ a : {a : α // a ≠ a₀}, f a.1 :=
  Finset.sum_subtype (Finset.univ.erase a₀) (fun a => by simp [Finset.mem_erase]) f

theorem pi_pair_condFst {κ α β : Type*} [Fintype κ] [DecidableEq κ] [Fintype α] [Fintype β]
    (ν : κ → Dist (α × β)) {b : κ → β}
    (hb : 0 < ((Dist.pi ν).map (fun f => (fun i => (f i).1, fun i => (f i).2))).snd.p b) :
    ((Dist.pi ν).map (fun f => (fun i => (f i).1, fun i => (f i).2))).condFst b =
      Dist.pi (fun i => (ν i).condFst (b i)) := by
  let Pjoint := (Dist.pi ν).map (fun f => (fun i => (f i).1, fun i => (f i).2))
  have hsnd : Pjoint.snd = Dist.pi (fun i => (ν i).snd) := pi_pair_snd ν
  have hb_each : ∀ i : κ, 0 < (ν i).snd.p (b i) := by
    intro i
    by_contra hle
    have h0 : (ν i).snd.p (b i) = 0 := le_antisymm (not_lt.mp hle) ((ν i).snd.nonneg _)
    have hprod0 : Pjoint.snd.p b = 0 := by
      rw [hsnd, Dist.pi_p]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith
  let e : (κ → α × β) ≃ (κ → α) × (κ → β) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun f => by funext i; exact Prod.eta (f i)
      right_inv := fun ⟨_, _⟩ => rfl }
  ext a
  change (Pjoint.condFst b).p a = _
  rw [Dist.condFst_p_of_pos hb, hsnd, Dist.pi_p, Dist.pi_p]
  have hPp : Pjoint.p (a, b) = ∏ i : κ, (ν i).p (a i, b i) := by
    have h := Dist.map_p_equiv (Dist.pi ν) e (a, b)
    simpa [Pjoint, e, Dist.pi_p] using h
  rw [hPp, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (Dist.condFst_p_of_pos (hb_each i) (a i)).symm

/-- Conditional entropy drops an independent second block in the conditioning variable. -/
theorem H_cond_drop_indep {α₁ α₂ β γ δ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype β] [Fintype γ] [Fintype δ]
    (Ω₁ : Dist α₁) (Ω₂ : Dist α₂) (f : α₁ → β) (g : α₁ → γ) (h : α₂ → δ) :
    H_cond ((Ω₁.prod Ω₂).map (fun p => (f p.1, (g p.1, h p.2)))) =
      H_cond (Ω₁.map (fun x => (f x, g x))) := by
  rw [H_cond_eq_sub, H_cond_eq_sub]
  have h1 : H ((Ω₁.prod Ω₂).map (fun p => (f p.1, (g p.1, h p.2)))) =
      H (Ω₁.map (fun x => (f x, g x))) + H (Ω₂.map h) := by
    have hdet : H ((Ω₁.prod Ω₂).map (fun p => (f p.1, (g p.1, h p.2)))) =
        H ((Ω₁.prod Ω₂).map (fun p => ((f p.1, g p.1), h p.2))) :=
      H_map_eq_of_determine_on_supp
        ⟨fun q => ((q.1, q.2.1), q.2.2), fun _ _ => rfl⟩
        ⟨fun q => (q.1.1, (q.1.2, q.2)), fun _ _ => rfl⟩
    rw [hdet, Dist.prod_map Ω₁ Ω₂ (fun x => (f x, g x)) h, H_prod]
  have h2 : H (((Ω₁.prod Ω₂).map (fun p => (f p.1, (g p.1, h p.2)))).snd) =
      H (Ω₁.map g) + H (Ω₂.map h) := by
    have hsnd : ((Ω₁.prod Ω₂).map (fun p => (f p.1, (g p.1, h p.2)))).snd =
        (Ω₁.map g).prod (Ω₂.map h) := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]
      exact Dist.prod_map Ω₁ Ω₂ g h
    rw [hsnd, H_prod]
  have h3 : (Ω₁.map (fun x => (f x, g x))).snd = Ω₁.map g := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  rw [h1, h2, h3]
  ring

/-- Conditional chain rule for a tuple of `r` variables given `Z`. -/
theorem H_cond_pi_chain {ω β γ : Type*} [Fintype ω] [Fintype β] [Fintype γ]
    (Ω : Dist ω) (Z : ω → γ) :
    ∀ (r : ℕ) (Q : Fin r → ω → β),
      H_cond (Ω.map (fun x => (fun j : Fin r => Q j x, Z x))) =
        ∑ j : Fin r, H_cond (Ω.map (fun x => (Q j x, (Z x, fun t : {t : Fin r // t < j} => Q t.1 x))))
  | 0, Q => by
    rw [Finset.sum_eq_zero (fun j => Fin.elim0 j), H_cond_eq_sub]
    have hsnd : (Ω.map (fun x => (fun j : Fin 0 => Q j x, Z x))).snd = Ω.map Z := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [hsnd]
    have heq : H (Ω.map (fun x => (fun j : Fin 0 => Q j x, Z x))) = H (Ω.map Z) :=
      H_map_eq_of_determine_on_supp
        ⟨Prod.snd, fun _ _ => rfl⟩
        ⟨fun z => (fun j => Fin.elim0 j, z), fun x _ =>
          Prod.ext (funext fun j => Fin.elim0 j) rfl⟩
    linarith
  | r + 1, Q => by
    let Qinit : Fin r → ω → β := fun j => Q j.castSucc
    have hsplit : H_cond (Ω.map (fun x => (fun j : Fin (r + 1) => Q j x, Z x))) =
        H_cond (Ω.map (fun x => (fun j : Fin r => Qinit j x, Z x))) +
          H_cond (Ω.map (fun x => (Q (Fin.last r) x, (Z x, fun j : Fin r => Qinit j x)))) := by
      rw [H_cond_eq_sub, H_cond_eq_sub, H_cond_eq_sub]
      have hs1 : (Ω.map (fun x => (fun j : Fin (r + 1) => Q j x, Z x))).snd = Ω.map Z := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      have hs2 : (Ω.map (fun x => (fun j : Fin r => Qinit j x, Z x))).snd = Ω.map Z := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      have hs3 : (Ω.map (fun x => (Q (Fin.last r) x, (Z x, fun j : Fin r => Qinit j x)))).snd =
          Ω.map (fun x => (Z x, fun j : Fin r => Qinit j x)) := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      have hswap : H (Ω.map (fun x => (Z x, fun j : Fin r => Qinit j x))) =
          H (Ω.map (fun x => (fun j : Fin r => Qinit j x, Z x))) :=
        H_map_eq_of_determine_on_supp
          ⟨Prod.swap, fun _ _ => rfl⟩
          ⟨Prod.swap, fun _ _ => rfl⟩
      have htot : H (Ω.map (fun x => (fun j : Fin (r + 1) => Q j x, Z x))) =
          H (Ω.map (fun x => (Q (Fin.last r) x, (Z x, fun j : Fin r => Qinit j x)))) :=
        H_map_eq_of_determine_on_supp
          ⟨fun p => (p.1 (Fin.last r), (p.2, fun j : Fin r => p.1 j.castSucc)), fun _ _ => rfl⟩
          ⟨fun p => (Fin.snoc (α := fun _ => β) p.2.2 p.1, p.2.1), fun x _ =>
            Prod.ext (funext fun j => Fin.lastCases (by simp [Fin.snoc_last])
              (fun k => by simp [Fin.snoc_castSucc, Qinit]) j) rfl⟩
      rw [hs1, hs2, hs3, hswap, htot]
      ring
    rw [hsplit, H_cond_pi_chain Ω Z r Qinit, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      refine H_cond_eq_of_determine_on_supp
        ⟨fun p => (p.1, fun t : {t : Fin (r + 1) // t < j.castSucc} =>
          p.2 ⟨⟨t.1.val, by have := t.2; have := j.isLt; omega⟩, t.2⟩), fun x _ =>
            Prod.ext rfl (funext fun ⟨t, ht⟩ => by
              have heq : (⟨t.val, by have := ht; have := j.isLt; omega⟩ : Fin r).castSucc = t := by
                ext; rfl
              simp [Qinit, heq])⟩
        ⟨fun p => (p.1, fun t : {t : Fin r // t < j} =>
          p.2 ⟨t.1.castSucc, Fin.castSucc_lt_castSucc_iff.mpr t.2⟩), fun _ _ => rfl⟩
    · refine H_cond_eq_of_determine_on_supp
        ⟨fun p => (p.1, fun t : {t : Fin (r + 1) // t < Fin.last r} =>
          p.2 ⟨t.1.val, t.2⟩), fun x _ =>
            Prod.ext rfl (funext fun ⟨t, ht⟩ => by
              have heq : (⟨t.val, ht⟩ : Fin r).castSucc = t := by ext; rfl
              simp [Qinit, heq])⟩
        ⟨fun p => (p.1, fun j : Fin r => p.2 ⟨j.castSucc, Fin.castSucc_lt_last j⟩), fun _ _ => rfl⟩

/-- Mutual information `I(A : A + B) = H(A + B) - H(B)` for independent `A, B`. -/
theorem I_mut_add_right {G : Type*} [AddCommGroup G] [Fintype G] (A B : Dist G) :
    I_mut ((A.prod B).map (fun p => (p.1, p.1 + p.2))) = H (A.conv B) - H B := by
  unfold I_mut
  have hfst : ((A.prod B).map (fun p => (p.1, p.1 + p.2))).fst = A := by
    rw [← Dist.map_fst_eq_fst, Dist.map_comp]
    change (A.prod B).map Prod.fst = A
    rw [Dist.map_fst_eq_fst, Dist.prod_fst]
  have hsnd : ((A.prod B).map (fun p => (p.1, p.1 + p.2))).snd = A.conv B := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  have hjoint : H ((A.prod B).map (fun p => (p.1, p.1 + p.2))) = H A + H B := by
    let e : G × G ≃ G × G :=
      { toFun := fun p => (p.1, p.1 + p.2)
        invFun := fun q => (q.1, q.2 - q.1)
        left_inv := fun ⟨a, b⟩ => by simp
        right_inv := fun ⟨a, c⟩ => by simp }
    simpa [e, H_prod] using H_map_equiv (A.prod B) e
  rw [hfst, hsnd, hjoint]
  ring

end ArrayEntropyHelpers

/-! ### Lemma 2.3: Multidistance Chain Rule (GGMT2 Corollary 4.4) -/

section MultidistanceChainRule

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Row sum of an `m × m` array. -/
def matRowSum {m : ℕ} (f : Fin m × Fin m → G) : Fin m → G :=
  fun i => ∑ j : Fin m, f (i, j)

/-- Column sum of an `m × m` array. -/
def matColSum {m : ℕ} (f : Fin m × Fin m → G) : Fin m → G :=
  fun j => ∑ i : Fin m, f (i, j)

/-- Total sum of an `m × m` array. -/
def matTotSum {m : ℕ} (f : Fin m × Fin m → G) : G :=
  ∑ p : Fin m × Fin m, f p

/-- Tail sum `S_{i, j} = ∑_{t ≥ j} M_{i, t}` of an `m × m` array. -/
def matTailSum {m : ℕ} (j : Fin m) (f : Fin m × Fin m → G) : Fin m → G :=
  fun i => ∑ t ∈ Finset.univ.filter (fun t : Fin m => j ≤ t), f (i, t)

/-- Marginal pair distribution `(M_{i, j}, S_{i, j})` in row `i` at column `j`. -/
noncomputable def matRowPair {m : ℕ} (M : Fin m → Fin m → Dist G) (i j : Fin m) : Dist (G × G) :=
  (Dist.pi (fun t : Fin m => M i t)).map (fun row =>
    (row j, ∑ t ∈ Finset.univ.filter (fun t : Fin m => j ≤ t), row t))

theorem matRowPair_fst {m : ℕ} (M : Fin m → Fin m → Dist G) (i j : Fin m) :
    (matRowPair M i j).fst = M i j := by
  unfold matRowPair
  rw [← Dist.map_fst_eq_fst, Dist.map_comp]
  exact pi_map_eval (fun t => M i t) j

theorem matRowPair_I_step {m : ℕ} (hm : 2 ≤ m) (M : Fin m → Fin m → Dist G)
    (i : Fin m) (j : Fin (m - 1)) :
    I_mut (matRowPair M i ⟨j.val, by omega⟩) =
      H (matRowPair M i ⟨j.val, by omega⟩).snd - H (matRowPair M i ⟨j.val + 1, by omega⟩).snd := by
  let j0 : Fin m := ⟨j.val, by omega⟩
  let j1 : Fin m := ⟨j.val + 1, by omega⟩
  let B : Dist G := Dist.sumPi (fun t : {t : Fin m // j1 ≤ t} => M i t.1)
  have hpair_eq : matRowPair M i j0 = ((M i j0).prod B).map (fun p => (p.1, p.1 + p.2)) := by
    have hsplit := Dist.pi_map_split (fun t : Fin m => t = j0) (fun t => M i t)
    have h1 : (Dist.pi (fun t : {t : Fin m // t = j0} => M i t.1)).map (fun f => f ⟨j0, rfl⟩) = M i j0 :=
      pi_map_eval (fun t : {t : Fin m // t = j0} => M i t.1) ⟨j0, rfl⟩
    have h2 : (Dist.pi (fun t : {t : Fin m // ¬ t = j0} => M i t.1)).map
          (fun f => ∑ t ∈ Finset.univ.filter (fun t : {t : Fin m // ¬ t = j0} => j1 ≤ t.1), f t) = B := by
      have hsp := Dist.pi_map_split (fun t : {t : Fin m // ¬ t = j0} => j1 ≤ t.1)
        (fun t : {t : Fin m // ¬ t = j0} => M i t.1)
      let e : {t : Fin m // j1 ≤ t} ≃ {t : {t : Fin m // ¬ t = j0} // j1 ≤ t.1} :=
        { toFun := fun ⟨t, ht⟩ => ⟨⟨t, by intro h; subst h; simp [j0, j1] at ht⟩, ht⟩
          invFun := fun ⟨⟨t, _⟩, ht⟩ => ⟨t, ht⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      calc (Dist.pi (fun t : {t : Fin m // ¬ t = j0} => M i t.1)).map
            (fun f => ∑ t ∈ Finset.univ.filter (fun t : {t : Fin m // ¬ t = j0} => j1 ≤ t.1), f t)
          = ((Dist.pi (fun t : {t : Fin m // ¬ t = j0} => M i t.1)).map
              (fun f => (fun t : {t : {t : Fin m // ¬ t = j0} // j1 ≤ t.1} => f t.1,
                fun t : {t : {t : Fin m // ¬ t = j0} // ¬ j1 ≤ t.1} => f t.1))).map
              (fun p => ∑ t : {t : {t : Fin m // ¬ t = j0} // j1 ≤ t.1}, p.1 t) := by
            rw [Dist.map_comp]
            congr 1; funext f
            exact sum_filter_eq_sum_subtype (fun t : {t : Fin m // ¬ t = j0} => j1 ≤ t.1) f
        _ = ((Dist.pi (fun t : {t : {t : Fin m // ¬ t = j0} // j1 ≤ t.1} => M i t.1.1)).prod
              (Dist.pi (fun t : {t : {t : Fin m // ¬ t = j0} // ¬ j1 ≤ t.1} => M i t.1.1))).map
              (fun p => ∑ t : {t : {t : Fin m // ¬ t = j0} // j1 ≤ t.1}, p.1 t) := by rw [hsp]
        _ = Dist.sumPi (fun t : {t : {t : Fin m // ¬ t = j0} // j1 ≤ t.1} => M i t.1.1) := by
            have hcmp : (fun p : ({t : {t : Fin m // ¬ t = j0} // j1 ≤ t.1} → G) ×
                  ({t : {t : Fin m // ¬ t = j0} // ¬ j1 ≤ t.1} → G) => ∑ t, p.1 t) =
                (fun g => ∑ t, g t) ∘ Prod.fst := rfl
            rw [hcmp, ← Dist.map_comp, Dist.map_fst_eq_fst, Dist.prod_fst]; rfl
        _ = B := (Dist.sumPi_equiv e _).symm
    have hsum_row : ∀ row : Fin m → G,
        ∑ t ∈ Finset.univ.filter (fun t : Fin m => j0 ≤ t), row t =
          row j0 + ∑ t ∈ Finset.univ.filter (fun t : {t : Fin m // ¬ t = j0} => j1 ≤ t.1), row t.1 := by
      intro row
      have hmem : j0 ∈ Finset.univ.filter (fun t : Fin m => j0 ≤ t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hmem]
      congr 1
      refine Finset.sum_bij (fun t ht => ⟨t, (Finset.mem_erase.mp ht).1⟩) ?_ ?_ ?_ ?_
      · intro t ht
        have hne : t ≠ j0 := (Finset.mem_erase.mp ht).1
        have hge : j0 ≤ t := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change j1.val ≤ t.val
        have : j0.val ≠ t.val := fun h => hne (Fin.ext h.symm)
        have : j0.val ≤ t.val := hge
        dsimp [j0, j1] at *; omega
      · intro t₁ _ t₂ _ heq; exact congrArg Subtype.val heq
      · intro ⟨t, hne⟩ ht
        have hge : j1 ≤ t := (Finset.mem_filter.mp ht).2
        refine ⟨t, Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, rfl⟩
        change j0.val ≤ t.val
        have : j1.val ≤ t.val := hge
        dsimp [j0, j1] at *; omega
      · intro _ _; rfl
    calc matRowPair M i j0
        = ((Dist.pi (fun t => M i t)).map
            (fun row => (fun t : {t : Fin m // t = j0} => row t.1,
              fun t : {t : Fin m // ¬ t = j0} => row t.1))).map
            (fun p => (p.1 ⟨j0, rfl⟩,
              p.1 ⟨j0, rfl⟩ + ∑ t ∈ Finset.univ.filter (fun t : {t : Fin m // ¬ t = j0} => j1 ≤ t.1), p.2 t)) := by
          unfold matRowPair; rw [Dist.map_comp]
          congr 1; funext row; simp only [Function.comp_apply]
          exact Prod.ext rfl (hsum_row row)
      _ = ((Dist.pi (fun t : {t : Fin m // t = j0} => M i t.1)).prod
            (Dist.pi (fun t : {t : Fin m // ¬ t = j0} => M i t.1))).map
            (fun p => (p.1 ⟨j0, rfl⟩,
              p.1 ⟨j0, rfl⟩ + ∑ t ∈ Finset.univ.filter (fun t : {t : Fin m // ¬ t = j0} => j1 ≤ t.1), p.2 t)) := by
          congr 1; convert hsplit
      _ = (((Dist.pi (fun t : {t : Fin m // t = j0} => M i t.1)).map (fun f => f ⟨j0, rfl⟩)).prod
            ((Dist.pi (fun t : {t : Fin m // ¬ t = j0} => M i t.1)).map
              (fun f => ∑ t ∈ Finset.univ.filter (fun t : {t : Fin m // ¬ t = j0} => j1 ≤ t.1), f t))).map
            (fun q => (q.1, q.1 + q.2)) := by
          rw [← Dist.prod_map, Dist.map_comp]; rfl
      _ = ((M i j0).prod B).map (fun p => (p.1, p.1 + p.2)) := by rw [h1, h2]
  have hsnd0 : (matRowPair M i j0).snd = (M i j0).conv B := by
    rw [hpair_eq, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  have hsnd1 : (matRowPair M i j1).snd = B := by
    unfold matRowPair; rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    have hsp := Dist.pi_map_split (fun t : Fin m => j1 ≤ t) (fun t => M i t)
    calc (Dist.pi (fun t => M i t)).map
          (fun row => ∑ t ∈ Finset.univ.filter (fun t : Fin m => j1 ≤ t), row t)
        = ((Dist.pi (fun t => M i t)).map
            (fun row => (fun t : {t : Fin m // j1 ≤ t} => row t.1,
              fun t : {t : Fin m // ¬ j1 ≤ t} => row t.1))).map
            (fun p => ∑ t : {t : Fin m // j1 ≤ t}, p.1 t) := by
          rw [Dist.map_comp]; congr 1; funext row
          exact sum_filter_eq_sum_subtype (fun t : Fin m => j1 ≤ t) row
      _ = ((Dist.pi (fun t : {t : Fin m // j1 ≤ t} => M i t.1)).prod
            (Dist.pi (fun t : {t : Fin m // ¬ j1 ≤ t} => M i t.1))).map
            (fun p => ∑ t : {t : Fin m // j1 ≤ t}, p.1 t) := by
          rw [hsp]
      _ = B := by
          have hcmp : (fun p : ({t : Fin m // j1 ≤ t} → G) × ({t : Fin m // ¬ j1 ≤ t} → G) => ∑ t, p.1 t) =
              (fun g => ∑ t, g t) ∘ Prod.fst := rfl
          rw [hcmp, ← Dist.map_comp, Dist.map_fst_eq_fst, Dist.prod_fst]; rfl
  rw [hsnd0, hsnd1, hpair_eq, I_mut_add_right]

theorem matRowPair_telescope {m : ℕ} (hm : 2 ≤ m) (M : Fin m → Fin m → Dist G) (i : Fin m) :
    ∑ j : Fin (m - 1), I_mut (matRowPair M i ⟨j.val, by omega⟩) =
      H (Dist.sumPi (fun j : Fin m => M i j)) - H (M i ⟨m - 1, by omega⟩) := by
  let f : ℕ → ℝ := fun k =>
    if hk : k < m then H (matRowPair M i ⟨k, hk⟩).snd else 0
  have hsum_eq : ∑ j : Fin (m - 1), I_mut (matRowPair M i ⟨j.val, by omega⟩) =
      ∑ k ∈ Finset.range (m - 1), (f k - f (k + 1)) := by
    calc ∑ j : Fin (m - 1), I_mut (matRowPair M i ⟨j.val, by omega⟩)
        = ∑ j : Fin (m - 1), (f j.val - f (j.val + 1)) :=
          Finset.sum_congr rfl (fun j _ => by
            rw [matRowPair_I_step hm M i j]; dsimp [f]; rw [dif_pos (by omega), dif_pos (by omega)])
      _ = ∑ k ∈ Finset.range (m - 1), (f k - f (k + 1)) :=
          Fin.sum_univ_eq_sum_range (fun k => f k - f (k + 1)) (m - 1)
  rw [hsum_eq, Finset.sum_range_sub' f (m - 1)]
  dsimp [f]
  rw [dif_pos (by omega), dif_pos (by omega)]
  have h0 : (matRowPair M i ⟨0, by omega⟩).snd = Dist.sumPi (fun j : Fin m => M i j) := by
    unfold matRowPair Dist.sumPi
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    congr 1; funext row; simp only [Function.comp_apply]
    have hfilt : Finset.univ.filter (fun t : Fin m => (⟨0, by omega⟩ : Fin m) ≤ t) = Finset.univ := by
      ext t; simp [Fin.le_iff_val_le_val]
    rw [hfilt]
  have hlast : (matRowPair M i ⟨m - 1, by omega⟩).snd = M i ⟨m - 1, by omega⟩ := by
    unfold matRowPair
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]
    have hfun : (Prod.snd ∘ fun row : Fin m → G =>
        (row ⟨m - 1, by omega⟩,
          ∑ t ∈ Finset.univ.filter (fun t : Fin m => (⟨m - 1, by omega⟩ : Fin m) ≤ t), row t)) =
        (fun row : Fin m → G => row ⟨m - 1, by omega⟩) := by
      funext row; simp only [Function.comp_apply]
      have hfilt : Finset.univ.filter (fun t : Fin m => (⟨m - 1, by omega⟩ : Fin m) ≤ t) =
          {⟨m - 1, by omega⟩} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_iff_val_le_val, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
    rw [hfun]
    exact pi_map_eval (fun t => M i t) ⟨m - 1, by omega⟩
  rw [h0, hlast]

/-- Helper: law of `matRowSum` under `Dist.pi` is `Dist.pi` of the row sums. -/
theorem matRowSum_law {m : ℕ} (M : Fin m → Fin m → Dist G) :
    (Dist.pi (fun p : Fin m × Fin m => M p.1 p.2)).map matRowSum =
      Dist.pi (fun i : Fin m => Dist.sumPi (fun j : Fin m => M i j)) := by
  let Ω := Dist.pi (fun p : Fin m × Fin m => M p.1 p.2)
  have hcurry : Ω.map (fun f i j => f (i, j)) = Dist.pi (fun i => Dist.pi (fun j => M i j)) := by
    let e : (Fin m × Fin m → G) ≃ (Fin m → Fin m → G) := Equiv.curry (Fin m) (Fin m) G
    ext g
    change (Ω.map e).p g = _
    rw [Dist.map_p_equiv Ω e g, Dist.pi_p, Dist.pi_p]
    simp_rw [Dist.pi_p]
    rw [Fintype.prod_prod_type]
    rfl
  calc Ω.map matRowSum
      = (Ω.map (fun f i j => f (i, j))).map (fun g i => ∑ j : Fin m, g i j) := by
        rw [Dist.map_comp]; rfl
    _ = (Dist.pi (fun i => Dist.pi (fun j => M i j))).map (fun g i => ∑ j : Fin m, g i j) := by
        rw [hcurry]
    _ = Dist.pi (fun i => Dist.sumPi (fun j => M i j)) :=
        pi_map_coord (fun i => Dist.pi (fun j => M i j)) (fun _ row => ∑ j : Fin m, row j)

theorem matColSum_law {m : ℕ} (M : Fin m → Fin m → Dist G) :
    (Dist.pi (fun p : Fin m × Fin m => M p.1 p.2)).map matColSum =
      Dist.pi (fun j : Fin m => Dist.sumPi (fun i : Fin m => M i j)) := by
  let e : Fin m × Fin m ≃ Fin m × Fin m := Equiv.prodComm (Fin m) (Fin m)
  have hpi := Dist.pi_map_equiv e (fun p : Fin m × Fin m => M p.1 p.2)
  have h := matRowSum_law (fun j i => M i j)
  calc (Dist.pi (fun p : Fin m × Fin m => M p.1 p.2)).map matColSum
      = ((Dist.pi (fun p : Fin m × Fin m => M p.1 p.2)).map (fun f p => f (e p))).map matRowSum := by
        rw [Dist.map_comp]; rfl
    _ = (Dist.pi (fun p : Fin m × Fin m => M p.2 p.1)).map matRowSum := by rw [hpi]; rfl
    _ = Dist.pi (fun j : Fin m => Dist.sumPi (fun i : Fin m => M i j)) := h

theorem matTotSum_law {m : ℕ} (M : Fin m → Fin m → Dist G) :
    (Dist.pi (fun p : Fin m × Fin m => M p.1 p.2)).map matTotSum =
      Dist.sumPi (fun j : Fin m => Dist.sumPi (fun i : Fin m => M i j)) := by
  have hsum : matTotSum (G := G) (m := m) = (fun v : Fin m → G => ∑ j : Fin m, v j) ∘ matColSum := by
    funext f
    simp only [Function.comp_apply, matTotSum, matColSum, Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [hsum, ← Dist.map_comp, matColSum_law]
  rfl

/-- Average of a coordinate function under `Dist.pi` reduces to the 1D marginal average. -/
theorem pi_avg_coord {κ α : Type*} [Fintype κ] [DecidableEq κ] [Fintype α]
    (ν : κ → Dist α) (i₀ : κ) (g : α → ℝ) :
    ∑ s : κ → α, (Dist.pi ν).p s * g (s i₀) = ∑ x : α, (ν i₀).p x * g x := by
  classical
  calc ∑ s : κ → α, (Dist.pi ν).p s * g (s i₀)
      = ∑ x : α, ∑ s ∈ Finset.univ.filter (fun s : κ → α => s i₀ = x),
          (Dist.pi ν).p s * g (s i₀) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun s : κ → α => s i₀) (fun _ _ => Finset.mem_univ _)]
    _ = ∑ x : α, ((Dist.pi ν).map (fun s => s i₀)).p x * g x := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Dist.map_p, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s hs => ?_)
        rw [(Finset.mem_filter.mp hs).2]
    _ = ∑ x : α, (ν i₀).p x * g x := by rw [pi_map_eval]

/-- Lemma 2.3 (Multidistance chain rule, GGMT2 Cor. 4.4):
For `m ≥ 2` and an independent `m × m` array `M : Fin m → Fin m → Dist G`,
`I((P_i)_i : (Q_j)_j | W) ≤ ∑_{j < m - 1} (D[(M_{i,j})_i] - E_s D[(M_{i,j} | S_{i,j} = s_i)_i]) + D[(M_{i,m-1})_i] - D[(P_i)_i]`. -/
theorem multidistance_chain_rule {m : ℕ} (hm : 2 ≤ m) (M : Fin m → Fin m → Dist G) :
    let Ω : Dist (Fin m × Fin m → G) := Dist.pi (fun p : Fin m × Fin m => M p.1 p.2)
    I_cmut (Ω.map (fun f => ((matRowSum f, matColSum f), matTotSum f))) ≤
      (∑ j : Fin (m - 1),
        (multiDist (fun i : Fin m => M i ⟨j.val, by omega⟩) -
          ∑ s : Fin m → G,
            (Dist.pi (fun i : Fin m => (matRowPair M i ⟨j.val, by omega⟩).snd)).p s *
              multiDist (fun i : Fin m => (matRowPair M i ⟨j.val, by omega⟩).condFst (s i)))) +
      multiDist (fun i : Fin m => M i ⟨m - 1, by omega⟩) -
      multiDist (fun i : Fin m => Dist.sumPi (fun j : Fin m => M i j)) := by
  intro Ω
  let rowDist : Fin m → Dist G := fun i => Dist.sumPi (fun j : Fin m => M i j)
  let colDist : Fin m → Dist G := fun j => Dist.sumPi (fun i : Fin m => M i j)
  -- Step A: Evaluate each column term j in terms of H_cond(Q_j | S_j) and I(M_{i,j} : S_{i,j})
  have hcol_term : ∀ j : Fin m,
      multiDist (fun i : Fin m => M i j) -
        ∑ s : Fin m → G, (Dist.pi (fun i : Fin m => (matRowPair M i j).snd)).p s *
          multiDist (fun i : Fin m => (matRowPair M i j).condFst (s i)) =
        H (colDist j) - H_cond (Ω.map (fun f => (matColSum f j, matTailSum j f))) -
          (1 / (m : ℝ)) * ∑ i : Fin m, I_mut (matRowPair M i j) := by
    intro j
    let Pj := (Dist.pi (fun i : Fin m => matRowPair M i j)).map
      (fun g => (fun i => (g i).1, fun i => (g i).2))
    have hΩ_to_Pj : Ω.map (fun f => (fun i : Fin m => f (i, j), matTailSum j f)) = Pj := by
      have hcurry : Ω.map (fun f i t => f (i, t)) = Dist.pi (fun i => Dist.pi (fun t => M i t)) := by
        let e : (Fin m × Fin m → G) ≃ (Fin m → Fin m → G) := Equiv.curry (Fin m) (Fin m) G
        ext g
        change (Ω.map e).p g = _
        rw [Dist.map_p_equiv Ω e g, Dist.pi_p, Dist.pi_p]
        simp_rw [Dist.pi_p]
        rw [Fintype.prod_prod_type]
        rfl
      have hmap_pi := pi_map_coord (fun i : Fin m => Dist.pi (fun t : Fin m => M i t))
        (fun _ row => (row j, ∑ t ∈ Finset.univ.filter (fun t : Fin m => j ≤ t), row t))
      calc Ω.map (fun f => (fun i : Fin m => f (i, j), matTailSum j f))
          = ((Ω.map (fun f i t => f (i, t))).map
              (fun g i => (g i j, ∑ t ∈ Finset.univ.filter (fun t : Fin m => j ≤ t), g i t))).map
              (fun g => (fun i => (g i).1, fun i => (g i).2)) := by
            rw [Dist.map_comp, Dist.map_comp]; rfl
        _ = Pj := by rw [hcurry, hmap_pi]; rfl
    have hPj_snd : Pj.snd = Dist.pi (fun i : Fin m => (matRowPair M i j).snd) :=
      pi_pair_snd (fun i => matRowPair M i j)
    have hcond_Q : H_cond (Ω.map (fun f => (matColSum f j, matTailSum j f))) =
        ∑ s : Fin m → G, (Dist.pi (fun i : Fin m => (matRowPair M i j).snd)).p s *
          H (Dist.sumPi (fun i : Fin m => (matRowPair M i j).condFst (s i))) := by
      have hmapQ : Ω.map (fun f => (matColSum f j, matTailSum j f)) =
          Pj.map (fun p => (∑ i : Fin m, p.1 i, p.2)) := by
        rw [← hΩ_to_Pj, Dist.map_comp]; rfl
      rw [hmapQ]
      unfold H_cond
      have hsnd : (Pj.map (fun p => (∑ i : Fin m, p.1 i, p.2))).snd =
          Dist.pi (fun i : Fin m => (matRowPair M i j).snd) := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]
        change Pj.map Prod.snd = _
        rw [Dist.map_snd_eq_snd, hPj_snd]
      rw [hsnd]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      by_cases hs : 0 < Pj.snd.p s
      · rw [Dist.condFst_map_left Pj (fun v : Fin m → G => ∑ i : Fin m, v i) s,
          pi_pair_condFst (fun i => matRowPair M i j) hs]
        rfl
      · have hs0 : (Dist.pi (fun i : Fin m => (matRowPair M i j).snd)).p s = 0 := by
          rw [← hPj_snd]; exact le_antisymm (not_lt.mp hs) (Pj.snd.nonneg s)
        simp [hs0]
    have hI_eq : ∀ i : Fin m, I_mut (matRowPair M i j) = H (M i j) - H_cond (matRowPair M i j) := by
      intro i; rw [I_mut_eq_sub_cond, matRowPair_fst M i j]
    unfold multiDist
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← hcond_Q]
    have hswap : ∑ s : Fin m → G, (Dist.pi (fun r : Fin m => (matRowPair M r j).snd)).p s *
        ((1 / (m : ℝ)) * ∑ i : Fin m, H ((matRowPair M i j).condFst (s i))) =
        (1 / (m : ℝ)) * ∑ i : Fin m, H_cond (matRowPair M i j) := by
      have hrw : ∀ s : Fin m → G,
          (Dist.pi (fun r : Fin m => (matRowPair M r j).snd)).p s *
            ((1 / (m : ℝ)) * ∑ i : Fin m, H ((matRowPair M i j).condFst (s i))) =
          (1 / (m : ℝ)) * ∑ i : Fin m,
            (Dist.pi (fun r : Fin m => (matRowPair M r j).snd)).p s *
              H ((matRowPair M i j).condFst (s i)) := fun s => by
        calc (Dist.pi (fun r : Fin m => (matRowPair M r j).snd)).p s *
              ((1 / (m : ℝ)) * ∑ i : Fin m, H ((matRowPair M i j).condFst (s i)))
            = (1 / (m : ℝ)) * ((Dist.pi (fun r : Fin m => (matRowPair M r j).snd)).p s *
                ∑ i : Fin m, H ((matRowPair M i j).condFst (s i))) := by ring
          _ = (1 / (m : ℝ)) * ∑ i : Fin m,
                (Dist.pi (fun r : Fin m => (matRowPair M r j).snd)).p s *
                  H ((matRowPair M i j).condFst (s i)) := by rw [Finset.mul_sum]
      simp_rw [hrw]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ =>
        pi_avg_coord (fun r => (matRowPair M r j).snd) i (fun x => H ((matRowPair M i j).condFst x)))
    rw [hswap]
    simp_rw [hI_eq, Finset.sum_sub_distrib]
    dsimp [colDist]
    ring
  -- Step B: Simplify RHS using matRowPair_telescope
  have hRHS_eq :
      (∑ j : Fin (m - 1),
        (multiDist (fun i : Fin m => M i ⟨j.val, by omega⟩) -
          ∑ s : Fin m → G,
            (Dist.pi (fun i : Fin m => (matRowPair M i ⟨j.val, by omega⟩).snd)).p s *
              multiDist (fun i : Fin m => (matRowPair M i ⟨j.val, by omega⟩).condFst (s i)))) +
      multiDist (fun i : Fin m => M i ⟨m - 1, by omega⟩) -
      multiDist rowDist =
      (∑ j : Fin m, H (colDist j)) - H (Dist.sumPi colDist) -
        ∑ j : Fin (m - 1), H_cond (Ω.map (fun f => (matColSum f ⟨j.val, by omega⟩, matTailSum ⟨j.val, by omega⟩ f))) := by
    have hsum_col : (∑ j : Fin (m - 1), H (colDist ⟨j.val, by omega⟩)) + H (colDist ⟨m - 1, by omega⟩) =
        ∑ j : Fin m, H (colDist j) := by
      have hm1 : m = (m - 1) + 1 := by omega
      let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm1.symm
      rw [← Equiv.sum_comp e (fun j => H (colDist j)), Fin.sum_univ_castSucc]
      congr 1
    have hsum_row_I : ∑ j : Fin (m - 1), (1 / (m : ℝ)) * ∑ i : Fin m, I_mut (matRowPair M i ⟨j.val, by omega⟩) =
        (1 / (m : ℝ)) * (∑ i : Fin m, H (rowDist i)) -
          (1 / (m : ℝ)) * (∑ i : Fin m, H (M i ⟨m - 1, by omega⟩)) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [matRowPair_telescope hm M, Finset.sum_sub_distrib, mul_sub]
      rfl
    have hsum_tot : Dist.sumPi rowDist = Dist.sumPi colDist := by
      have h1 : Ω.map matTotSum = Dist.sumPi rowDist := by
        have htot : matTotSum (G := G) (m := m) = (fun v : Fin m → G => ∑ i : Fin m, v i) ∘ matRowSum := by
          funext f; simp [matTotSum, matRowSum, Fintype.sum_prod_type]
        rw [htot, ← Dist.map_comp, matRowSum_law]; rfl
      rw [← h1, matTotSum_law]
    have hrw1 : ∀ j : Fin (m - 1),
        multiDist (fun i : Fin m => M i ⟨j.val, by omega⟩) -
          ∑ s : Fin m → G,
            (Dist.pi (fun i : Fin m => (matRowPair M i ⟨j.val, by omega⟩).snd)).p s *
              multiDist (fun i : Fin m => (matRowPair M i ⟨j.val, by omega⟩).condFst (s i)) =
          H (colDist ⟨j.val, by omega⟩) -
            H_cond (Ω.map (fun f => (matColSum f ⟨j.val, by omega⟩, matTailSum ⟨j.val, by omega⟩ f))) -
            (1 / (m : ℝ)) * ∑ i : Fin m, I_mut (matRowPair M i ⟨j.val, by omega⟩) :=
      fun j => hcol_term ⟨j.val, by omega⟩
    simp_rw [hrw1, Finset.sum_sub_distrib]
    rw [hsum_row_I]
    unfold multiDist
    change _ + (H (colDist ⟨m - 1, by omega⟩) - (1 / (m : ℝ)) * ∑ i, H (M i ⟨m - 1, by omega⟩)) -
        (H (Dist.sumPi rowDist) - (1 / (m : ℝ)) * ∑ i, H (rowDist i)) = _
    rw [hsum_tot]
    linarith [hsum_col]
  -- Step C: Bound LHS = I(P : Q | W) = H(Q | W) - H(Q | P, W)
  rw [hRHS_eq, ← I_cmut_comm]
  have hcomm_map : (Ω.map (fun f => ((matRowSum f, matColSum f), matTotSum f))).map
      (fun p => ((p.1.2, p.1.1), p.2)) =
      Ω.map (fun f => ((matColSum f, matRowSum f), matTotSum f)) := by
    rw [Dist.map_comp]; rfl
  rw [hcomm_map, I_cmut_eq_sub_H_cond]
  have hQW : H_cond ((Ω.map (fun f => ((matColSum f, matRowSum f), matTotSum f))).map (fun p => (p.1.1, p.2))) =
      (∑ j : Fin m, H (colDist j)) - H (Dist.sumPi colDist) := by
    rw [Dist.map_comp]
    change H_cond (Ω.map (fun f => (matColSum f, matTotSum f))) = _
    rw [H_cond_eq_sub]
    have hsnd : (Ω.map (fun f => (matColSum f, matTotSum f))).snd = Dist.sumPi colDist := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]
      exact matTotSum_law M
    have hdet : H (Ω.map (fun f => (matColSum f, matTotSum f))) = H (Ω.map matColSum) :=
      H_map_eq_of_determine_on_supp
        ⟨Prod.fst, fun _ _ => rfl⟩
        ⟨fun v => (v, ∑ j : Fin m, v j), fun f _ =>
          Prod.ext rfl (by simp only [matTotSum, matColSum, Fintype.sum_prod_type]; exact Finset.sum_comm)⟩
    rw [hdet, hsnd, matColSum_law, H_pi]
  have hQPW : H_cond ((Ω.map (fun f => ((matColSum f, matRowSum f), matTotSum f))).map
        (fun p => (p.1.1, (p.1.2, p.2)))) =
      H_cond (Ω.map (fun f => (fun j : Fin (m - 1) => matColSum f ⟨j.val, by omega⟩, matRowSum f))) := by
    rw [Dist.map_comp]
    change H_cond (Ω.map (fun f => (matColSum f, (matRowSum f, matTotSum f)))) = _
    have h1 : H_cond (Ω.map (fun f => (matColSum f, (matRowSum f, matTotSum f)))) =
        H_cond (Ω.map (fun f => (matColSum f, matRowSum f))) :=
      H_cond_eq_of_determine_on_supp
        ⟨Prod.fst, fun _ _ => rfl⟩
        ⟨fun v => (v, ∑ i : Fin m, v i), fun f _ =>
          Prod.ext rfl (by simp only [matTotSum, matRowSum, Fintype.sum_prod_type])⟩
    rw [h1, H_cond_eq_sub, H_cond_eq_sub]
    have hs1 : (Ω.map (fun f => (matColSum f, matRowSum f))).snd = Ω.map matRowSum := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    have hs2 : (Ω.map (fun f => (fun j : Fin (m - 1) => matColSum f ⟨j.val, by omega⟩, matRowSum f))).snd =
        Ω.map matRowSum := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    have hdet : H (Ω.map (fun f => (matColSum f, matRowSum f))) =
        H (Ω.map (fun f => (fun j : Fin (m - 1) => matColSum f ⟨j.val, by omega⟩, matRowSum f))) := by
      refine H_map_eq_of_determine_on_supp
        ⟨fun p => (fun j : Fin (m - 1) => p.1 ⟨j.val, by omega⟩, p.2), fun _ _ => rfl⟩
        ⟨fun p => (fun j : Fin m => if hj : j.val < m - 1 then p.1 ⟨j.val, hj⟩
          else (∑ i : Fin m, p.2 i) - ∑ t : Fin (m - 1), p.1 t, p.2), fun f _ => ?_⟩
      refine Prod.ext (funext fun j => ?_) rfl
      dsimp only
      by_cases hj : j.val < m - 1
      · simp [hj]
      · rw [dif_neg hj]
        have hjlast : j = ⟨m - 1, by omega⟩ := by
          have hjlt := j.isLt
          ext; dsimp; omega
        have hsum_all : (∑ t : Fin (m - 1), matColSum f ⟨t.val, by omega⟩) + matColSum f j =
            ∑ i : Fin m, matRowSum f i := by
          have hm1 : m = (m - 1) + 1 := by omega
          let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr hm1.symm
          have h1 : (∑ t : Fin (m - 1), matColSum f ⟨t.val, by omega⟩) + matColSum f j =
              ∑ t : Fin m, matColSum f t := by
            rw [← Equiv.sum_comp e (matColSum f), Fin.sum_univ_castSucc]
            congr 1
            exact congrArg (matColSum f) (by rw [hjlast]; ext; simp [e])
          rw [h1]
          simp only [matColSum, matRowSum]
          exact Finset.sum_comm
        exact (eq_sub_of_add_eq' hsum_all).symm
    rw [hs1, hs2, hdet]
  rw [hQW, hQPW, H_cond_pi_chain Ω matRowSum (m - 1) (fun j f => matColSum f ⟨j.val, by omega⟩)]
  -- Step D: For each j < m - 1, H(Q_j | P, Q_{<j}) ≥ H(Q_j | S_j)
  have hterm_ge : ∀ j : Fin (m - 1),
      H_cond (Ω.map (fun f => (matColSum f ⟨j.val, by omega⟩, matTailSum ⟨j.val, by omega⟩ f))) ≤
        H_cond (Ω.map (fun f => (matColSum f ⟨j.val, by omega⟩,
          (matRowSum f, fun t : {t : Fin (m - 1) // t < j} => matColSum f ⟨t.1.val, by omega⟩)))) := by
    intro j
    let j0 : Fin m := ⟨j.val, by omega⟩
    let E : (Fin m × Fin m → G) → (Fin m × {t : Fin m // t < j0} → G) :=
      fun f p => f (p.1, p.2.1)
    have hE1 : H_cond (Ω.map (fun f => (matColSum f j0, (matRowSum f, E f)))) ≤
        H_cond (Ω.map (fun f => (matColSum f j0,
          (matRowSum f, fun t : {t : Fin (m - 1) // t < j} => matColSum f ⟨t.1.val, by omega⟩)))) :=
      H_cond_le_of_factor_on_supp
        ⟨fun p => (p.1, fun t : {t : Fin (m - 1) // t < j} =>
          ∑ i : Fin m, p.2 (i, ⟨⟨t.1.val, by omega⟩, t.2⟩)), fun _ _ => rfl⟩
    have hrow_split : ∀ (f : Fin m × Fin m → G) (i : Fin m),
        matRowSum f i = matTailSum j0 f i +
          ∑ t : {t : Fin m // t < j0}, E f (i, t) := by
      intro f i
      unfold matRowSum matTailSum E
      have h1 := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
        (p := fun t : Fin m => j0 ≤ t) (f := fun t => f (i, t))).symm
      rw [h1]
      congr 1
      have hflt : Finset.univ.filter (fun t : Fin m => ¬ j0 ≤ t) =
          Finset.univ.filter (fun t : Fin m => t < j0) := by
        ext t; simp [Finset.mem_filter, not_le]
      rw [hflt]
      exact sum_filter_eq_sum_subtype (fun t : Fin m => t < j0) (fun t => f (i, t))
    have hE2 : H_cond (Ω.map (fun f => (matColSum f j0, (matRowSum f, E f)))) =
        H_cond (Ω.map (fun f => (matColSum f j0, (matTailSum j0 f, E f)))) :=
      H_cond_eq_of_determine_on_supp
        ⟨fun p => (fun i => p.1 i - ∑ t : {t : Fin m // t < j0}, p.2 (i, t), p.2), fun f _ =>
          Prod.ext (funext fun i => sub_eq_of_eq_add (hrow_split f i)) rfl⟩
        ⟨fun p => (fun i => p.1 i + ∑ t : {t : Fin m // t < j0}, p.2 (i, t), p.2), fun f _ =>
          Prod.ext (funext fun i => (hrow_split f i).symm) rfl⟩
    have hE3 : H_cond (Ω.map (fun f => (matColSum f j0, (matTailSum j0 f, E f)))) =
        H_cond (Ω.map (fun f => (matColSum f j0, matTailSum j0 f))) := by
      let Ppred : Fin m × Fin m → Prop := fun p => j0 ≤ p.2
      have hsp := Dist.pi_map_split Ppred (fun p : Fin m × Fin m => M p.1 p.2)
      let Ω₁ := Dist.pi (fun p : {p : Fin m × Fin m // Ppred p} => M p.1.1 p.1.2)
      let Ω₂ := Dist.pi (fun p : {p : Fin m × Fin m // ¬ Ppred p} => M p.1.1 p.1.2)
      let fQ : ({p : Fin m × Fin m // Ppred p} → G) → G := fun g => ∑ i : Fin m, g ⟨(i, j0), le_rfl⟩
      let fS : ({p : Fin m × Fin m // Ppred p} → G) → (Fin m → G) := fun g i =>
        ∑ t : {t : Fin m // j0 ≤ t}, g ⟨(i, t.1), t.2⟩
      let fE : ({p : Fin m × Fin m // ¬ Ppred p} → G) → (Fin m × {t : Fin m // t < j0} → G) :=
        fun g p => g ⟨(p.1, p.2.1), not_le.mpr p.2.2⟩
      have hL : Ω.map (fun f => (matColSum f j0, (matTailSum j0 f, E f))) =
          (Ω₁.prod Ω₂).map (fun p => (fQ p.1, (fS p.1, fE p.2))) := by
        rw [← hsp, Dist.map_comp]
        congr 1; funext f
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        funext i; dsimp [matTailSum, fS]
        exact sum_filter_eq_sum_subtype (fun t : Fin m => j0 ≤ t) (fun t => f (i, t))
      have hR : Ω.map (fun f => (matColSum f j0, matTailSum j0 f)) =
          Ω₁.map (fun g => (fQ g, fS g)) := by
        calc Ω.map (fun f => (matColSum f j0, matTailSum j0 f))
            = (Ω₁.prod Ω₂).map (fun p => (fQ p.1, fS p.1)) := by
              rw [← hsp, Dist.map_comp]
              congr 1; funext f
              refine Prod.ext rfl ?_
              funext i; dsimp [matTailSum, fS]
              exact sum_filter_eq_sum_subtype (fun t : Fin m => j0 ≤ t) (fun t => f (i, t))
          _ = ((Ω₁.prod Ω₂).map Prod.fst).map (fun g => (fQ g, fS g)) := by rw [Dist.map_comp]; rfl
          _ = Ω₁.map (fun g => (fQ g, fS g)) := by rw [Dist.map_fst_eq_fst, Dist.prod_fst]
      rw [hL, hR]
      exact H_cond_drop_indep Ω₁ Ω₂ fQ fS fE
    linarith [hE1, hE2, hE3]
  have hsum_ge := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm_ge j)
  linarith

end MultidistanceChainRule

/-! ### Claim 2: Balanced Linear-in-p Dilate Estimates -/

section BalancedDilates

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Weighted independent sum `T_r = ∑_{j = 1}^r j • S_j`. -/
noncomputable def weightedSum (S : Dist G) (r : ℕ) : Dist G :=
  Dist.sumPi (fun j : Fin r => S.map (fun x => (j.val + 1) • x))

theorem weightedSum_one (S : Dist G) : weightedSum S 1 = S := by
  unfold weightedSum
  rw [Dist.sumPi_fin_one]
  have hfun : (fun x : G => ((0 : Fin 1).val + 1) • x) = id := funext (fun x => one_smul ℕ x)
  rw [hfun, Dist.map_id]

/-- Claim 2(a)(i): `H(T_r + T'_s) - H(T_r) ≤ s * d[S; -S]` for `s ≤ r`. -/
theorem weightedSum_conv_le (S : Dist G) {r s : ℕ} (hsr : s ≤ r) :
    H ((weightedSum S r).conv (weightedSum S s)) - H (weightedSum S r) ≤
      (s : ℝ) * ruzsaDist S S.neg := by
  have hkvm := kvm_sum (weightedSum S r) (fun j : Fin s => S.map (fun x => (j.val + 1) • x))
  have hterm : ∀ j : Fin s,
      H ((weightedSum S r).conv (S.map (fun x => (j.val + 1) • x))) - H (weightedSum S r) ≤
        ruzsaDist S S.neg := by
    intro j
    let j' : Fin r := ⟨j.val, by omega⟩
    let φ : G →+ G :=
      { toFun := fun x => (j.val + 1) • x
        map_zero' := by simp
        map_add' := fun x y => by simp [smul_add] }
    have hsplit : weightedSum S r =
        (S.map φ).conv (Dist.sumPi (fun t : {t : Fin r // t ≠ j'} => S.map (fun x => (t.1.val + 1) • x))) :=
      Dist.sumPi_single_conv (fun t : Fin r => S.map (fun x => (t.val + 1) • x)) j'
    let U := Dist.sumPi (fun t : {t : Fin r // t ≠ j'} => S.map (fun x => (t.1.val + 1) • x))
    have h3 := kvm_three (S.map φ) U (S.map φ)
    have hcontr := hom_sum_contraction φ S S
    rw [Dist.conv_map_hom φ S S] at hcontr
    rw [hsplit]
    change H (((S.map φ).conv U).conv (S.map φ)) - H ((S.map φ).conv U) ≤ ruzsaDist S S.neg
    rw [ruzsaDist_self_neg_eq]
    linarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hkvm.trans hsum

/-- Claim 2(a)(ii): `H(T_r - T'_r) - H(T_r) ≤ r * d[S; S]`. -/
theorem weightedSum_sub_le (S : Dist G) (r : ℕ) :
    H ((weightedSum S r).sub (weightedSum S r)) - H (weightedSum S r) ≤
      (r : ℝ) * ruzsaDist S S := by
  have hneg : (weightedSum S r).neg =
      Dist.sumPi (fun j : Fin r => (S.map (fun x => (j.val + 1) • x)).neg) := by
    unfold weightedSum
    let φneg : G →+ G :=
      { toFun := fun x => -x
        map_zero' := neg_zero
        map_add' := fun x y => neg_add x y }
    exact Dist.sumPi_map_hom φneg (fun j : Fin r => S.map (fun x => (j.val + 1) • x))
  rw [Dist.sub_eq_conv_neg, hneg]
  have hkvm := kvm_sum (weightedSum S r) (fun j : Fin r => (S.map (fun x => (j.val + 1) • x)).neg)
  have hterm : ∀ j : Fin r,
      H ((weightedSum S r).conv (S.map (fun x => (j.val + 1) • x)).neg) - H (weightedSum S r) ≤
        ruzsaDist S S := by
    intro j
    let φ : G →+ G :=
      { toFun := fun x => (j.val + 1) • x
        map_zero' := by simp
        map_add' := fun x y => by simp [smul_add] }
    have hsplit : weightedSum S r =
        (S.map φ).conv (Dist.sumPi (fun t : {t : Fin r // t ≠ j} => S.map (fun x => (t.1.val + 1) • x))) :=
      Dist.sumPi_single_conv (fun t : Fin r => S.map (fun x => (t.val + 1) • x)) j
    let U := Dist.sumPi (fun t : {t : Fin r // t ≠ j} => S.map (fun x => (t.1.val + 1) • x))
    have h3 := kvm_three (S.map φ) U (S.map φ).neg
    have hcontr := hom_sum_contraction φ S S.neg
    have hmap_neg : (S.neg).map φ = (S.map φ).neg := by
      unfold Dist.neg; rw [Dist.map_comp, Dist.map_comp]
      congr 1; funext x; exact map_neg φ x
    rw [Dist.conv_map_hom φ S S.neg, hmap_neg] at hcontr
    rw [hsplit]
    change H (((S.map φ).conv U).conv (S.map φ).neg) - H ((S.map φ).conv U) ≤ ruzsaDist S S
    rw [ruzsaDist_self_eq, Dist.sub_eq_conv_neg]
    linarith
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact hkvm.trans hsum

/-- Claim 2(b): For `1 ≤ s ≤ r`, `H(T_{r + s}) - H(T_r) ≤ 2 * s * d[S; -S] + r * d[S; S]`. -/
theorem weightedSum_add_step (S : Dist G) {r s : ℕ} (hs : 1 ≤ s) (hsr : s ≤ r) :
    H (weightedSum S (r + s)) - H (weightedSum S r) ≤
      2 * (s : ℝ) * ruzsaDist S S.neg + (r : ℝ) * ruzsaDist S S := by
  let Ω := (weightedSum S r).prod (Dist.pi (fun _ : Fin s => S))
  let u : G × (Fin s → G) → G := fun p => p.1 + ∑ t : Fin s, (t.val + 1) • p.2 t
  let v : G × (Fin s → G) → G := fun p => -(∑ t : Fin s, r • p.2 t)
  let μ : Dist (G × G) := Ω.map (fun p => (u p, v p))
  have hr := ruzsa_submodularity μ (weightedSum S r)
  -- Identify μ.map (fun q => q.1 - q.2) = weightedSum S (r + s)
  have hL : μ.map (fun q => q.1 - q.2) = weightedSum S (r + s) := by
    have hsum_rs : weightedSum S (r + s) =
        (weightedSum S r).conv (Dist.sumPi (fun t : Fin s => S.map (fun x => (r + t.val + 1) • x))) := by
      unfold weightedSum
      rw [Dist.sumPi_split (fun j : Fin (r + s) => j.val < r)]
      congr 1
      · let e : Fin r ≃ {j : Fin (r + s) // j.val < r} :=
          { toFun := fun j => ⟨⟨j.val, by omega⟩, j.isLt⟩
            invFun := fun ⟨j, hj⟩ => ⟨j.val, hj⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        exact (Dist.sumPi_equiv e _).symm
      · let e : Fin s ≃ {j : Fin (r + s) // ¬ j.val < r} :=
          { toFun := fun t => ⟨⟨r + t.val, by omega⟩, by dsimp; omega⟩
            invFun := fun ⟨j, hj⟩ => ⟨j.val - r, by omega⟩
            left_inv := fun t => by ext; dsimp; omega
            right_inv := fun ⟨j, hj⟩ => by ext; dsimp; omega }
        rw [← Dist.sumPi_equiv e]
        rfl
    have hmap_pi : (Dist.pi (fun _ : Fin s => S)).map (fun f => ∑ t : Fin s, (r + t.val + 1) • f t) =
        Dist.sumPi (fun t : Fin s => S.map (fun x => (r + t.val + 1) • x)) := by
      unfold Dist.sumPi
      rw [← pi_map_coord (fun _ : Fin s => S) (fun t x => (r + t.val + 1) • x), Dist.map_comp]
      rfl
    rw [hsum_rs, ← hmap_pi]
    unfold μ Ω Dist.conv
    rw [Dist.map_comp]
    calc ((weightedSum S r).prod (Dist.pi (fun _ : Fin s => S))).map ((fun q => q.1 - q.2) ∘ fun p => (u p, v p))
        = (((weightedSum S r).prod (Dist.pi (fun _ : Fin s => S))).map
            (fun p => (id p.1, ∑ t : Fin s, (r + t.val + 1) • p.2 t))).map (fun p => p.1 + p.2) := by
          rw [Dist.map_comp]; congr 1; funext ⟨a, f⟩
          simp only [Function.comp_apply, id_eq, u, v, sub_neg_eq_add, add_assoc]
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun t _ => ?_)
          rw [← add_smul]; congr 1; omega
      _ = (((weightedSum S r).map id).prod
            ((Dist.pi (fun _ : Fin s => S)).map (fun f => ∑ t : Fin s, (r + t.val + 1) • f t))).map
            (fun p => p.1 + p.2) := by
          congr 1
          exact Dist.prod_map (weightedSum S r) (Dist.pi (fun _ : Fin s => S)) id
            (fun f => ∑ t : Fin s, (r + t.val + 1) • f t)
      _ = ((weightedSum S r).prod
            ((Dist.pi (fun _ : Fin s => S)).map (fun f => ∑ t : Fin s, (r + t.val + 1) • f t))).map
            (fun p => p.1 + p.2) := by
          rw [Dist.map_id]
  -- Identify μ.fst = (weightedSum S r).conv (weightedSum S s)
  have hμ_fst : μ.fst = (weightedSum S r).conv (weightedSum S s) := by
    have hmap_s : (Dist.pi (fun _ : Fin s => S)).map (fun f => ∑ t : Fin s, (t.val + 1) • f t) =
        weightedSum S s := by
      unfold weightedSum Dist.sumPi
      rw [← pi_map_coord (fun _ : Fin s => S) (fun t x => (t.val + 1) • x), Dist.map_comp]
      rfl
    rw [← Dist.map_fst_eq_fst]
    unfold μ Ω Dist.conv
    rw [Dist.map_comp, ← hmap_s]
    calc ((weightedSum S r).prod (Dist.pi (fun _ : Fin s => S))).map (Prod.fst ∘ fun p => (u p, v p))
        = (((weightedSum S r).prod (Dist.pi (fun _ : Fin s => S))).map
            (fun p => (id p.1, ∑ t : Fin s, (t.val + 1) • p.2 t))).map (fun p => p.1 + p.2) := by
          rw [Dist.map_comp]; rfl
      _ = (((weightedSum S r).map id).prod
            ((Dist.pi (fun _ : Fin s => S)).map (fun f => ∑ t : Fin s, (t.val + 1) • f t))).map
            (fun p => p.1 + p.2) := by
          congr 1
          exact Dist.prod_map (weightedSum S r) (Dist.pi (fun _ : Fin s => S)) id
            (fun f => ∑ t : Fin s, (t.val + 1) • f t)
      _ = ((weightedSum S r).prod
            ((Dist.pi (fun _ : Fin s => S)).map (fun f => ∑ t : Fin s, (t.val + 1) • f t))).map
            (fun p => p.1 + p.2) := by
          rw [Dist.map_id]
  -- First RHS term: H((μ.prod T_r).map (fun p => p.1.1 - p.2)) - H(T_r) ≤ r d[S; S] + s d[S; -S]
  have hR1 : H ((μ.prod (weightedSum S r)).map (fun p => p.1.1 - p.2)) - H (weightedSum S r) ≤
      (r : ℝ) * ruzsaDist S S + (s : ℝ) * ruzsaDist S S.neg := by
    have hlaw : (μ.prod (weightedSum S r)).map (fun p => p.1.1 - p.2) =
        ((weightedSum S r).conv (weightedSum S r).neg).conv (weightedSum S s) := by
      calc (μ.prod (weightedSum S r)).map (fun p => p.1.1 - p.2)
          = ((μ.prod (weightedSum S r)).map (fun p => (p.1.1, id p.2))).map (fun q => q.1 - q.2) := by
            rw [Dist.map_comp]; rfl
        _ = ((μ.map Prod.fst).prod ((weightedSum S r).map id)).map (fun q => q.1 - q.2) := by
            rw [Dist.prod_map]
        _ = μ.fst.sub (weightedSum S r) := by rw [Dist.map_fst_eq_fst, Dist.map_id]; rfl
        _ = ((weightedSum S r).conv (weightedSum S s)).conv (weightedSum S r).neg := by
            rw [hμ_fst, Dist.sub_eq_conv_neg]
        _ = ((weightedSum S r).conv (weightedSum S r).neg).conv (weightedSum S s) := by
            rw [Dist.conv_assoc, Dist.conv_comm (weightedSum S s), ← Dist.conv_assoc]
    rw [hlaw]
    have h3 := kvm_three (weightedSum S r) (weightedSum S r).neg (weightedSum S s)
    have ha1 := weightedSum_sub_le S r
    rw [Dist.sub_eq_conv_neg] at ha1
    have ha2 := weightedSum_conv_le S hsr
    linarith
  -- Second RHS term: H((μ.prod T_r).map (fun p => p.1.2 - p.2)) - H(T_r) ≤ s d[S; -S]
  have hR2 : H ((μ.prod (weightedSum S r)).map (fun p => p.1.2 - p.2)) - H (weightedSum S r) ≤
      (s : ℝ) * ruzsaDist S S.neg := by
    let φr : G →+ G :=
      { toFun := fun x => r • x
        map_zero' := by simp
        map_add' := fun x y => by simp [smul_add] }
    have hμ_snd : μ.snd = (Dist.sumPi (fun _ : Fin s => S.map φr)).neg := by
      have hmap_r : (Dist.pi (fun _ : Fin s => S)).map (fun f => ∑ t : Fin s, r • f t) =
          Dist.sumPi (fun _ : Fin s => S.map φr) := by
        unfold Dist.sumPi
        rw [← pi_map_coord (fun _ : Fin s => S) (fun _ x => φr x), Dist.map_comp]
        rfl
      rw [← Dist.map_snd_eq_snd]
      unfold μ Ω Dist.neg
      rw [Dist.map_comp]
      calc ((weightedSum S r).prod (Dist.pi (fun _ : Fin s => S))).map (fun p => -(∑ t : Fin s, r • p.2 t))
          = (((weightedSum S r).prod (Dist.pi (fun _ : Fin s => S))).map Prod.snd).map
              (fun f => -(∑ t : Fin s, r • f t)) := by rw [Dist.map_comp]; rfl
        _ = ((Dist.pi (fun _ : Fin s => S)).map (fun f => ∑ t : Fin s, r • f t)).map (fun x => -x) := by
            rw [Dist.map_snd_eq_snd, Dist.prod_snd, Dist.map_comp]; rfl
        _ = (Dist.sumPi (fun _ : Fin s => S.map φr)).map (fun x => -x) := by rw [hmap_r]
    have hHlaw : H ((μ.prod (weightedSum S r)).map (fun p => p.1.2 - p.2)) =
        H ((weightedSum S r).conv (Dist.sumPi (fun _ : Fin s => S.map φr))) := by
      have h1 : (μ.prod (weightedSum S r)).map (fun p => p.1.2 - p.2) =
          μ.snd.sub (weightedSum S r) := by
        calc (μ.prod (weightedSum S r)).map (fun p => p.1.2 - p.2)
            = ((μ.prod (weightedSum S r)).map (fun p => (p.1.2, id p.2))).map (fun q => q.1 - q.2) := by
              rw [Dist.map_comp]; rfl
          _ = ((μ.map Prod.snd).prod ((weightedSum S r).map id)).map (fun q => q.1 - q.2) := by
              rw [Dist.prod_map]
          _ = μ.snd.sub (weightedSum S r) := by rw [Dist.map_snd_eq_snd, Dist.map_id]; rfl
      rw [h1, hμ_snd, Dist.sub_eq_conv_neg, ← Dist.conv_neg, H_neg, Dist.conv_comm]
    rw [hHlaw]
    have hkvm := kvm_sum (weightedSum S r) (fun _ : Fin s => S.map φr)
    have hr1 : 1 ≤ r := hs.trans hsr
    let jlast : Fin r := ⟨r - 1, by omega⟩
    have hsingle : H ((weightedSum S r).conv (S.map φr)) - H (weightedSum S r) ≤ ruzsaDist S S.neg := by
      have hsplit : weightedSum S r =
          (S.map φr).conv (Dist.sumPi (fun t : {t : Fin r // t ≠ jlast} => S.map (fun x => (t.1.val + 1) • x))) := by
        have h := Dist.sumPi_single_conv (fun t : Fin r => S.map (fun x => (t.val + 1) • x)) jlast
        have heq : S.map (fun x => (jlast.val + 1) • x) = S.map φr := by
          congr 1; funext x; dsimp [jlast, φr]; congr 1; omega
        rwa [heq] at h
      let U := Dist.sumPi (fun t : {t : Fin r // t ≠ jlast} => S.map (fun x => (t.1.val + 1) • x))
      have h3 := kvm_three (S.map φr) U (S.map φr)
      have hcontr := hom_sum_contraction φr S S
      rw [Dist.conv_map_hom φr S S] at hcontr
      rw [hsplit, ruzsaDist_self_neg_eq]
      linarith
    have hsum : ∑ _t : Fin s, (H ((weightedSum S r).conv (S.map φr)) - H (weightedSum S r)) ≤
        (s : ℝ) * ruzsaDist S S.neg := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg s)
    exact hkvm.trans hsum
  rw [hL] at hr
  linarith

/-- Binary ceiling-log recursion: `Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1` for `n ≥ 2`. -/
theorem clog2_half_step {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by omega)]
    have h1 : (n + 1) / 2 ≤ 2 ^ Nat.clog 2 ((n + 1) / 2) := Nat.le_pow_clog (by omega) _
    rw [pow_succ']
    omega
  · have hpos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
    have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ']
    rw [hpow] at hle
    have hhalf : (n + 1) / 2 ≤ 2 ^ (Nat.clog 2 n - 1) := by omega
    have hc : Nat.clog 2 ((n + 1) / 2) ≤ Nat.clog 2 n - 1 :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr hhalf
    omega

/-- Strong induction for `H(T_q) - H(S)`:
`H(T_q) - H(S) ≤ 2 * (q - 1) * d[S; -S] + (q - 1 + ⌈log_2 q⌉) * d[S; S]` for all `q ≥ 1`. -/
theorem weightedSum_entropy_bound (S : Dist G) :
    ∀ {q : ℕ}, 1 ≤ q →
      H (weightedSum S q) - H S ≤
        2 * ((q - 1 : ℕ) : ℝ) * ruzsaDist S S.neg +
          ((q - 1 + Nat.clog 2 q : ℕ) : ℝ) * ruzsaDist S S := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hq1
    by_cases hq : q = 1
    · subst hq
      rw [weightedSum_one, Nat.clog_one_right]
      simp
    · have hq2 : 2 ≤ q := by omega
      let r := (q + 1) / 2
      let s := q - r
      have hr1 : 1 ≤ r := by omega
      have hs1 : 1 ≤ s := by omega
      have hsr : s ≤ r := by omega
      have hrlt : r < q := by omega
      have hrs : r + s = q := by omega
      have hstep := weightedSum_add_step S hs1 hsr
      rw [hrs] at hstep
      have hih := ih r hrlt hr1
      have hclog := clog2_half_step hq2
      have hdd_nn := ruzsaDist_nonneg S S
      have hdn_nn := ruzsaDist_nonneg S S.neg
      have hc1 : 2 * ((r - 1 : ℕ) : ℝ) + 2 * (s : ℝ) = 2 * ((q - 1 : ℕ) : ℝ) := by
        have hnat : (r - 1) + s = q - 1 := by omega
        have : ((r - 1 : ℕ) : ℝ) + (s : ℝ) = ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hc2 : ((r - 1 + Nat.clog 2 r : ℕ) : ℝ) + (r : ℝ) ≤ ((q - 1 + Nat.clog 2 q : ℕ) : ℝ) := by
        have hnat : (r - 1 + Nat.clog 2 r) + r ≤ q - 1 + Nat.clog 2 q := by
          dsimp [r, s] at *; omega
        exact_mod_cast hnat
      have hterm1 : 2 * ((r - 1 : ℕ) : ℝ) * ruzsaDist S S.neg + 2 * (s : ℝ) * ruzsaDist S S.neg =
          2 * ((q - 1 : ℕ) : ℝ) * ruzsaDist S S.neg := by nlinarith
      have hterm2 : ((r - 1 + Nat.clog 2 r : ℕ) : ℝ) * ruzsaDist S S + (r : ℝ) * ruzsaDist S S ≤
          ((q - 1 + Nat.clog 2 q : ℕ) : ℝ) * ruzsaDist S S := by nlinarith
      linarith

/-- Claim 2(c): For odd `p ≥ 3`, `q = (p - 1) / 2`, `L = ⌈log_2 q⌉`, and `Δ = D[S, ..., S]` (`p` copies),
`H(T_q - T'_q) - H(S) ≤ (3p - 7 + 2L) Δ`. -/
theorem balanced_dilate_bound {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) (S : Dist G) :
    let q := (p - 1) / 2
    let L := Nat.clog 2 q
    let Δ := multiDist (fun _ : Fin p => S)
    H ((weightedSum S q).sub (weightedSum S q)) - H S ≤
      (3 * (p : ℝ) - 7 + 2 * (L : ℝ)) * Δ := by
  intro q L Δ
  have hq1 : 1 ≤ q := by rcases hodd with ⟨k, rfl⟩; omega
  have hp_eq : p = 2 * q + 1 := by rcases hodd with ⟨k, rfl⟩; omega
  have h1 := weightedSum_entropy_bound S hq1
  have h2 := weightedSum_sub_le S q
  have hd_neg : ruzsaDist S S.neg ≤ Δ := by
    rw [ruzsaDist_self_neg_eq]
    dsimp [Δ]
    rw [multiDist_const (by omega)]
    have hsp : H (S.conv S) ≤ H (Dist.sumPi (fun _ : Fin p => S)) := by
      rw [Dist.sumPi_split (fun i : Fin p => i.val < 2) (fun _ : Fin p => S)]
      have hconv : Dist.sumPi (fun i : {i : Fin p // i.val < 2} => S) = S.conv S := by
        let e : Fin 2 ≃ {i : Fin p // i.val < 2} :=
          { toFun := fun k => ⟨⟨k.val, by omega⟩, k.isLt⟩
            invFun := fun ⟨i, hi⟩ => ⟨i.val, hi⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [← Dist.sumPi_equiv e, Dist.sumPi_fin_two]
      rw [hconv]
      exact H_le_H_conv_left _ _
    linarith
  have hd_self : ruzsaDist S S ≤ 2 * Δ := (ruzsaDist_self_le_two_self_neg S).trans (by linarith)
  have hcomb : H ((weightedSum S q).sub (weightedSum S q)) - H S ≤
      2 * ((q - 1 : ℕ) : ℝ) * ruzsaDist S S.neg +
        (((q - 1 + L : ℕ) : ℝ) + (q : ℝ)) * ruzsaDist S S := by
    linarith
  have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq1, Nat.cast_one]
  have hp_cast : (p : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hp_eq
  have hcoeff1_nn : 0 ≤ 2 * ((q - 1 : ℕ) : ℝ) := by positivity
  have hcoeff2_nn : 0 ≤ ((q - 1 + L : ℕ) : ℝ) + (q : ℝ) := by positivity
  have hbound : 2 * ((q - 1 : ℕ) : ℝ) * ruzsaDist S S.neg +
      (((q - 1 + L : ℕ) : ℝ) + (q : ℝ)) * ruzsaDist S S ≤
      (2 * ((q - 1 : ℕ) : ℝ) + 2 * (((q - 1 + L : ℕ) : ℝ) + (q : ℝ))) * Δ := by
    nlinarith
  have hcoeff_eq : 2 * ((q - 1 : ℕ) : ℝ) + 2 * (((q - 1 + L : ℕ) : ℝ) + (q : ℝ)) =
      3 * (p : ℝ) - 7 + 2 * (L : ℝ) := by
    push_cast [Nat.cast_add]
    rw [hq_cast, hp_cast]
    ring
  rw [hcoeff_eq] at hbound
  exact hcomb.trans hbound

end BalancedDilates

/-! ### Theorem 2 Modular Helpers (Claim 1, Endgame BSG, Conditioning Chain, Balanced Dilate Law) -/

/-- Auxiliary ceiling log `L(p) = ⌈log_2((p - 1) / 2)⌉`. -/
def oddTorsionL (p : ℕ) : ℕ := Nat.clog 2 ((p - 1) / 2)

/-- Optimal penalty weight `η_p = ((9/2) p^2 - (11/2) p + p L)^{-1}`. -/
noncomputable def oddTorsionEta (p : ℕ) : ℝ :=
  ((9 / 2 : ℝ) * (p : ℝ) ^ 2 - (11 / 2 : ℝ) * (p : ℝ) + (p : ℝ) * (oddTorsionL p : ℝ))⁻¹

/-- Explicit diagonal PFR bound `B(p) = 2 / η_p = 9 p^2 - 11 p + 2 p L`. -/
noncomputable def oddTorsionBound (p : ℕ) : ℝ :=
  9 * (p : ℝ) ^ 2 - 11 * (p : ℝ) + 2 * (p : ℝ) * (oddTorsionL p : ℝ)

/-- Explicit sum-doubling PFR bound `B_+(p) = ((p - 1) / p) * B(p)`. -/
noncomputable def oddTorsionSumBound (p : ℕ) : ℝ :=
  (((p : ℝ) - 1) / (p : ℝ)) * oddTorsionBound p

theorem clog2_le_pred {q : ℕ} (hq : 1 ≤ q) : Nat.clog 2 q ≤ q - 1 := by
  rw [Nat.clog_le_iff_le_pow (by omega)]
  induction q with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk : k' + 1 ≤ 2 ^ k' := ih (by omega)
      have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by rw [pow_succ']
      have h1 : k' + 1 + 1 - 1 = k' + 1 := by omega
      rw [h1, hpow]
      omega

theorem oddTorsionL_bound {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    2 * oddTorsionL p ≤ p - 3 := by
  rcases hodd with ⟨q, rfl⟩
  have hq1 : 1 ≤ q := by omega
  have hdiv : (2 * q + 1 - 1) / 2 = q := by omega
  unfold oddTorsionL
  rw [hdiv]
  have h := clog2_le_pred hq1
  omega

theorem oddTorsionEta_pos {p : ℕ} (hp3 : 3 ≤ p) : 0 < oddTorsionEta p := by
  unfold oddTorsionEta
  refine inv_pos.mpr ?_
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hL : (0 : ℝ) ≤ (oddTorsionL p : ℝ) := Nat.cast_nonneg _
  nlinarith

theorem two_div_oddTorsionEta (p : ℕ) : 2 / oddTorsionEta p = oddTorsionBound p := by
  unfold oddTorsionEta oddTorsionBound
  rw [div_inv_eq_mul]
  ring

theorem oddTorsionBound_le {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    oddTorsionBound p ≤ 10 * (p : ℝ) ^ 2 - 12 * (p : ℝ) := by
  have hL : 2 * (oddTorsionL p : ℝ) ≤ (p : ℝ) - 3 := by
    have h := oddTorsionL_bound hp3 hodd
    have hcast : ((2 * oddTorsionL p : ℕ) : ℝ) ≤ ((p - 3 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hp3] at hcast
    push_cast at hcast
    linarith
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  unfold oddTorsionBound
  nlinarith

theorem oddTorsionBound_lt {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    oddTorsionBound p < 10 * (p : ℝ) ^ 2 := by
  have h := oddTorsionBound_le hp3 hodd
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  linarith

theorem oddTorsionSumBound_add_one_lt {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    1 + oddTorsionSumBound p < 10 * (p : ℝ) ^ 2 := by
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hppos : (0 : ℝ) < (p : ℝ) := by linarith
  have hle := oddTorsionBound_le hp3 hodd
  unfold oddTorsionSumBound
  have hfrac : (((p : ℝ) - 1) / (p : ℝ)) * oddTorsionBound p ≤
      (((p : ℝ) - 1) / (p : ℝ)) * (10 * (p : ℝ) ^ 2 - 12 * (p : ℝ)) :=
    mul_le_mul_of_nonneg_left hle (div_nonneg (by linarith) hppos.le)
  have hsimp : (((p : ℝ) - 1) / (p : ℝ)) * (10 * (p : ℝ) ^ 2 - 12 * (p : ℝ)) =
      ((p : ℝ) - 1) * (10 * (p : ℝ) - 12) := by
    field_simp [hppos.ne']
  rw [hsimp] at hfrac
  nlinarith

/-- Claim 1 (Dual Step-1 bounds) for any Latin-square `p × p` array `M` whose rows and columns
are permutations of a `Φ`-minimizer `X : Fin p → Dist G`. -/
private theorem claim1_of_latin {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp : 2 ≤ p) {η : ℝ} (hη : 0 ≤ η)
    {τ : Dist G → ℝ} (hτ : OneSidedAdmissible τ)
    {X : Fin p → Dist G}
    (hmin : ∀ Z : Fin p → Dist G,
      multiDist X + η * ∑ r : Fin p, τ (X r) ≤ multiDist Z + η * ∑ r : Fin p, τ (Z r))
    (M : Fin p → Fin p → Dist G)
    (hrow_perm : ∀ i : Fin p, ∃ e : Fin p ≃ Fin p, ∀ j : Fin p, M i j = X (e j))
    (hcol_perm : ∀ j : Fin p, ∃ e : Fin p ≃ Fin p, ∀ i : Fin p, M i j = X (e i)) :
    let Ω : Dist (Fin p × Fin p → G) := Dist.pi (fun q : Fin p × Fin p => M q.1 q.2)
    let k := multiDist X
    let S := Dist.sumPi X
    let Δ := multiDist (fun _ : Fin p => S)
    I_cmut (Ω.map (fun f => ((matRowSum f, matColSum f), matTotSum f))) ≤ (p : ℝ) * η * k ∧
    I_cmut (Ω.map (fun f => ((matRowSum f, matColSum f), matTotSum f))) ≤
      (1 + (p : ℝ) * η / 2) * k - Δ := by
  intro Ω k S Δ
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrow_sum_eq : ∀ i : Fin p, Dist.sumPi (fun j : Fin p => M i j) = S := by
    intro i
    obtain ⟨e, he⟩ := hrow_perm i
    have hfun : (fun j : Fin p => M i j) = (fun j : Fin p => X (e j)) := funext he
    rw [hfun]
    exact Dist.sumPi_equiv e X
  have hcol_multi : ∀ j : Fin p, multiDist (fun i : Fin p => M i j) = k := by
    intro j
    obtain ⟨e, he⟩ := hcol_perm j
    have hfun : (fun i : Fin p => M i j) = (fun i : Fin p => X (e i)) := funext he
    rw [hfun]
    exact multiDist_perm e X
  have hcol_tau : ∀ j : Fin p, ∑ i : Fin p, τ (M i j) = ∑ r : Fin p, τ (X r) := by
    intro j
    obtain ⟨e, he⟩ := hcol_perm j
    simp_rw [he]
    exact Equiv.sum_comp e (fun r => τ (X r))
  have hcol_H : ∀ j : Fin p, ∑ i : Fin p, H (M i j) = ∑ r : Fin p, H (X r) := by
    intro j
    obtain ⟨e, he⟩ := hcol_perm j
    simp_rw [he]
    exact Equiv.sum_comp e (fun r => H (X r))
  have hchain := multidistance_chain_rule hp M
  have hAj : ∀ j : Fin (p - 1),
      multiDist (fun i : Fin p => M i ⟨j.val, by omega⟩) -
        ∑ s : Fin p → G,
          (Dist.pi (fun i : Fin p => (matRowPair M i ⟨j.val, by omega⟩).snd)).p s *
            multiDist (fun i : Fin p => (matRowPair M i ⟨j.val, by omega⟩).condFst (s i)) ≤
        (η / 2) * ∑ i : Fin p, I_mut (matRowPair M i ⟨j.val, by omega⟩) := by
    intro j
    let j0 : Fin p := ⟨j.val, by omega⟩
    let wS : Dist (Fin p → G) := Dist.pi (fun i : Fin p => (matRowPair M i j0).snd)
    have hstep_s : ∀ s : Fin p → G,
        k - multiDist (fun i : Fin p => (matRowPair M i j0).condFst (s i)) ≤
          η * (∑ i : Fin p, τ ((matRowPair M i j0).condFst (s i)) - ∑ r : Fin p, τ (X r)) := by
      intro s
      have hm := hmin (fun i : Fin p => (matRowPair M i j0).condFst (s i))
      linarith
    have havg : k - ∑ s : Fin p → G, wS.p s * multiDist (fun i : Fin p => (matRowPair M i j0).condFst (s i)) ≤
        η * (∑ i : Fin p, condPenalty τ (matRowPair M i j0) - ∑ r : Fin p, τ (X r)) := by
      have h1 : ∑ s : Fin p → G, wS.p s * (k - multiDist (fun i : Fin p => (matRowPair M i j0).condFst (s i))) ≤
          ∑ s : Fin p → G, wS.p s *
            (η * (∑ i : Fin p, τ ((matRowPair M i j0).condFst (s i)) - ∑ r : Fin p, τ (X r))) :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (hstep_s s) (wS.nonneg s))
      have hL : ∑ s : Fin p → G, wS.p s * (k - multiDist (fun i : Fin p => (matRowPair M i j0).condFst (s i))) =
          k - ∑ s : Fin p → G, wS.p s * multiDist (fun i : Fin p => (matRowPair M i j0).condFst (s i)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, wS.sum_eq_one, one_mul]
      have hR : ∑ s : Fin p → G, wS.p s *
            (η * (∑ i : Fin p, τ ((matRowPair M i j0).condFst (s i)) - ∑ r : Fin p, τ (X r))) =
          η * (∑ i : Fin p, condPenalty τ (matRowPair M i j0) - ∑ r : Fin p, τ (X r)) := by
        have hpull : ∀ s : Fin p → G,
            wS.p s * (η * (∑ i : Fin p, τ ((matRowPair M i j0).condFst (s i)) - ∑ r : Fin p, τ (X r))) =
            η * ((∑ i : Fin p, wS.p s * τ ((matRowPair M i j0).condFst (s i))) -
              wS.p s * ∑ r : Fin p, τ (X r)) := fun s => by
          rw [← Finset.mul_sum]; ring
        simp_rw [hpull, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, wS.sum_eq_one, one_mul]
        congr 2
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ =>
          pi_avg_coord (fun r => (matRowPair M r j0).snd) i (fun x => τ ((matRowPair M i j0).condFst x)))
      rw [hL, hR] at h1
      exact h1
    have hcond_le : ∑ i : Fin p, condPenalty τ (matRowPair M i j0) - ∑ r : Fin p, τ (X r) ≤
        (1 / 2) * ∑ i : Fin p, I_mut (matRowPair M i j0) := by
      rw [← hcol_tau j0, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      have hcb := hτ.cond_bound_any (matRowPair M i j0)
      rw [matRowPair_fst M i j0] at hcb
      linarith
    rw [hcol_multi j0]
    have hmul := mul_le_mul_of_nonneg_left hcond_le hη
    linarith
  have hsum_Aj :
      ∑ j : Fin (p - 1),
        (multiDist (fun i : Fin p => M i ⟨j.val, by omega⟩) -
          ∑ s : Fin p → G,
            (Dist.pi (fun i : Fin p => (matRowPair M i ⟨j.val, by omega⟩).snd)).p s *
              multiDist (fun i : Fin p => (matRowPair M i ⟨j.val, by omega⟩).condFst (s i))) ≤
        ((p : ℝ) * η / 2) * k := by
    have h1 := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hAj j)
    rw [← Finset.mul_sum, Finset.sum_comm] at h1
    have hsum_eval : ∑ i : Fin p, ∑ j : Fin (p - 1), I_mut (matRowPair M i ⟨j.val, by omega⟩) =
        (p : ℝ) * k := by
      simp_rw [matRowPair_telescope hp M, hrow_sum_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcol_H ⟨p - 1, by omega⟩]
      dsimp [k, S, multiDist]
      field_simp [hp_pos.ne']
    rw [hsum_eval] at h1
    linarith
  have hB_eq : multiDist (fun i : Fin p => M i ⟨p - 1, by omega⟩) -
      multiDist (fun i : Fin p => Dist.sumPi (fun j : Fin p => M i j)) = k - Δ := by
    rw [hcol_multi ⟨p - 1, by omega⟩]
    have hfun : (fun i : Fin p => Dist.sumPi (fun j : Fin p => M i j)) = (fun _ : Fin p => S) :=
      funext hrow_sum_eq
    rw [hfun]
  have hB_le : k - Δ ≤ ((p : ℝ) * η / 2) * k := by
    have hm := hmin (fun _ : Fin p => S)
    have hconv : ∑ i : Fin p, (τ S - τ (M i ⟨p - 1, by omega⟩)) ≤ (1 / 2) * ((p : ℝ) * k) := by
      have hterm : ∀ i : Fin p,
          τ S - τ (M i ⟨p - 1, by omega⟩) ≤ (1 / 2) * (H S - H (M i ⟨p - 1, by omega⟩)) := by
        intro i
        have hsp : S = (M i ⟨p - 1, by omega⟩).conv
            (Dist.sumPi (fun t : {t : Fin p // t ≠ ⟨p - 1, by omega⟩} => M i t.1)) := by
          rw [← hrow_sum_eq i]
          exact Dist.sumPi_single_conv (fun j => M i j) ⟨p - 1, by omega⟩
        have hcb := hτ.conv_bound (M i ⟨p - 1, by omega⟩)
          (Dist.sumPi (fun t : {t : Fin p // t ≠ ⟨p - 1, by omega⟩} => M i t.1))
        rw [← hsp] at hcb
        linarith
      have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
      rw [← Finset.mul_sum] at hsum
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      rw [hcol_H ⟨p - 1, by omega⟩] at hsum
      have hpk : (p : ℝ) * H S - ∑ r : Fin p, H (X r) = (p : ℝ) * k := by
        dsimp [k, S, multiDist]
        field_simp [hp_pos.ne']
      rw [hpk] at hsum
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      exact hsum
    rw [Finset.sum_sub_distrib, hcol_tau ⟨p - 1, by omega⟩] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hη
    linarith
  exact ⟨by linarith [hchain, hsum_Aj, hB_eq, hB_le], by linarith [hchain, hsum_Aj, hB_eq]⟩

/-- Endgame BSG averaging helper: for `Z₁ + Z₂ + Z₃ = 0`,
`E_{z,w} d[-U_{z,w}; U_{z,w}] ≤ I(Z₁:Z₂|W) + I(Z₁:Z₃|W) + I(Z₂:Z₃|W)`. -/
private theorem odd_torsion_bsg_avg {ω G : Type*} [Fintype ω] [AddCommGroup G] [Fintype G]
    (Ω : Dist ω) (Z₁ Z₂ Z₃ W : ω → G) (hsum : ∀ f, Z₁ f + Z₂ f + Z₃ f = 0) :
    let μZ₂ : Dist (G × (G × G)) := Ω.map (fun f => (Z₂ f, (Z₃ f, W f)))
    ∑ zw : G × G, μZ₂.snd.p zw * ruzsaDist (μZ₂.condFst zw).neg (μZ₂.condFst zw) ≤
      I_cmut (Ω.map (fun f => ((Z₁ f, Z₂ f), W f))) +
      I_cmut (Ω.map (fun f => ((Z₁ f, Z₃ f), W f))) +
      I_cmut (Ω.map (fun f => ((Z₂ f, Z₃ f), W f))) := by
  classical
  intro μZ₂
  let μW : Dist ((G × G) × G) := Ω.map (fun f => ((Z₁ f, Z₂ f), W f))
  have hμW_snd : μW.snd = Ω.map W := by rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  have hμZ₂_snd : μZ₂.snd = Ω.map (fun f => (Z₃ f, W f)) := by
    rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
  have hprob_le : ∀ z w : G, μZ₂.snd.p (z, w) ≤ μW.snd.p w := by
    intro z w
    have hmw : μW.snd = μZ₂.snd.snd := by
      rw [hμW_snd, hμZ₂_snd, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [hmw, Dist.snd_p]
    exact Finset.single_le_sum (fun z' _ => μZ₂.snd.nonneg (z', w)) (Finset.mem_univ z)
  have hper_w : ∀ w : G, 0 < μW.snd.p w →
      ∑ z : G, μZ₂.snd.p (z, w) * ruzsaDist (μZ₂.condFst (z, w)).neg (μZ₂.condFst (z, w)) ≤
        μW.snd.p w * (I_mut (μW.condFst w) +
          I_mut ((μW.condFst w).map (fun ab => (ab.1, ab.1 + ab.2))) +
          I_mut ((μW.condFst w).map (fun ab => (ab.2, ab.1 + ab.2)))) := by
    intro w hw
    let νw := μW.condFst w
    let νZw := νw.map (fun ab => (ab, ab.1 + ab.2))
    have hbsg := entropic_bsg νw
    have hmul := mul_le_mul_of_nonneg_left hbsg hw.le
    have hνZw_eq : νZw = (Ω.map (fun f => (((Z₁ f, Z₂ f), -Z₃ f), W f))).condFst w := by
      have h1 : νZw = (μW.map (fun r => ((r.1, r.1.1 + r.1.2), r.2))).condFst w :=
        (Dist.condFst_map_left μW (fun ab : G × G => (ab, ab.1 + ab.2)) w).symm
      rw [h1]
      congr 1
      dsimp [μW]; rw [Dist.map_comp]
      congr 1; funext f
      simp only [Function.comp_apply]
      rw [eq_neg_of_add_eq_zero_left (hsum f)]
    have hLHS_eq : μW.snd.p w * ∑ z' : G, νZw.snd.p z' *
          ruzsaDist (νZw.condFst z').fst (νZw.condFst z').snd =
        ∑ z : G, μZ₂.snd.p (z, w) * ruzsaDist (μZ₂.condFst (z, w)).neg (μZ₂.condFst (z, w)) := by
      rw [Finset.mul_sum]
      rw [← Equiv.sum_comp (Equiv.neg G) (fun z' => μW.snd.p w *
        (νZw.snd.p z' * ruzsaDist (νZw.condFst z').fst (νZw.condFst z').snd))]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      dsimp [Equiv.neg]
      have hprob : μW.snd.p w * νZw.snd.p (-z) = μZ₂.snd.p (z, w) := by
        have hsnd_νZw : νZw.snd = (Ω.map (fun f => (-Z₃ f, W f))).condFst w := by
          rw [hνZw_eq, ← Dist.map_snd_eq_snd, ← Dist.condFst_map_left, Dist.map_comp]; rfl
        have hs : (Ω.map (fun f => (-Z₃ f, W f))).snd = μW.snd := by
          rw [hμW_snd, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
        have hw' : 0 < (Ω.map (fun f => (-Z₃ f, W f))).snd.p w := by rwa [hs]
        rw [hsnd_νZw, Dist.condFst_p_of_pos hw', hs, mul_div_cancel₀ _ hw.ne', hμZ₂_snd]
        simp only [Dist.map_p]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext f; simp [neg_inj]
      by_cases hzw : 0 < μZ₂.snd.p (z, w)
      · have hnegz : 0 < νZw.snd.p (-z) := by
          by_contra hle
          have h0 : νZw.snd.p (-z) = 0 := le_antisymm (not_lt.mp hle) (νZw.snd.nonneg _)
          rw [h0, mul_zero] at hprob; linarith
        have hcf_snd : (νZw.condFst (-z)).snd = μZ₂.condFst (z, w) := by
          ext b
          rw [Dist.snd_p, Dist.condFst_p_of_pos hzw]
          have h1 : ∑ a : G, (νZw.condFst (-z)).p (a, b) =
              (∑ a : G, νZw.p ((a, b), -z)) / νZw.snd.p (-z) := by
            simp_rw [Dist.condFst_p_of_pos hnegz, ← Finset.sum_div]
          rw [h1]
          have hnum : μW.snd.p w * ∑ a : G, νZw.p ((a, b), -z) = μZ₂.p (b, (z, w)) := by
            rw [hνZw_eq]
            have hs : (Ω.map (fun f => (((Z₁ f, Z₂ f), -Z₃ f), W f))).snd = μW.snd := by
              rw [hμW_snd, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
            have hw'' : 0 < (Ω.map (fun f => (((Z₁ f, Z₂ f), -Z₃ f), W f))).snd.p w := by rwa [hs]
            simp_rw [Dist.condFst_p_of_pos hw'', hs, ← Finset.sum_div]
            rw [mul_div_cancel₀ _ hw.ne']
            dsimp [μZ₂]
            simp only [Dist.map_p, Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun f _ => ?_)
            by_cases hf : (Z₂ f, (Z₃ f, W f)) = (b, (z, w))
            · rw [if_pos hf, Finset.sum_eq_single (Z₁ f)]
              · rcases Prod.mk.inj hf with ⟨h2, h34⟩
                rcases Prod.mk.inj h34 with ⟨h3, h4⟩
                rw [if_pos (by rw [h2, h3, h4])]
              · intro a _ ha
                rw [if_neg]; intro heq; exact ha ((Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).1).1).1).symm
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [if_neg hf]
              refine Finset.sum_eq_zero (fun a _ => ?_)
              rw [if_neg]; intro heq
              apply hf
              have h1 := Prod.mk.inj heq
              have h2 := Prod.mk.inj h1.1
              have h3 := Prod.mk.inj h2.1
              exact Prod.ext h3.2 (Prod.ext (neg_inj.mp h2.2) h1.2)
          rw [← hprob, ← hnum]
          field_simp [hw.ne', hnegz.ne']
        have hcf_fst : (νZw.condFst (-z)).fst = (μZ₂.condFst (z, w)).neg.translate (-z) := by
          rw [← hcf_snd]
          ext a
          rw [Dist.translate_p, Dist.neg_p, Dist.fst_p, Dist.snd_p]
          have hsupp : ∀ a' b : G, a' + b ≠ -z → (νZw.condFst (-z)).p (a', b) = 0 := by
            intro a' b hne
            rw [Dist.condFst_p_of_pos hnegz]
            have h0 : νZw.p ((a', b), -z) = 0 :=
              Dist.map_p_injective_eq_zero νw (fun p h => by
                rcases Prod.mk.inj h with ⟨rfl, h2⟩; exact hne h2)
            rw [h0, zero_div]
          rw [Finset.sum_eq_single (-z - a)]
          · rw [Finset.sum_eq_single a]
            · congr 2; abel
            · intro a' _ ha'
              exact hsupp a' (-(a - -z)) (fun h => ha' (by
                have : a' = -z - -(a - -z) := eq_sub_of_add_eq h
                simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this))
            · intro h; exact absurd (Finset.mem_univ a) h
          · intro b _ hb
            exact hsupp a b (fun h => hb (eq_sub_of_add_eq' h))
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hcf_fst, hcf_snd, ruzsaDist_translate_left, ← mul_assoc, hprob]
      · have hzw0 : μZ₂.snd.p (z, w) = 0 := le_antisymm (not_lt.mp hzw) (μZ₂.snd.nonneg _)
        rw [← mul_assoc, hprob, hzw0, zero_mul, zero_mul]
    linarith [hmul, hLHS_eq]
  have hsum_w : ∑ w : G, ∑ z : G, μZ₂.snd.p (z, w) *
        ruzsaDist (μZ₂.condFst (z, w)).neg (μZ₂.condFst (z, w)) ≤
      ∑ w : G, μW.snd.p w * (I_mut (μW.condFst w) +
        I_mut ((μW.condFst w).map (fun ab => (ab.1, ab.1 + ab.2))) +
        I_mut ((μW.condFst w).map (fun ab => (ab.2, ab.1 + ab.2)))) := by
    refine Finset.sum_le_sum (fun w _ => ?_)
    by_cases hw : 0 < μW.snd.p w
    · exact hper_w w hw
    · have hw0 : μW.snd.p w = 0 := le_antisymm (not_lt.mp hw) (μW.snd.nonneg w)
      rw [hw0, zero_mul]
      have hz0 : ∀ z : G, μZ₂.snd.p (z, w) = 0 := fun z =>
        le_antisymm ((hprob_le z w).trans hw0.le) (μZ₂.snd.nonneg _)
      simp [hz0]
  have hLHS_pair : ∑ zw : G × G, μZ₂.snd.p zw * ruzsaDist (μZ₂.condFst zw).neg (μZ₂.condFst zw) =
      ∑ w : G, ∑ z : G, μZ₂.snd.p (z, w) * ruzsaDist (μZ₂.condFst (z, w)).neg (μZ₂.condFst (z, w)) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hLHS_pair]
  have hcm1 : ∑ w : G, μW.snd.p w * I_mut (μW.condFst w) =
      I_cmut (Ω.map (fun f => ((Z₁ f, Z₂ f), W f))) := rfl
  have hcm2 : ∑ w : G, μW.snd.p w * I_mut ((μW.condFst w).map (fun ab => (ab.1, ab.1 + ab.2))) =
      I_cmut (Ω.map (fun f => ((Z₁ f, Z₃ f), W f))) := by
    unfold I_cmut
    have hsnd : (Ω.map (fun f => ((Z₁ f, Z₃ f), W f))).snd = μW.snd := by
      rw [hμW_snd, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [hsnd]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    congr 1
    have h1 : (μW.condFst w).map (fun ab => (ab.1, ab.1 + ab.2)) =
        ((Ω.map (fun f => ((Z₁ f, Z₃ f), W f))).condFst w).map (fun ab => (ab.1, -ab.2)) := by
      rw [← Dist.condFst_map_left, ← Dist.condFst_map_left]
      congr 1; dsimp [μW]; rw [Dist.map_comp, Dist.map_comp]
      congr 1; funext f; simp only [Function.comp_apply]
      rw [eq_neg_of_add_eq_zero_left (hsum f)]
    rw [h1]
    exact I_mut_map_equiv _ (Equiv.refl G) (Equiv.neg G)
  have hcm3 : ∑ w : G, μW.snd.p w * I_mut ((μW.condFst w).map (fun ab => (ab.2, ab.1 + ab.2))) =
      I_cmut (Ω.map (fun f => ((Z₂ f, Z₃ f), W f))) := by
    unfold I_cmut
    have hsnd : (Ω.map (fun f => ((Z₂ f, Z₃ f), W f))).snd = μW.snd := by
      rw [hμW_snd, ← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [hsnd]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    congr 1
    have h1 : (μW.condFst w).map (fun ab => (ab.2, ab.1 + ab.2)) =
        ((Ω.map (fun f => ((Z₂ f, Z₃ f), W f))).condFst w).map (fun ab => (ab.1, -ab.2)) := by
      rw [← Dist.condFst_map_left, ← Dist.condFst_map_left]
      congr 1; dsimp [μW]; rw [Dist.map_comp, Dist.map_comp]
      congr 1; funext f; simp only [Function.comp_apply]
      rw [eq_neg_of_add_eq_zero_left (hsum f)]
    rw [h1]
    exact I_mut_map_equiv _ (Equiv.refl G) (Equiv.neg G)
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum_w
  rw [hcm1, hcm2, hcm3] at hsum_w
  exact hsum_w

/-- Double-conditioning chain bound for one-sided admissible penalties:
`τ(Z₂ | Z₃, W) ≤ τ(Z₂ | W) + (1/2) I(Z₂ : Z₃ | W)`. -/
private theorem condPenalty_chain_bound {ω G : Type*} [Fintype ω] [AddCommGroup G] [Fintype G]
    {τ : Dist G → ℝ} (hτ : OneSidedAdmissible τ) (Ω : Dist ω) (Z₂ Z₃ W : ω → G) :
    condPenalty τ (Ω.map (fun f => (Z₂ f, (Z₃ f, W f)))) ≤
      condPenalty τ (Ω.map (fun f => (Z₂ f, W f))) +
        (1 / 2) * I_cmut (Ω.map (fun f => ((Z₂ f, Z₃ f), W f))) := by
  classical
  let μZ₂ : Dist (G × (G × G)) := Ω.map (fun f => (Z₂ f, (Z₃ f, W f)))
  let μ23W : Dist ((G × G) × G) := Ω.map (fun f => ((Z₂ f, Z₃ f), W f))
  let μ2W : Dist (G × G) := Ω.map (fun f => (Z₂ f, W f))
  have hsnd_eq : μ23W.snd = μ2W.snd := by
    rw [← Dist.map_snd_eq_snd, ← Dist.map_snd_eq_snd, Dist.map_comp, Dist.map_comp]; rfl
  have hprob_le : ∀ z w : G, μZ₂.snd.p (z, w) ≤ μ23W.snd.p w := by
    intro z w
    have hmw : μ23W.snd = μZ₂.snd.snd := by
      rw [← Dist.map_snd_eq_snd, ← Dist.map_snd_eq_snd, ← Dist.map_snd_eq_snd,
        Dist.map_comp, Dist.map_comp, Dist.map_comp]; rfl
    rw [hmw, Dist.snd_p]
    exact Finset.single_le_sum (fun z' _ => μZ₂.snd.nonneg (z', w)) (Finset.mem_univ z)
  have hsum : ∑ w : G, μ23W.snd.p w * condPenalty τ (μ23W.condFst w) ≤
      ∑ w : G, μ23W.snd.p w * (τ (μ2W.condFst w) + (1 / 2) * I_mut (μ23W.condFst w)) := by
    refine Finset.sum_le_sum (fun w _ => ?_)
    by_cases hw : 0 < μ23W.snd.p w
    · have hcb := hτ.cond_bound_any (μ23W.condFst w)
      have hfst : (μ23W.condFst w).fst = μ2W.condFst w := by
        rw [← Dist.map_fst_eq_fst, ← Dist.condFst_map_left]
        congr 1; dsimp [μ23W, μ2W]; rw [Dist.map_comp]; rfl
      rw [hfst] at hcb
      exact mul_le_mul_of_nonneg_left hcb hw.le
    · have h0 : μ23W.snd.p w = 0 := le_antisymm (not_lt.mp hw) (μ23W.snd.nonneg w)
      simp [h0]
  have hLHS_cp : ∑ w : G, μ23W.snd.p w * condPenalty τ (μ23W.condFst w) = condPenalty τ μZ₂ := by
    unfold condPenalty
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hprob_of_pos : 0 < μ23W.snd.p w → μ23W.snd.p w * (μ23W.condFst w).snd.p z = μZ₂.snd.p (z, w) := by
      intro hw
      have hs : (μ23W.condFst w).snd = (Ω.map (fun f => (Z₃ f, W f))).condFst w := by
        rw [← Dist.map_snd_eq_snd, ← Dist.condFst_map_left]
        congr 1; dsimp [μ23W]; rw [Dist.map_comp]; rfl
      have hs2 : (Ω.map (fun f => (Z₃ f, W f))).snd = μ23W.snd := by
        rw [← Dist.map_snd_eq_snd, ← Dist.map_snd_eq_snd, Dist.map_comp, Dist.map_comp]; rfl
      have hw' : 0 < (Ω.map (fun f => (Z₃ f, W f))).snd.p w := by rwa [hs2]
      rw [hs, Dist.condFst_p_of_pos hw', hs2, mul_div_cancel₀ _ hw.ne']
      have h1 : μZ₂.snd = Ω.map (fun f => (Z₃ f, W f)) := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      rw [h1]
    by_cases hzw : 0 < μZ₂.snd.p (z, w)
    · have hw : 0 < μ23W.snd.p w := lt_of_lt_of_le hzw (hprob_le z w)
      have hprob := hprob_of_pos hw
      have hz : 0 < (μ23W.condFst w).snd.p z := by
        by_contra hle
        have h0 : (μ23W.condFst w).snd.p z = 0 := le_antisymm (not_lt.mp hle) ((μ23W.condFst w).snd.nonneg z)
        rw [h0, mul_zero] at hprob; linarith
      have hcf : (μ23W.condFst w).condFst z = μZ₂.condFst (z, w) := by
        ext a
        rw [Dist.condFst_p_of_pos hz, Dist.condFst_p_of_pos hw, Dist.condFst_p_of_pos hzw]
        have hp_eq : μ23W.p ((a, z), w) = μZ₂.p (a, (z, w)) := by
          dsimp [μ23W, μZ₂]; simp only [Dist.map_p]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext f; simp [and_assoc]
        rw [hp_eq, ← hprob]
        field_simp [hw.ne', hz.ne']
      rw [hcf, ← mul_assoc, hprob]
    · have hzw0 : μZ₂.snd.p (z, w) = 0 := le_antisymm (not_lt.mp hzw) (μZ₂.snd.nonneg _)
      rw [hzw0, zero_mul, ← mul_assoc]
      by_cases hw : 0 < μ23W.snd.p w
      · rw [hprob_of_pos hw, hzw0, zero_mul]
      · have hw0 : μ23W.snd.p w = 0 := le_antisymm (not_lt.mp hw) (μ23W.snd.nonneg w)
        simp [hw0]
  rw [hLHS_cp] at hsum
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  have hR1 : ∑ w : G, μ23W.snd.p w * τ (μ2W.condFst w) = condPenalty τ μ2W := by
    unfold condPenalty; rw [hsnd_eq]
  have hR2 : ∑ w : G, μ23W.snd.p w * ((1 / 2) * I_mut (μ23W.condFst w)) = (1 / 2) * I_cmut μ23W := by
    unfold I_cmut; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun w _ => by ring)
  rw [hR1, hR2] at hsum
  exact hsum

/-- Balanced dilate law for `p = 2q + 1` i.i.d. copies of `S`. -/
private theorem balanced_dilate_iid_law {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) (S : Dist G) :
    let q := (p - 1) / 2
    let coeff : Fin p → ℤ := fun j => if j.val ≤ q then (j.val : ℤ) else (j.val : ℤ) - (p : ℤ)
    let Q := Dist.pi (fun _ : Fin p => S)
    Q.map (fun v => ∑ j : Fin p, coeff j • v j) = (weightedSum S q).sub (weightedSum S q) := by
  classical
  intro q coeff Q
  have hq1 : 1 ≤ q := by rcases hodd with ⟨m, rfl⟩; omega
  have hp_eq : p = 2 * q + 1 := by rcases hodd with ⟨m, rfl⟩; omega
  have hsp_pos := Dist.pi_map_split (fun j : Fin p => 1 ≤ j.val ∧ j.val ≤ q) (fun _ : Fin p => S)
  let ePos : Fin q ≃ {j : Fin p // 1 ≤ j.val ∧ j.val ≤ q} :=
    { toFun := fun t => ⟨⟨t.val + 1, by omega⟩, by dsimp; omega⟩
      invFun := fun ⟨j, hj⟩ => ⟨j.val - 1, by omega⟩
      left_inv := fun t => by ext; dsimp
      right_inv := fun ⟨j, hj⟩ => by ext; dsimp; omega }
  let eNeg : Fin q ≃ {j : Fin p // q < j.val} :=
    { toFun := fun t => ⟨⟨p - (t.val + 1), by omega⟩, by dsimp; omega⟩
      invFun := fun ⟨j, hj⟩ => ⟨p - 1 - j.val, by omega⟩
      left_inv := fun t => by ext; dsimp; omega
      right_inv := fun ⟨j, hj⟩ => by ext; dsimp; omega }
  have hsum_split : ∀ v : Fin p → G,
      ∑ j : Fin p, coeff j • v j =
        (∑ t : Fin q, (t.val + 1) • v (ePos t).1) -
          (∑ t : Fin q, (t.val + 1) • v (eNeg t).1) := by
    intro v
    have h1 : ∑ j : Fin p, coeff j • v j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin p => 1 ≤ j.val ∧ j.val ≤ q), coeff j • v j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin p => q < j.val), coeff j • v j) := by
      have hmem0 : (⟨0, by omega⟩ : Fin p) ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ hmem0]
      have h0 : coeff ⟨0, by omega⟩ • v ⟨0, by omega⟩ = 0 := by dsimp [coeff]; simp
      rw [h0, zero_add]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.erase ⟨0, by omega⟩)
        (p := fun j : Fin p => j.val ≤ q)]
      congr 1
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
          ne_eq, Fin.ext_iff]
        omega
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
          ne_eq, Fin.ext_iff, not_le]
        omega
    rw [h1, sub_eq_add_neg]
    congr 1
    · rw [sum_filter_eq_sum_subtype (fun j : Fin p => 1 ≤ j.val ∧ j.val ≤ q) (fun j => coeff j • v j)]
      rw [← Equiv.sum_comp ePos (fun j : {j : Fin p // 1 ≤ j.val ∧ j.val ≤ q} => coeff j.1 • v j.1)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [coeff, ePos, Equiv.coe_fn_mk]
      have hle : t.val + 1 ≤ q := by omega
      rw [if_pos hle, natCast_zsmul]
    · rw [← Finset.sum_neg_distrib]
      rw [sum_filter_eq_sum_subtype (fun j : Fin p => q < j.val) (fun j => coeff j • v j)]
      rw [← Equiv.sum_comp eNeg (fun j : {j : Fin p // q < j.val} => coeff j.1 • v j.1)]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      simp only [coeff, eNeg, Equiv.coe_fn_mk]
      have hgt : ¬ (p - (t.val + 1)) ≤ q := by omega
      rw [if_neg hgt]
      have hneg_eq : ((p - (t.val + 1) : ℕ) : ℤ) - (p : ℤ) = -(((t.val + 1 : ℕ) : ℤ)) := by
        have hle : t.val + 1 ≤ p := by omega
        rw [Nat.cast_sub hle]; ring
      rw [hneg_eq, neg_zsmul, natCast_zsmul]
  have hT_map : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (e : Fin q ≃ ι),
      (Dist.pi (fun _ : ι => S)).map (fun g => ∑ t : Fin q, (t.val + 1) • g (e t)) =
        weightedSum S q := by
    intro ι _ _ e
    have hre : (Dist.pi (fun _ : ι => S)).map (fun g t => g (e t)) =
        Dist.pi (fun _ : Fin q => S) := Dist.pi_map_equiv e (fun _ => S)
    calc (Dist.pi (fun _ : ι => S)).map (fun g => ∑ t : Fin q, (t.val + 1) • g (e t))
        = ((Dist.pi (fun _ : ι => S)).map (fun g t => g (e t))).map
            (fun g => ∑ t : Fin q, (t.val + 1) • g t) := by rw [Dist.map_comp]; rfl
      _ = ((Dist.pi (fun _ : Fin q => S)).map (fun g t => (t.val + 1) • g t)).map (fun h => ∑ t, h t) := by
          rw [hre, Dist.map_comp]; rfl
      _ = weightedSum S q := by
          rw [pi_map_coord (fun _ : Fin q => S) (fun t x => (t.val + 1) • x)]; rfl
  have hNeg_sub : (Dist.pi (fun _ : {j : Fin p // ¬ (1 ≤ j.val ∧ j.val ≤ q)} => S)).map
        (fun g => ∑ t : Fin q, (t.val + 1) • g ⟨(eNeg t).1, by have := (eNeg t).2; omega⟩) =
      weightedSum S q := by
    let P2 : {j : Fin p // ¬ (1 ≤ j.val ∧ j.val ≤ q)} → Prop := fun j => q < j.1.val
    have hsp2 := Dist.pi_map_split P2 (fun _ : {j : Fin p // ¬ (1 ≤ j.val ∧ j.val ≤ q)} => S)
    let eNeg' : Fin q ≃ {j : {j : Fin p // ¬ (1 ≤ j.val ∧ j.val ≤ q)} // P2 j} :=
      { toFun := fun t => ⟨⟨(eNeg t).1, by have := (eNeg t).2; omega⟩, (eNeg t).2⟩
        invFun := fun ⟨⟨j, _⟩, hj⟩ => eNeg.symm ⟨j, hj⟩
        left_inv := fun t => by
          show eNeg.symm ⟨(eNeg t).1, (eNeg t).2⟩ = t
          exact eNeg.symm_apply_apply t
        right_inv := fun ⟨⟨j, hnot⟩, hj⟩ => by
          apply Subtype.ext; apply Subtype.ext
          show (eNeg (eNeg.symm ⟨j, hj⟩)).1 = j
          exact congrArg Subtype.val (eNeg.apply_symm_apply ⟨j, hj⟩) }
    calc (Dist.pi (fun _ : {j : Fin p // ¬ (1 ≤ j.val ∧ j.val ≤ q)} => S)).map
          (fun g => ∑ t : Fin q, (t.val + 1) • g ⟨(eNeg t).1, by have := (eNeg t).2; omega⟩)
        = (((Dist.pi (fun _ => S)).map
            (fun g => (fun j : {j // P2 j} => g j.1, fun j : {j // ¬ P2 j} => g j.1))).map Prod.fst).map
            (fun g => ∑ t : Fin q, (t.val + 1) • g (eNeg' t)) := by
          rw [Dist.map_comp, Dist.map_comp]; rfl
      _ = weightedSum S q := by
          rw [hsp2, Dist.map_fst_eq_fst, Dist.prod_fst, hT_map eNeg']
  calc Q.map (fun v => ∑ j : Fin p, coeff j • v j)
      = (Q.map (fun v => (fun j : {j : Fin p // 1 ≤ j.val ∧ j.val ≤ q} => v j.1,
          fun j : {j : Fin p // ¬ (1 ≤ j.val ∧ j.val ≤ q)} => v j.1))).map
          (fun pq => (∑ t : Fin q, (t.val + 1) • pq.1 (ePos t)) -
            (∑ t : Fin q, (t.val + 1) • pq.2 ⟨(eNeg t).1, by have := (eNeg t).2; omega⟩)) := by
        rw [Dist.map_comp]; congr 1; funext v; exact hsum_split v
    _ = (((Dist.pi (fun _ : {j : Fin p // 1 ≤ j.val ∧ j.val ≤ q} => S)).map
            (fun g => ∑ t : Fin q, (t.val + 1) • g (ePos t))).prod
          ((Dist.pi (fun _ : {j : Fin p // ¬ (1 ≤ j.val ∧ j.val ≤ q)} => S)).map
            (fun g => ∑ t : Fin q, (t.val + 1) • g ⟨(eNeg t).1, by have := (eNeg t).2; omega⟩))).map
          (fun ab => ab.1 - ab.2) := by
        rw [hsp_pos, ← Dist.prod_map, Dist.map_comp]; rfl
    _ = (weightedSum S q).sub (weightedSum S q) := by
        rw [hT_map ePos, hNeg_sub]; rfl

/-- Mutual information bound `I(Z₂ : W) ≤ Δ` for `p = 2q + 1` i.i.d. copies of `S`. -/
private theorem balanced_dilate_iid_I_mut {G : Type*} [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp3 : 3 ≤ p) (S : Dist G) :
    let q := (p - 1) / 2
    let coeff : Fin p → ℤ := fun j => if j.val ≤ q then (j.val : ℤ) else (j.val : ℤ) - (p : ℤ)
    let Q := Dist.pi (fun _ : Fin p => S)
    I_mut (Q.map (fun v => (∑ j : Fin p, coeff j • v j, ∑ j : Fin p, v j))) ≤
      multiDist (fun _ : Fin p => S) := by
  classical
  intro q coeff Q
  let j0 : Fin p := ⟨0, by omega⟩
  have hcoeff0 : coeff j0 = 0 := by dsimp [coeff, j0]
  have hI_swap : I_mut (Q.map (fun v => (∑ j : Fin p, coeff j • v j, ∑ j : Fin p, v j))) =
      H (Dist.sumPi (fun _ : Fin p => S)) -
        H_cond (Q.map (fun v => (∑ j : Fin p, v j, ∑ j : Fin p, coeff j • v j))) := by
    rw [← I_mut_comm, I_mut_eq_sub_cond]
    have hsw : (Q.map (fun v => (∑ j : Fin p, coeff j • v j, ∑ j : Fin p, v j))).swap =
        Q.map (fun v => (∑ j : Fin p, v j, ∑ j : Fin p, coeff j • v j)) := by
      rw [← Dist.map_swap_eq_swap, Dist.map_comp]; rfl
    have hfst : (Q.map (fun v => (∑ j : Fin p, v j, ∑ j : Fin p, coeff j • v j))).fst =
        Dist.sumPi (fun _ : Fin p => S) := by
      rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
    rw [hsw, hfst]
  have hcond_le : H_cond (Q.map (fun v => (∑ j : Fin p, v j, fun j : {j : Fin p // ¬ j = j0} => v j.1))) ≤
      H_cond (Q.map (fun v => (∑ j : Fin p, v j, ∑ j : Fin p, coeff j • v j))) :=
    H_cond_le_of_factor_on_supp
      ⟨fun g => ∑ j : {j : Fin p // ¬ j = j0}, coeff j.1 • g j, fun v _ => by
        have hmem0 : j0 ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
        rw [← Finset.add_sum_erase _ _ hmem0, hcoeff0, zero_zsmul, zero_add]
        exact (sum_erase_eq_sum_subtype j0 (fun j => coeff j • v j)).symm⟩
  have hcond_eq : H_cond (Q.map (fun v => (∑ j : Fin p, v j, fun j : {j : Fin p // ¬ j = j0} => v j.1))) = H S := by
    rw [H_cond_eq_sub]
    have hsnd : (Q.map (fun v => (∑ j : Fin p, v j, fun j : {j : Fin p // ¬ j = j0} => v j.1))).snd =
        Q.map (fun v (j : {j : Fin p // ¬ j = j0}) => v j.1) := by
      rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
    rw [hsnd]
    have hdet : H (Q.map (fun v => (∑ j : Fin p, v j, fun j : {j : Fin p // ¬ j = j0} => v j.1))) =
        H (Q.map (fun v => (v j0, fun j : {j : Fin p // ¬ j = j0} => v j.1))) :=
      H_map_eq_of_determine_on_supp
        ⟨fun r => (r.1 - ∑ j : {j : Fin p // ¬ j = j0}, r.2 j, r.2), fun v _ =>
          Prod.ext (by
            have hmem0 : j0 ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
            have hsp : ∑ j : Fin p, v j = v j0 + ∑ j : {j : Fin p // ¬ j = j0}, v j.1 := by
              rw [← Finset.add_sum_erase _ _ hmem0, sum_erase_eq_sum_subtype j0 v]
            exact sub_eq_of_eq_add hsp) rfl⟩
        ⟨fun r => (r.1 + ∑ j : {j : Fin p // ¬ j = j0}, r.2 j, r.2), fun v _ =>
          Prod.ext (by
            have hmem0 : j0 ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ _
            rw [← Finset.add_sum_erase _ _ hmem0, sum_erase_eq_sum_subtype j0 v]) rfl⟩
    rw [hdet]
    have hsp := Dist.pi_map_split (fun j : Fin p => j = j0) (fun _ : Fin p => S)
    have hunit : (Dist.pi (fun _ : {j : Fin p // j = j0} => S)).map (fun f => f ⟨j0, rfl⟩) = S :=
      pi_map_eval (fun _ : {j : Fin p // j = j0} => S) ⟨j0, rfl⟩
    have hprod_eq : Q.map (fun v => (v j0, fun j : {j : Fin p // ¬ j = j0} => v j.1)) =
        S.prod (Dist.pi (fun _ : {j : Fin p // ¬ j = j0} => S)) := by
      let A := Dist.pi (fun _ : {j : Fin p // j = j0} => S)
      let B := Dist.pi (fun _ : {j : Fin p // ¬ j = j0} => S)
      calc Q.map (fun v => (v j0, fun j : {j : Fin p // ¬ j = j0} => v j.1))
          = (Q.map (fun v => (fun j : {j : Fin p // j = j0} => v j.1,
              fun j : {j : Fin p // ¬ j = j0} => v j.1))).map
              (fun pq => (pq.1 ⟨j0, rfl⟩, id pq.2)) := by rw [Dist.map_comp]; rfl
        _ = (A.prod B).map (fun pq => (pq.1 ⟨j0, rfl⟩, id pq.2)) := by
            congr 1; convert hsp
        _ = (A.map (fun f => f ⟨j0, rfl⟩)).prod (B.map id) :=
            Dist.prod_map A B (fun f => f ⟨j0, rfl⟩) id
        _ = S.prod B := by rw [hunit, Dist.map_id]
    have h2 : Q.map (fun v (j : {j : Fin p // ¬ j = j0}) => v j.1) =
        Dist.pi (fun _ : {j : Fin p // ¬ j = j0} => S) := by
      have : Q.map (fun v (j : {j : Fin p // ¬ j = j0}) => v j.1) =
          (Q.map (fun v => (v j0, fun j : {j : Fin p // ¬ j = j0} => v j.1))).snd := by
        rw [← Dist.map_snd_eq_snd, Dist.map_comp]; rfl
      rw [this, hprod_eq, Dist.prod_snd]
    rw [hprod_eq, h2, H_prod]
    ring
  rw [hI_swap, multiDist_const (by omega)]
  linarith [hcond_le, hcond_eq]

/-- Pure real-algebra `Δ`-cancellation contradiction for Theorem 2 at `η = oddTorsionEta p`. -/
private theorem odd_torsion_delta_cancel {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p)
    {k Δ I₁ I₂ I₃ hZ2 hI2W : ℝ} (hk_pos : 0 < k)
    (hI1a : I₁ ≤ (p : ℝ) * oddTorsionEta p * k)
    (hI1b : I₁ ≤ (1 + (p : ℝ) * oddTorsionEta p / 2) * k - Δ)
    (hI2a : I₂ ≤ (p : ℝ) * oddTorsionEta p * k)
    (hI3a : I₃ ≤ (p : ℝ) * oddTorsionEta p * k)
    (hHZ2 : hZ2 ≤ (3 * (p : ℝ) - 7 + 2 * (oddTorsionL p : ℝ)) * Δ)
    (hR4 : hI2W ≤ Δ)
    (hcomb : k ≤ ((p : ℝ) - 1) * (I₁ + I₂ + I₃) +
      oddTorsionEta p * (((p : ℝ) / 2) * (k + hZ2 + hI2W + I₂))) : False := by
  let L := oddTorsionL p
  let η := oddTorsionEta p
  have hη_pos : 0 < η := oddTorsionEta_pos hp3
  let lam : ℝ := (p : ℝ) * η / 2 * (3 * (p : ℝ) - 6 + 2 * (L : ℝ))
  have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hL_nn : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg _
  have hL_ub : 2 * (L : ℝ) ≤ (p : ℝ) - 3 := by
    have h := oddTorsionL_bound hp3 hodd
    have hc : ((2 * oddTorsionL p : ℕ) : ℝ) ≤ ((p - 3 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hp3] at hc; push_cast at hc; linarith
  have hη_inv : η⁻¹ = (9 / 2 : ℝ) * (p : ℝ) ^ 2 - (11 / 2 : ℝ) * (p : ℝ) + (p : ℝ) * (L : ℝ) := by
    dsimp [η, oddTorsionEta]; exact inv_inv _
  have hlam_pos : 0 < lam := by
    dsimp [lam]; exact mul_pos (by positivity) (by linarith)
  have hlam_lt : lam < (p : ℝ) - 1 := by
    have hhalf : lam < 1 / 2 := by
      dsimp [lam]
      have hnum : (p : ℝ) * (3 * (p : ℝ) - 6 + 2 * (L : ℝ)) < η⁻¹ := by rw [hη_inv]; nlinarith
      have hmul := mul_lt_mul_of_pos_left hnum hη_pos
      rw [mul_inv_cancel₀ hη_pos.ne'] at hmul; linarith
    linarith
  have hmain : k ≤ ((p : ℝ) * η / 2) * k + lam * Δ +
      ((p : ℝ) - 1) * I₁ + ((p : ℝ) - 1 + (p : ℝ) * η / 2) * I₂ + ((p : ℝ) - 1) * I₃ := by
    have h2 : hZ2 + hI2W ≤ (3 * (p : ℝ) - 6 + 2 * (L : ℝ)) * Δ := by linarith
    have h3 : η * ((p : ℝ) / 2) * (hZ2 + hI2W) ≤ lam * Δ := by
      have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η * ((p : ℝ) / 2))
      dsimp [lam]; linarith
    have hexp : ((p : ℝ) - 1) * (I₁ + I₂ + I₃) + η * (((p : ℝ) / 2) * (k + hZ2 + hI2W + I₂)) =
        ((p : ℝ) * η / 2) * k + η * ((p : ℝ) / 2) * (hZ2 + hI2W) +
          ((p : ℝ) - 1) * I₁ + ((p : ℝ) - 1 + (p : ℝ) * η / 2) * I₂ + ((p : ℝ) - 1) * I₃ := by ring
    linarith
  have hsub_cancel : k ≤
      (((p : ℝ) * η / 2) + lam * (1 + (p : ℝ) * η / 2) +
        (3 * ((p : ℝ) - 1) - lam + (p : ℝ) * η / 2) * ((p : ℝ) * η)) * k := by
    have h1 : lam * I₁ ≤ lam * ((1 + (p : ℝ) * η / 2) * k - Δ) :=
      mul_le_mul_of_nonneg_left hI1b hlam_pos.le
    have h2 : ((p : ℝ) - 1 - lam) * I₁ ≤ ((p : ℝ) - 1 - lam) * ((p : ℝ) * η * k) :=
      mul_le_mul_of_nonneg_left hI1a (by linarith)
    have h3 : ((p : ℝ) - 1 + (p : ℝ) * η / 2) * I₂ ≤
        ((p : ℝ) - 1 + (p : ℝ) * η / 2) * ((p : ℝ) * η * k) := by
      have hnn : 0 ≤ (p : ℝ) * η / 2 := by positivity
      exact mul_le_mul_of_nonneg_left hI2a (by linarith)
    have h4 : ((p : ℝ) - 1) * I₃ ≤ ((p : ℝ) - 1) * ((p : ℝ) * η * k) :=
      mul_le_mul_of_nonneg_left hI3a (by linarith)
    linarith
  have hcoeff_id :
      ((p : ℝ) * η / 2) + lam * (1 + (p : ℝ) * η / 2) +
        (3 * ((p : ℝ) - 1) - lam + (p : ℝ) * η / 2) * ((p : ℝ) * η) =
      ((9 / 2 : ℝ) * (p : ℝ) ^ 2 - (11 / 2 : ℝ) * (p : ℝ) + (p : ℝ) * (L : ℝ)) * η +
        (1 / 4 : ℝ) * (p : ℝ) ^ 2 * (8 - 3 * (p : ℝ) - 2 * (L : ℝ)) * η ^ 2 := by
    dsimp [lam]; ring
  rw [hcoeff_id, ← hη_inv, inv_mul_cancel₀ hη_pos.ne'] at hsub_cancel
  have hquad_neg : (1 / 4 : ℝ) * (p : ℝ) ^ 2 * (8 - 3 * (p : ℝ) - 2 * (L : ℝ)) * η ^ 2 < 0 := by
    have h1 : 0 < (1 / 4 : ℝ) * (p : ℝ) ^ 2 * η ^ 2 := by positivity
    have h2 : 8 - 3 * (p : ℝ) - 2 * (L : ℝ) < 0 := by linarith
    nlinarith
  nlinarith

/-! ### Theorem 2: O(p^2) Multidistance, Diagonal, Sum-Doubling, and Covering Theorems -/

/-- **Theorem 2 (Multidistance Penalty Form, eq. (1.2), 100% unconditional)**:
For every odd `p ≥ 3`, finite abelian group `G` of torsion `p`, one-sided admissible penalty `τ`,
and `p`-tuple `X₀ : Fin p → Dist G`, there exists a subgroup `Hsub ≤ G` with
`p * τ(U_Hsub) ≤ ∑_r τ(X₀ r) + (1 / η_p) * D[X₀]`. -/
theorem theorem_2_odd_torsion_multi.{u} {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p)
    {G : Type u} [AddCommGroup G] [Fintype G] (htor : HasTorsion p G)
    {τ : Dist G → ℝ} (hτ : OneSidedAdmissible τ) (X₀ : Fin p → Dist G) :
    ∃ Hsub : AddSubgroup G,
      (p : ℝ) * τ (Dist.uniformSubgroup Hsub) ≤
        (∑ r : Fin p, τ (X₀ r)) + (oddTorsionEta p)⁻¹ * multiDist X₀ := by
  classical
  have : NeZero p := ⟨by omega⟩
  let q := (p - 1) / 2
  have hq1 : 1 ≤ q := by rcases hodd with ⟨m, rfl⟩; omega
  have hp_eq : p = 2 * q + 1 := by rcases hodd with ⟨m, rfl⟩; omega
  let L := oddTorsionL p
  let η := oddTorsionEta p
  have hη_pos : 0 < η := oddTorsionEta_pos hp3
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨X, hmin⟩ := exists_min_phi (p := p) η hη_pos.le hτ
  let k := multiDist X
  have hk_nn : 0 ≤ k := multiDist_nonneg (by omega) X
  have hk_zero : k = 0 := by
    by_contra hk_ne
    have hk_pos : 0 < k := lt_of_le_of_ne hk_nn (Ne.symm hk_ne)
    -- Latin-square array indexed by ZMod p × ZMod p
    let eFin : Fin p ≃ ZMod p :=
      { toFun := fun i => (i.val : ZMod p)
        invFun := fun a => ⟨a.val, ZMod.val_lt a⟩
        left_inv := fun i => by ext; exact ZMod.val_natCast_of_lt i.isLt
        right_inv := fun a => ZMod.natCast_zmod_val a }
    let Xz : ZMod p → Dist G := fun a => X (eFin.symm a)
    let Ω : Dist (ZMod p × ZMod p → G) := Dist.pi (fun ab => Xz (ab.1 - ab.2))
    let inv2 : ZMod p := -(q : ZMod p)
    have h2inv : (2 : ZMod p) * inv2 = 1 := by
      have hcast : ((2 * q + 1 : ℕ) : ZMod p) = 0 := by rw [← hp_eq]; exact ZMod.natCast_self p
      push_cast at hcast; dsimp [inv2]; linear_combination -hcast
    have hinv2 : inv2 * (2 : ZMod p) = 1 := by rw [mul_comm]; exact h2inv
    let P_vec : (ZMod p × ZMod p → G) → (Fin p → G) := fun f i => ∑ j : ZMod p, f (eFin i, j)
    let Q_vec : (ZMod p × ZMod p → G) → (Fin p → G) := fun f j => ∑ i : ZMod p, f (i, eFin j)
    let R_vec : (ZMod p × ZMod p → G) → (Fin p → G) := fun f r => ∑ j : ZMod p, f (-eFin r - j, j)
    let W_val : (ZMod p × ZMod p → G) → G := fun f => ∑ ab : ZMod p × ZMod p, f ab
    let I₁ := I_cmut (Ω.map (fun f => ((P_vec f, Q_vec f), W_val f)))
    let I₂ := I_cmut (Ω.map (fun f => ((R_vec f, Q_vec f), W_val f)))
    let I₃ := I_cmut (Ω.map (fun f => ((P_vec f, R_vec f), W_val f)))
    let S := Dist.sumPi X
    let Δ := multiDist (fun _ : Fin p => S)
    -- Step 1: Dual bounds in all 3 orientations via claim1_of_latin
    have hI1 : I₁ ≤ (p : ℝ) * η * k ∧ I₁ ≤ (1 + (p : ℝ) * η / 2) * k - Δ := by
      let M₁ : Fin p → Fin p → Dist G := fun i j => Xz (eFin i - eFin j)
      have hrow : ∀ i : Fin p, ∃ e : Fin p ≃ Fin p, ∀ j : Fin p, M₁ i j = X (e j) := fun i =>
        ⟨{ toFun := fun j => eFin.symm (eFin i - eFin j)
           invFun := fun r => eFin.symm (eFin i - eFin r)
           left_inv := fun j => by simp
           right_inv := fun r => by simp }, fun _ => rfl⟩
      have hcol : ∀ j : Fin p, ∃ e : Fin p ≃ Fin p, ∀ i : Fin p, M₁ i j = X (e i) := fun j =>
        ⟨{ toFun := fun i => eFin.symm (eFin i - eFin j)
           invFun := fun r => eFin.symm (eFin r + eFin j)
           left_inv := fun i => by simp
           right_inv := fun r => by simp }, fun _ => rfl⟩
      have hcl := claim1_of_latin (by omega) hη_pos.le hτ hmin M₁ hrow hcol
      let σ₁ : (Fin p × Fin p) ≃ (ZMod p × ZMod p) := eFin.prodCongr eFin
      have hpi₁ : Ω.map (fun f ab => f (σ₁ ab)) = Dist.pi (fun ab : Fin p × Fin p => M₁ ab.1 ab.2) :=
        Dist.pi_map_equiv σ₁ (fun ab => Xz (ab.1 - ab.2))
      have heq₁ : (Dist.pi (fun ab : Fin p × Fin p => M₁ ab.1 ab.2)).map
            (fun g => ((matRowSum g, matColSum g), matTotSum g)) =
          Ω.map (fun f => ((P_vec f, Q_vec f), W_val f)) := by
        rw [← hpi₁, Dist.map_comp]
        congr 1; funext f
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext i; exact Equiv.sum_comp eFin (fun j => f (eFin i, j))
        · funext j; exact Equiv.sum_comp eFin (fun i => f (i, eFin j))
        · exact Equiv.sum_comp σ₁ f
      simpa [I₁, heq₁] using hcl
    have hI2 : I₂ ≤ (p : ℝ) * η * k ∧ I₂ ≤ (1 + (p : ℝ) * η / 2) * k - Δ := by
      let M₂ : Fin p → Fin p → Dist G := fun i j => Xz (-eFin i - 2 * eFin j)
      have hrow : ∀ i : Fin p, ∃ e : Fin p ≃ Fin p, ∀ j : Fin p, M₂ i j = X (e j) := fun i =>
        ⟨{ toFun := fun j => eFin.symm (-eFin i - 2 * eFin j)
           invFun := fun r => eFin.symm (inv2 * (-eFin i - eFin r))
           left_inv := fun j => by
             apply eFin.injective; simp only [Equiv.apply_symm_apply]
             calc inv2 * (-eFin i - (-eFin i - 2 * eFin j)) = (inv2 * 2) * eFin j := by ring
               _ = eFin j := by rw [hinv2, one_mul]
           right_inv := fun r => by
             apply eFin.injective; simp only [Equiv.apply_symm_apply]
             calc -eFin i - 2 * (inv2 * (-eFin i - eFin r))
                 = -eFin i - (2 * inv2) * (-eFin i - eFin r) := by ring
               _ = eFin r := by rw [h2inv, one_mul]; ring }, fun _ => rfl⟩
      have hcol : ∀ j : Fin p, ∃ e : Fin p ≃ Fin p, ∀ i : Fin p, M₂ i j = X (e i) := fun j =>
        ⟨{ toFun := fun i => eFin.symm (-eFin i - 2 * eFin j)
           invFun := fun r => eFin.symm (-eFin r - 2 * eFin j)
           left_inv := fun i => by apply eFin.injective; simp
           right_inv := fun r => by apply eFin.injective; simp }, fun _ => rfl⟩
      have hcl := claim1_of_latin (by omega) hη_pos.le hτ hmin M₂ hrow hcol
      let σ₂ : (Fin p × Fin p) ≃ (ZMod p × ZMod p) :=
        { toFun := fun p => (-eFin p.1 - eFin p.2, eFin p.2)
          invFun := fun ab => (eFin.symm (-ab.1 - ab.2), eFin.symm ab.2)
          left_inv := fun ⟨i, j⟩ => by ext <;> simp
          right_inv := fun ⟨a, b⟩ => by ext <;> simp }
      have hpi₂ : Ω.map (fun f p => f (σ₂ p)) = Dist.pi (fun ab : Fin p × Fin p => M₂ ab.1 ab.2) := by
        have h := Dist.pi_map_equiv σ₂ (fun ab => Xz (ab.1 - ab.2))
        convert h using 2; funext ⟨i, j⟩; dsimp [M₂, σ₂]; congr 1; ring
      have heq₂ : (Dist.pi (fun ab : Fin p × Fin p => M₂ ab.1 ab.2)).map
            (fun g => ((matRowSum g, matColSum g), matTotSum g)) =
          Ω.map (fun f => ((R_vec f, Q_vec f), W_val f)) := by
        rw [← hpi₂, Dist.map_comp]
        congr 1; funext f
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext i; exact Equiv.sum_comp eFin (fun j => f (-eFin i - j, j))
        · funext j
          let ej : Fin p ≃ ZMod p :=
            { toFun := fun i => -eFin i - eFin j
              invFun := fun a => eFin.symm (-a - eFin j)
              left_inv := fun i => by apply eFin.injective; simp
              right_inv := fun a => by simp }
          exact Equiv.sum_comp ej (fun a => f (a, eFin j))
        · exact Equiv.sum_comp σ₂ f
      simpa [I₂, heq₂] using hcl
    have hI3 : I₃ ≤ (p : ℝ) * η * k ∧ I₃ ≤ (1 + (p : ℝ) * η / 2) * k - Δ := by
      let M₃ : Fin p → Fin p → Dist G := fun i j => Xz (2 * eFin i + eFin j)
      have hrow : ∀ i : Fin p, ∃ e : Fin p ≃ Fin p, ∀ j : Fin p, M₃ i j = X (e j) := fun i =>
        ⟨{ toFun := fun j => eFin.symm (2 * eFin i + eFin j)
           invFun := fun r => eFin.symm (eFin r - 2 * eFin i)
           left_inv := fun j => by apply eFin.injective; simp
           right_inv := fun r => by apply eFin.injective; simp }, fun _ => rfl⟩
      have hcol : ∀ j : Fin p, ∃ e : Fin p ≃ Fin p, ∀ i : Fin p, M₃ i j = X (e i) := fun j =>
        ⟨{ toFun := fun i => eFin.symm (2 * eFin i + eFin j)
           invFun := fun r => eFin.symm (inv2 * (eFin r - eFin j))
           left_inv := fun i => by
             apply eFin.injective; simp only [Equiv.apply_symm_apply]
             calc inv2 * (2 * eFin i + eFin j - eFin j) = (inv2 * 2) * eFin i := by ring
               _ = eFin i := by rw [hinv2, one_mul]
           right_inv := fun r => by
             apply eFin.injective; simp only [Equiv.apply_symm_apply]
             calc 2 * (inv2 * (eFin r - eFin j)) + eFin j
                 = (2 * inv2) * (eFin r - eFin j) + eFin j := by ring
               _ = eFin r := by rw [h2inv, one_mul]; ring }, fun _ => rfl⟩
      have hcl := claim1_of_latin (by omega) hη_pos.le hτ hmin M₃ hrow hcol
      let σ₃ : (Fin p × Fin p) ≃ (ZMod p × ZMod p) :=
        { toFun := fun p => (eFin p.1, -eFin p.1 - eFin p.2)
          invFun := fun ab => (eFin.symm ab.1, eFin.symm (-ab.1 - ab.2))
          left_inv := fun ⟨i, j⟩ => by ext <;> simp
          right_inv := fun ⟨a, b⟩ => by ext <;> simp }
      have hpi₃ : Ω.map (fun f p => f (σ₃ p)) = Dist.pi (fun ab : Fin p × Fin p => M₃ ab.1 ab.2) := by
        have h := Dist.pi_map_equiv σ₃ (fun ab => Xz (ab.1 - ab.2))
        convert h using 2; funext ⟨i, j⟩; dsimp [M₃, σ₃]; congr 1; ring
      have heq₃ : (Dist.pi (fun ab : Fin p × Fin p => M₃ ab.1 ab.2)).map
            (fun g => ((matRowSum g, matColSum g), matTotSum g)) =
          Ω.map (fun f => ((P_vec f, R_vec f), W_val f)) := by
        rw [← hpi₃, Dist.map_comp]
        congr 1; funext f
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · funext i
          let ei : Fin p ≃ ZMod p :=
            { toFun := fun j => -eFin i - eFin j
              invFun := fun b => eFin.symm (-eFin i - b)
              left_inv := fun j => by apply eFin.injective; simp
              right_inv := fun b => by simp }
          exact Equiv.sum_comp ei (fun b => f (eFin i, b))
        · funext j
          let ej : Fin p ≃ ZMod p :=
            { toFun := fun i => -eFin i - eFin j
              invFun := fun b => eFin.symm (-b - eFin j)
              left_inv := fun i => by apply eFin.injective; simp
              right_inv := fun b => by simp }
          calc ∑ i : Fin p, f (eFin i, -eFin i - eFin j)
              = ∑ i : Fin p, f (-eFin j - ej i, ej i) := by
                refine Finset.sum_congr rfl (fun i _ => ?_); dsimp [ej]; congr 2; ring
            _ = ∑ b : ZMod p, f (-eFin j - b, b) := Equiv.sum_comp ej (fun b => f (-eFin j - b, b))
        · exact Equiv.sum_comp σ₃ f
      simpa [I₃, heq₃] using hcl
    -- Step 2: Balanced dilates Z₁, Z₂, Z₃ with Z₁ + Z₂ + Z₃ = 0
    let bal : ZMod p → ℤ := fun a => if a.val ≤ q then (a.val : ℤ) else (a.val : ℤ) - (p : ℤ)
    have hbal_cast : ∀ a : ZMod p, (bal a : ZMod p) = a := fun a => by
      dsimp [bal]; split_ifs <;> simp
    have htor_zsmul : ∀ (z : ℤ) (g : G), (z : ZMod p) = 0 → z • g = 0 := by
      intro z g hz
      have hdvd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hz
      rcases hdvd with ⟨c, rfl⟩
      rw [mul_comm, mul_zsmul, natCast_zsmul, htor g, smul_zero]
    let lin : (Fin p → G) → G := fun v => ∑ i : Fin p, bal (eFin i) • v i
    let Z₁ : (ZMod p × ZMod p → G) → G := fun f => lin (P_vec f)
    let Z₂ : (ZMod p × ZMod p → G) → G := fun f => lin (Q_vec f)
    let Z₃ : (ZMod p × ZMod p → G) → G := fun f => lin (R_vec f)
    have hZ_sum_zero : ∀ f : ZMod p × ZMod p → G, Z₁ f + Z₂ f + Z₃ f = 0 := by
      intro f
      have h1 : Z₁ f = ∑ ab : ZMod p × ZMod p, bal ab.1 • f ab := by
        dsimp [Z₁, lin, P_vec]
        rw [Equiv.sum_comp eFin (fun a => bal a • ∑ b : ZMod p, f (a, b))]
        simp_rw [Finset.smul_sum]; rw [Fintype.sum_prod_type]
      have h2 : Z₂ f = ∑ ab : ZMod p × ZMod p, bal ab.2 • f ab := by
        dsimp [Z₂, lin, Q_vec]
        rw [Equiv.sum_comp eFin (fun b => bal b • ∑ a : ZMod p, f (a, b))]
        simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm, Fintype.sum_prod_type]
      have h3 : Z₃ f = ∑ ab : ZMod p × ZMod p, bal (-ab.1 - ab.2) • f ab := by
        dsimp [Z₃, lin, R_vec]
        rw [Equiv.sum_comp eFin (fun r => bal r • ∑ b : ZMod p, f (-r - b, b))]
        simp_rw [Finset.smul_sum]
        let e : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
          { toFun := fun rb => (-rb.1 - rb.2, rb.2)
            invFun := fun ab => (-ab.1 - ab.2, ab.2)
            left_inv := fun ⟨r, b⟩ => by ext <;> simp
            right_inv := fun ⟨a, b⟩ => by ext <;> simp }
        calc ∑ r : ZMod p, ∑ b : ZMod p, bal r • f (-r - b, b)
            = ∑ rb : ZMod p × ZMod p, bal rb.1 • f (-rb.1 - rb.2, rb.2) :=
              (Fintype.sum_prod_type (fun rb : ZMod p × ZMod p => bal rb.1 • f (-rb.1 - rb.2, rb.2))).symm
          _ = ∑ rb : ZMod p × ZMod p, bal (-(e rb).1 - (e rb).2) • f (e rb) := by
              refine Finset.sum_congr rfl (fun ⟨r, b⟩ _ => ?_); dsimp [e]; congr 2; ring
          _ = ∑ ab : ZMod p × ZMod p, bal (-ab.1 - ab.2) • f ab :=
              Equiv.sum_comp e (fun ab : ZMod p × ZMod p => bal (-ab.1 - ab.2) • f ab)
      rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero (fun ab _ => ?_)
      rw [← add_zsmul, ← add_zsmul]
      refine htor_zsmul _ _ ?_
      push_cast; rw [hbal_cast, hbal_cast, hbal_cast]; ring
    have hQ_law : Ω.map Q_vec = Dist.pi (fun _ : Fin p => S) := by
      let σ₁ : (Fin p × Fin p) ≃ (ZMod p × ZMod p) := eFin.prodCongr eFin
      let M₁ : Fin p → Fin p → Dist G := fun i j => Xz (eFin i - eFin j)
      have hpi₁ : Ω.map (fun f ab => f (σ₁ ab)) = Dist.pi (fun ab : Fin p × Fin p => M₁ ab.1 ab.2) :=
        Dist.pi_map_equiv σ₁ (fun ab => Xz (ab.1 - ab.2))
      have hQ_eq : Ω.map Q_vec = (Dist.pi (fun ab : Fin p × Fin p => M₁ ab.1 ab.2)).map matColSum := by
        rw [← hpi₁, Dist.map_comp]
        congr 1; funext f; funext j
        exact (Equiv.sum_comp eFin (fun i => f (i, eFin j))).symm
      rw [hQ_eq, matColSum_law]
      congr 1; funext j
      let ej : Fin p ≃ Fin p :=
        { toFun := fun i => eFin.symm (eFin i - eFin j)
          invFun := fun r => eFin.symm (eFin r + eFin j)
          left_inv := fun i => by simp
          right_inv := fun r => by simp }
      exact Dist.sumPi_equiv ej X
    have hbal_eq : ∀ j : Fin p,
        bal (eFin j) = if j.val ≤ q then (j.val : ℤ) else (j.val : ℤ) - (p : ℤ) := fun j => by
      dsimp [bal, eFin]; rw [ZMod.val_natCast_of_lt j.isLt]
    have hW_of_Q : ∀ f : ZMod p × ZMod p → G, W_val f = ∑ j : Fin p, Q_vec f j := fun f => by
      dsimp [W_val, Q_vec]
      rw [Fintype.sum_prod_type, Equiv.sum_comp eFin (fun b => ∑ a : ZMod p, f (a, b))]
      exact Finset.sum_comm
    have hZ2_iid := balanced_dilate_iid_law hp3 hodd S
    have hR4_iid := balanced_dilate_iid_I_mut hp3 S
    have hZ2_law : Ω.map Z₂ = (weightedSum S q).sub (weightedSum S q) := by
      have hcomp : Ω.map Z₂ = (Dist.pi (fun _ : Fin p => S)).map
          (fun v => ∑ j : Fin p, (if j.val ≤ q then (j.val : ℤ) else (j.val : ℤ) - (p : ℤ)) • v j) := by
        rw [← hQ_law, Dist.map_comp]
        congr 1; funext f; dsimp [Z₂, lin]
        exact Finset.sum_congr rfl (fun j _ => by rw [hbal_eq j])
      rw [hcomp]; exact hZ2_iid
    have hHZ2 : H (Ω.map Z₂) - H S ≤ (3 * (p : ℝ) - 7 + 2 * (L : ℝ)) * Δ := by
      rw [hZ2_law]; exact balanced_dilate_bound hp3 hodd S
    have hR4 : I_mut (Ω.map (fun f => (Z₂ f, W_val f))) ≤ Δ := by
      have hcomp : Ω.map (fun f => (Z₂ f, W_val f)) = (Dist.pi (fun _ : Fin p => S)).map
          (fun v => (∑ j : Fin p, (if j.val ≤ q then (j.val : ℤ) else (j.val : ℤ) - (p : ℤ)) • v j,
            ∑ j : Fin p, v j)) := by
        rw [← hQ_law, Dist.map_comp]
        congr 1; funext f
        refine Prod.ext ?_ (hW_of_Q f)
        dsimp [Z₂, lin]
        exact Finset.sum_congr rfl (fun j _ => by rw [hbal_eq j])
      rw [hcomp]; exact hR4_iid
    -- Step 3: Endgame (R0, R1, R2) and exact Δ-cancellation
    let μZ₂ : Dist (G × (G × G)) := Ω.map (fun f => (Z₂ f, (Z₃ f, W_val f)))
    let U : G × G → Dist G := fun zw => μZ₂.condFst zw
    have hR0 : k ≤ (∑ zw : G × G, μZ₂.snd.p zw * multiDist (fun _ : Fin p => U zw)) +
        η * ((p : ℝ) * condPenalty τ μZ₂ - ∑ r : Fin p, τ (X r)) := by
      have hpt : ∀ zw : G × G,
          k ≤ multiDist (fun _ : Fin p => U zw) + η * ((p : ℝ) * τ (U zw) - ∑ r : Fin p, τ (X r)) := by
        intro zw
        have hm := hmin (fun _ : Fin p => U zw)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
        linarith
      have havg := Finset.sum_le_sum (fun zw (_ : zw ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hpt zw) (μZ₂.snd.nonneg zw))
      rw [← Finset.sum_mul, μZ₂.snd.sum_eq_one, one_mul] at havg
      have hR : ∑ zw : G × G, μZ₂.snd.p zw *
            (multiDist (fun _ : Fin p => U zw) + η * ((p : ℝ) * τ (U zw) - ∑ r : Fin p, τ (X r))) =
          (∑ zw : G × G, μZ₂.snd.p zw * multiDist (fun _ : Fin p => U zw)) +
            η * ((p : ℝ) * condPenalty τ μZ₂ - ∑ r : Fin p, τ (X r)) := by
        unfold condPenalty
        have hrw : ∀ zw : G × G,
            μZ₂.snd.p zw * (multiDist (fun _ : Fin p => U zw) + η * ((p : ℝ) * τ (U zw) - ∑ r : Fin p, τ (X r))) =
            μZ₂.snd.p zw * multiDist (fun _ : Fin p => U zw) +
              (η * (p : ℝ)) * (μZ₂.snd.p zw * τ (U zw)) -
              μZ₂.snd.p zw * (η * ∑ r : Fin p, τ (X r)) := fun zw => by ring
        simp_rw [hrw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, μZ₂.snd.sum_eq_one, one_mul]
        ring
      rwa [hR] at havg
    have hdp1 : I_cmut (Ω.map (fun f => ((Z₁ f, Z₂ f), W_val f))) ≤ I₁ := by
      have h := I_cmut_data_processing (Ω.map (fun f => ((P_vec f, Q_vec f), W_val f))) lin lin
      rw [Dist.map_comp] at h; exact h
    have hdp2 : I_cmut (Ω.map (fun f => ((Z₂ f, Z₃ f), W_val f))) ≤ I₂ := by
      have h := I_cmut_data_processing (Ω.map (fun f => ((R_vec f, Q_vec f), W_val f))) lin lin
      rw [Dist.map_comp] at h
      rw [← I_cmut_comm]
      have hc : (Ω.map (fun f => ((Z₂ f, Z₃ f), W_val f))).map (fun r => ((r.1.2, r.1.1), r.2)) =
          Ω.map (fun f => ((Z₃ f, Z₂ f), W_val f)) := by rw [Dist.map_comp]; rfl
      rw [hc]; exact h
    have hdp3 : I_cmut (Ω.map (fun f => ((Z₁ f, Z₃ f), W_val f))) ≤ I₃ := by
      have h := I_cmut_data_processing (Ω.map (fun f => ((P_vec f, R_vec f), W_val f))) lin lin
      rw [Dist.map_comp] at h; exact h
    have hR1 : ∑ zw : G × G, μZ₂.snd.p zw * multiDist (fun _ : Fin p => U zw) ≤
        ((p : ℝ) - 1) * (I₁ + I₂ + I₃) := by
      have hmad : ∑ zw : G × G, μZ₂.snd.p zw * multiDist (fun _ : Fin p => U zw) ≤
          ((p : ℝ) - 1) * ∑ zw : G × G, μZ₂.snd.p zw * ruzsaDist (U zw).neg (U zw) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum (fun zw _ => ?_)
        have hm := madiman_multiDist_le_neg (by omega : 1 ≤ p) (U zw)
        have hmul := mul_le_mul_of_nonneg_left hm (μZ₂.snd.nonneg zw)
        linarith
      have hbsg := odd_torsion_bsg_avg Ω Z₁ Z₂ Z₃ W_val hZ_sum_zero
      have hp1_nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
        linarith
      nlinarith [hmad, hbsg, hdp1, hdp2, hdp3]
    have hR2 : (p : ℝ) * condPenalty τ μZ₂ - ∑ r : Fin p, τ (X r) ≤
        ((p : ℝ) / 2) * (k + (H (Ω.map Z₂) - H S) + I_mut (Ω.map (fun f => (Z₂ f, W_val f))) + I₂) := by
      have hcond1 := condPenalty_chain_bound hτ Ω Z₂ Z₃ W_val
      have hcond2 : condPenalty τ (Ω.map (fun f => (Z₂ f, W_val f))) ≤
          τ (Ω.map Z₂) + (1 / 2) * I_mut (Ω.map (fun f => (Z₂ f, W_val f))) := by
        have h := hτ.cond_bound_any (Ω.map (fun f => (Z₂ f, W_val f)))
        have hfst : (Ω.map (fun f => (Z₂ f, W_val f))).fst = Ω.map Z₂ := by
          rw [← Dist.map_fst_eq_fst, Dist.map_comp]; rfl
        rwa [hfst] at h
      have htau_Z2 : τ (Ω.map Z₂) ≤ τ S + (1 / 2) * (H (Ω.map Z₂) - H S) := by
        have hsplit : Ω.map Z₂ = S.conv ((Dist.sumPi (fun t : {t : Fin q // t.val ≠ 0} =>
            S.map (fun x => (t.1.val + 1) • x))).sub (weightedSum S q)) := by
          rw [hZ2_law]
          have h1 : weightedSum S q = S.conv (Dist.sumPi (fun t : {t : Fin q // t ≠ ⟨0, by omega⟩} =>
              S.map (fun x => (t.1.val + 1) • x))) := by
            have hs := Dist.sumPi_single_conv (fun t : Fin q => S.map (fun x => (t.val + 1) • x)) ⟨0, by omega⟩
            have h0 : S.map (fun x => ((⟨0, by omega⟩ : Fin q).val + 1) • x) = S := by
              have hfun : (fun x : G => ((⟨0, by omega⟩ : Fin q).val + 1) • x) = id := funext (fun x => one_smul ℕ x)
              rw [hfun, Dist.map_id]
            rwa [h0] at hs
          rw [Dist.sub_eq_conv_neg, h1, Dist.conv_assoc, ← Dist.sub_eq_conv_neg]
          congr 2
          let e : {t : Fin q // t ≠ ⟨0, by omega⟩} ≃ {t : Fin q // t.val ≠ 0} :=
            { toFun := fun ⟨t, ht⟩ => ⟨t, fun h => ht (Fin.ext h)⟩
              invFun := fun ⟨t, ht⟩ => ⟨t, fun h => ht (congrArg Fin.val h)⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          exact Dist.sumPi_equiv e (fun t : {t : Fin q // t.val ≠ 0} => S.map (fun x => (t.1.val + 1) • x))
        have hcb := hτ.conv_bound S ((Dist.sumPi (fun t : {t : Fin q // t.val ≠ 0} =>
            S.map (fun x => (t.1.val + 1) • x))).sub (weightedSum S q))
        rwa [← hsplit] at hcb
      have htau_S : (p : ℝ) * τ S - ∑ r : Fin p, τ (X r) ≤ ((p : ℝ) / 2) * k := by
        have hterm : ∀ r : Fin p, τ S - τ (X r) ≤ (1 / 2) * (H S - H (X r)) := by
          intro r
          have hsp : S = (X r).conv (Dist.sumPi (fun t : {t : Fin p // t ≠ r} => X t.1)) :=
            Dist.sumPi_single_conv X r
          have hcb := hτ.conv_bound (X r) (Dist.sumPi (fun t : {t : Fin p // t ≠ r} => X t.1))
          rw [← hsp] at hcb; linarith
        have hsum := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => hterm r)
        rw [← Finset.mul_sum] at hsum
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsum
        have hpk : (p : ℝ) * H S - ∑ r : Fin p, H (X r) = (p : ℝ) * k := by
          dsimp [k, S, multiDist]; field_simp [hp_pos.ne']
        rw [hpk] at hsum; linarith
      nlinarith [hcond1, hdp2, hcond2, htau_Z2, htau_S]
    -- Exact Δ-cancellation and strict contradiction via odd_torsion_delta_cancel!
    have hcomb : k ≤ ((p : ℝ) - 1) * (I₁ + I₂ + I₃) +
        η * (((p : ℝ) / 2) * (k + (H (Ω.map Z₂) - H S) +
          I_mut (Ω.map (fun f => (Z₂ f, W_val f))) + I₂)) := by
      have hmul := mul_le_mul_of_nonneg_left hR2 hη_pos.le
      linarith [hR0, hR1, hmul]
    exact odd_torsion_delta_cancel hp3 hodd hk_pos hI1.1 hI1.2 hI2.1 hI3.1 hHZ2 hR4 hcomb
  obtain ⟨Hsub, hHsub⟩ := zero_multiDist_eq_uniform_coset (by omega) hk_zero
  refine ⟨Hsub, ?_⟩
  have htau_X : ∑ r : Fin p, τ (X r) = (p : ℝ) * τ (Dist.uniformSubgroup Hsub) := by
    have hterm : ∀ r : Fin p, τ (X r) = τ (Dist.uniformSubgroup Hsub) := fun r => by
      obtain ⟨x₀, hx₀⟩ := hHsub r
      rw [hx₀, hτ.trans_inv]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm := hmin X₀
  change k + η * ∑ r : Fin p, τ (X r) ≤ multiDist X₀ + η * ∑ r : Fin p, τ (X₀ r) at hm
  rw [hk_zero, zero_add, htau_X] at hm
  have hmul := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hη_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hη_pos.ne', one_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hη_pos.ne', one_mul] at hmul
  linarith

/-- **Theorem 2(a) (Unconditional `O(p^2)` Diagonal and Sum-Doubling Bounds for Odd Torsion)**:
For every odd integer `p ≥ 3`:
- `ValidDiagBound p (9p^2 - 11p + 2pL)` with `9p^2 - 11p + 2pL ≤ 10p^2 - 12p < 10p^2`,
- `ValidSumBound p (((p - 1) / p) * (9p^2 - 11p + 2pL))` with `1 + B_+(p) < 10p^2`. -/
theorem theorem_2_odd_torsion_pfr.{u} {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    ValidDiagBound.{u} p (oddTorsionBound p) ∧
    oddTorsionBound p ≤ 10 * (p : ℝ) ^ 2 - 12 * (p : ℝ) ∧
    oddTorsionBound p < 10 * (p : ℝ) ^ 2 ∧
    ValidSumBound.{u} p (oddTorsionSumBound p) ∧
    1 + oddTorsionSumBound p < 10 * (p : ℝ) ^ 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < oddTorsionEta p := oddTorsionEta_pos hp3
  have hB_pos : 0 ≤ oddTorsionBound p := by
    rw [← two_div_oddTorsionEta p]; positivity
  have hBsum_pos : 0 ≤ oddTorsionSumBound p := by
    unfold oddTorsionSumBound
    have hpR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    exact mul_nonneg (div_nonneg (by linarith) hp_pos.le) hB_pos
  have hdiag : ValidDiagBound.{u} p (oddTorsionBound p) := by
    refine ⟨hB_pos, fun G _ _ htor τ hτ X => ?_⟩
    obtain ⟨Hsub, hH⟩ := theorem_2_odd_torsion_multi hp3 hodd htor hτ.toOneSidedAdmissible (fun _ : Fin p => X)
    refine ⟨Hsub, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hH
    have hmad := madiman_multiDist_le_self (by omega : 1 ≤ p) X
    have h1 : (p : ℝ) * τ (Dist.uniformSubgroup Hsub) ≤
        (p : ℝ) * τ X + (oddTorsionEta p)⁻¹ * ((p : ℝ) * ruzsaDist X X) := by
      nlinarith [inv_nonneg.mpr hη_pos.le]
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp_pos.le)
    have hL : (2 / (p : ℝ)) * ((p : ℝ) * τ (Dist.uniformSubgroup Hsub)) =
        2 * τ (Dist.uniformSubgroup Hsub) := by field_simp [hp_pos.ne']
    have hR : (2 / (p : ℝ)) * ((p : ℝ) * τ X + (oddTorsionEta p)⁻¹ * ((p : ℝ) * ruzsaDist X X)) =
        2 * τ X + oddTorsionBound p * ruzsaDist X X := by
      rw [← two_div_oddTorsionEta p]
      field_simp [hp_pos.ne', hη_pos.ne']
    linarith
  have hsum : ValidSumBound.{u} p (oddTorsionSumBound p) := by
    refine ⟨hBsum_pos, fun G _ _ htor τ hτ X => ?_⟩
    obtain ⟨Hsub, hH⟩ := theorem_2_odd_torsion_multi hp3 hodd htor hτ.toOneSidedAdmissible (fun _ : Fin p => X)
    refine ⟨Hsub, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hH
    have hmad := madiman_multiDist_le_neg (by omega : 1 ≤ p) X
    rw [ruzsaDist_comm] at hmad
    have h1 : (p : ℝ) * τ (Dist.uniformSubgroup Hsub) ≤
        (p : ℝ) * τ X + (oddTorsionEta p)⁻¹ * (((p : ℝ) - 1) * ruzsaDist X X.neg) := by
      nlinarith [inv_nonneg.mpr hη_pos.le]
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp_pos.le)
    have hL : (2 / (p : ℝ)) * ((p : ℝ) * τ (Dist.uniformSubgroup Hsub)) =
        2 * τ (Dist.uniformSubgroup Hsub) := by field_simp [hp_pos.ne']
    have hR : (2 / (p : ℝ)) * ((p : ℝ) * τ X + (oddTorsionEta p)⁻¹ * (((p : ℝ) - 1) * ruzsaDist X X.neg)) =
        2 * τ X + oddTorsionSumBound p * ruzsaDist X X.neg := by
      unfold oddTorsionSumBound
      rw [← two_div_oddTorsionEta p]
      field_simp [hp_pos.ne', hη_pos.ne']
    linarith
  exact ⟨hdiag, oddTorsionBound_le hp3 hodd, oddTorsionBound_lt hp3 hodd,
    hsum, oddTorsionSumBound_add_one_lt hp3 hodd⟩

/-- **Theorem 2(b) (General Odd-Torsion Covering Bound)**:
Every finite nonempty subset `A` of any finite abelian group `G` of odd torsion `p ≥ 3`
with `|A + A| ≤ K * |A|` (`K ≥ 1`) is covered by at most `p * K^(10 * p^2)` translates of a
subgroup `H' ≤ G` with `|H'| ≤ |A|`. -/
theorem theorem_2_odd_torsion_covering {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) (htor : HasTorsion p G)
    {A : Finset G} (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hdoub : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H' : AddSubgroup G) (X : Finset G),
      (Dist.subgroupFinset H').card ≤ A.card ∧
      (X.card : ℝ) ≤ (p : ℝ) * K ^ (10 * (p : ℝ) ^ 2) ∧
      ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H' := by
  obtain ⟨_, _, _, hBsum, hlt⟩ := theorem_2_odd_torsion_pfr.{0} hp3 hodd
  obtain ⟨H', X, hH'A, hXcard, hXcov⟩ :=
    covering_of_validSumBound_add (by omega) htor hBsum hA hK hdoub
  refine ⟨H', X, hH'A, ?_, hXcov⟩
  have hmp : (maxPrimeFactor p : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr maxPrimeFactor_le
  have hpow : K ^ (1 + oddTorsionSumBound p) ≤ K ^ (10 * (p : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le hK hlt.le
  have hpow_nn : 0 ≤ K ^ (10 * (p : ℝ) ^ 2) := Real.rpow_nonneg (by linarith) _
  calc (X.card : ℝ) ≤ (maxPrimeFactor p : ℝ) * K ^ (1 + oddTorsionSumBound p) := hXcard
    _ ≤ (maxPrimeFactor p : ℝ) * K ^ (10 * (p : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ ≤ (p : ℝ) * K ^ (10 * (p : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hmp hpow_nn

/-- **Theorem 2(b) (`F_p^n` Specialization)**:
For every odd prime `p`, every `n : ℕ`, and every nonempty `A ⊆ (Fin n → ZMod p)` with
`|A + A| ≤ K * |A|` (`K ≥ 1`), `A` is covered by at most `p * K^(10 * p^2)` translates of a
subgroup `H' ≤ (Fin n → ZMod p)` of cardinality `|H'| ≤ |A|`. -/
theorem theorem_2_odd_prime_covering {p n : ℕ} [Fact p.Prime] (hodd : Odd p)
    {A : Finset (Fin n → ZMod p)} (hA : A.Nonempty) {K : ℝ} (hK : 1 ≤ K)
    (hdoub : ((A + A).card : ℝ) ≤ K * (A.card : ℝ)) :
    ∃ (H' : AddSubgroup (Fin n → ZMod p)) (X : Finset (Fin n → ZMod p)),
      (Dist.subgroupFinset H').card ≤ A.card ∧
      (X.card : ℝ) ≤ (p : ℝ) * K ^ (10 * (p : ℝ) ^ 2) ∧
      ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H' := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    rcases hodd with ⟨k, rfl⟩; omega
  have htor : HasTorsion p (Fin n → ZMod p) :=
    hasTorsion_pi (fun x : ZMod p => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  exact theorem_2_odd_torsion_covering hp3 hodd htor hA hK hdoub

/-- **Theorem 2(c) (`F_3^n` World Record, 100% unconditional)**:
At `p = 3`: `L = 0`, `η_3 = 1/24`, `B(3) ≤ 48`, `B_+(3) ≤ 32`, and every finite nonempty
`A ⊆ (Fin n → ZMod 3)` with `|A + A| ≤ K * |A|` (`K ≥ 1`) is covered by at most `3 * K^33`
translates of a subgroup `H'` with `|H'| ≤ |A|`. -/
theorem corollary_f3_world_record.{u} :
    oddTorsionL 3 = 0 ∧
    oddTorsionEta 3 = 1 / 24 ∧
    oddTorsionBound 3 = 48 ∧
    oddTorsionSumBound 3 = 32 ∧
    ValidDiagBound.{u} 3 48 ∧
    ValidSumBound.{u} 3 32 ∧
    (∀ (n : ℕ) (A : Finset (Fin n → ZMod 3)) (_hA : A.Nonempty) (K : ℝ),
      1 ≤ K → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
      ∃ (H' : AddSubgroup (Fin n → ZMod 3)) (X : Finset (Fin n → ZMod 3)),
        (Dist.subgroupFinset H').card ≤ A.card ∧
        (X.card : ℝ) ≤ 3 * K ^ (33 : ℝ) ∧
        ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H') := by
  have hL3 : oddTorsionL 3 = 0 := by unfold oddTorsionL; norm_num
  have hη3 : oddTorsionEta 3 = 1 / 24 := by
    unfold oddTorsionEta; rw [hL3]; norm_num
  have hB3 : oddTorsionBound 3 = 48 := by
    unfold oddTorsionBound; rw [hL3]; norm_num
  have hBp3 : oddTorsionSumBound 3 = 32 := by
    unfold oddTorsionSumBound; rw [hB3]; norm_num
  have hodd3 : Odd 3 := ⟨1, by omega⟩
  obtain ⟨hdiag, _, _, hsum, _⟩ := theorem_2_odd_torsion_pfr.{u} (p := 3) le_rfl hodd3
  rw [hB3] at hdiag
  rw [hBp3] at hsum
  obtain ⟨_, _, _, hsum0, _⟩ := theorem_2_odd_torsion_pfr.{0} (p := 3) le_rfl hodd3
  rw [hBp3] at hsum0
  refine ⟨hL3, hη3, hB3, hBp3, hdiag, hsum, ?_⟩
  intro n A hA K hK hdoub
  have htor : HasTorsion 3 (Fin n → ZMod 3) :=
    hasTorsion_pi (fun x : ZMod 3 => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
  obtain ⟨H', X, hH'A, hXcard, hXcov⟩ :=
    covering_of_validSumBound_add (by omega) htor hsum0 hA hK hdoub
  have hmp3 : maxPrimeFactor 3 = 3 := by
    simpa [pow_one] using maxPrimeFactor_prime_pow (by decide : Nat.Prime 3) (a := 1) le_rfl
  rw [hmp3] at hXcard
  refine ⟨H', X, hH'A, ?_, hXcov⟩
  convert hXcard using 1
  norm_num

/-! ### Corollary 2.1: Unified `O(m^2)` Bound for All Bounded-Torsion Abelian Groups -/

private theorem one_le_prod_list : ∀ (l : List ℕ), (∀ x ∈ l, 1 ≤ x) → 1 ≤ l.prod
  | [], _ => le_rfl
  | d :: ds, h => by
    rw [List.prod_cons]
    have hd := h d (by simp)
    have hds := one_le_prod_list ds (fun x hx => h x (List.mem_cons_of_mem d hx))
    nlinarith

private theorem two_mul_sum_le_prod : ∀ (l : List ℕ), 2 ≤ l.length → (∀ x ∈ l, 4 ≤ x) →
    2 * l.sum ≤ l.prod
  | [], hl, _ => by simp at hl
  | [_], hl, _ => by simp at hl
  | [a, b], _, h => by
    have ha : 4 ≤ a := h a (by simp)
    have hb : 4 ≤ b := h b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one]
    nlinarith
  | a :: b :: c :: rest, _, h => by
    have ha : 4 ≤ a := h a (by simp)
    have htail : ∀ x ∈ b :: c :: rest, 4 ≤ x := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hih := two_mul_sum_le_prod (b :: c :: rest) (by simp) htail
    have hP_ge : 16 ≤ (b :: c :: rest).prod := by
      have hb : 4 ≤ b := htail b (by simp)
      have hc : 4 ≤ c := htail c (by simp)
      have hr : 1 ≤ rest.prod := one_le_prod_list rest (fun x hx => by
        have := htail x (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx)); omega)
      have hbc : 16 ≤ b * c := by nlinarith
      simp only [List.prod_cons, ← mul_assoc]
      nlinarith
    set P := (b :: c :: rest).prod
    set S := (b :: c :: rest).sum
    change 2 * (a + S) ≤ a * P
    nlinarith

private noncomputable def primeDiagBound (q : ℕ) : ℝ :=
  if q = 2 then 8 else oddTorsionBound q

private theorem primeDiagBound_valid (hB₂ : ValidDiagBound.{0} 2 8) {q : ℕ} (hq : q.Prime) :
    ValidDiagBound.{0} q (primeDiagBound q) := by
  by_cases hq2 : q = 2
  · subst hq2; simpa [primeDiagBound] using hB₂
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hodd : Odd q := hq.odd_of_ne_two hq2
    simpa [primeDiagBound, hq2] using (theorem_2_odd_torsion_pfr.{0} hq3 hodd).1

private theorem primeDiagBound_add_bukh_lt {q : ℕ} (hq : q.Prime) :
    primeDiagBound q + (2 + (bukhF q : ℝ)) < 10 * (q : ℝ) ^ 2 := by
  by_cases hq2 : q = 2
  · subst hq2
    unfold primeDiagBound
    rw [if_pos rfl, bukhF_two]
    norm_num
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hodd : Odd q := hq.odd_of_ne_two hq2
    unfold primeDiagBound
    rw [if_neg hq2]
    have hL : 2 * (oddTorsionL q : ℝ) ≤ (q : ℝ) - 3 := by
      have h := oddTorsionL_bound hq3 hodd
      have hc : ((2 * oddTorsionL q : ℕ) : ℝ) ≤ ((q - 3 : ℕ) : ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub hq3] at hc; push_cast at hc; linarith
    have hbukh : (bukhF q : ℝ) ≤ 5 * (q : ℝ) := by
      have h1 : bukhF q ≤ 5 * Nat.log 2 q := bukhF_le_five_log (by omega)
      have h2 : Nat.log 2 q < q := Nat.log_lt_self 2 (by omega)
      have h3 : bukhF q ≤ 5 * q := by omega
      exact_mod_cast h3
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    unfold oddTorsionBound
    nlinarith

private theorem list_sum_dropLast_le {α : Type*} (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∀ l : List α, (l.dropLast.map f).sum ≤ (l.map f).sum
  | [] => by simp
  | [x] => by simp [hf x]
  | x :: y :: rest => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil y rest), List.map_cons, List.sum_cons]
    have ih := list_sum_dropLast_le f hf (y :: rest)
    simp only [List.map_cons, List.sum_cons] at ih
    linarith

private theorem list_map_add_sum {α : Type*} (f g : α → ℝ) :
    ∀ l : List α, (l.map f).sum + (l.map g).sum = (l.map (fun x => f x + g x)).sum
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.sum_cons, ← list_map_add_sum f g as]
    ring

private theorem list_map_lt_sum {α : Type*} (f g : α → ℝ) :
    ∀ l : List α, l ≠ [] → (∀ x ∈ l, f x < g x) → (l.map f).sum < (l.map g).sum
  | [], hne, _ => absurd rfl hne
  | [a], _, h => by simp [h a (by simp)]
  | a :: b :: bs, _, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := list_map_lt_sum f g (b :: bs) (List.cons_ne_nil b bs)
      (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.sum_cons] at h2
    linarith

private theorem list_map_ten_sq_sum :
    ∀ l : List ℕ, (l.map (fun q : ℕ => (10 : ℝ) * (q : ℝ) ^ 2)).sum =
      (10 : ℝ) * (((l.map (fun q : ℕ => q ^ 2)).sum : ℕ) : ℝ)
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_pow, list_map_ten_sq_sum as]
    ring

private theorem list_map_sq_prod :
    ∀ l : List ℕ, (l.map (fun q : ℕ => q ^ 2)).prod = l.prod ^ 2
  | [] => by simp
  | a :: as => by
    simp only [List.map_cons, List.prod_cons, mul_pow, list_map_sq_prod as]

private theorem primeFactorsList_of_prime {m : ℕ} (hmp : m.Prime) : m.primeFactorsList = [m] := by
  have hm0 : m ≠ 0 := hmp.ne_zero
  have hprod := Nat.prod_primeFactorsList hm0
  have hall : ∀ q ∈ m.primeFactorsList, q = m := fun q hq => by
    have hqp : q.Prime := Nat.prime_of_mem_primeFactorsList hq
    have hdvd : q ∣ m := Nat.dvd_of_mem_primeFactorsList hq
    exact (hmp.eq_one_or_self_of_dvd q hdvd).resolve_left hqp.ne_one
  match hl : m.primeFactorsList with
  | [] => rw [hl, List.prod_nil] at hprod; have := hmp.two_le; omega
  | [q] =>
    have hqm : q = m := hall q (by rw [hl]; simp)
    rw [hqm]
  | q₁ :: q₂ :: rest =>
    have hq1 : q₁ = m := hall q₁ (by rw [hl]; simp)
    have hq2 : q₂ = m := hall q₂ (by rw [hl]; simp)
    have hrest : 1 ≤ rest.prod := one_le_prod_list rest (fun r hr =>
      (Nat.prime_of_mem_primeFactorsList (by rw [hl]; exact List.mem_cons_of_mem q₁ (List.mem_cons_of_mem q₂ hr))).one_le)
    rw [hl, hq1, hq2, List.prod_cons, List.prod_cons] at hprod
    have hm2 : 2 ≤ m := hmp.two_le
    have hge : m ≤ m * rest.prod := Nat.le_mul_of_pos_right m (by omega)
    exfalso; nlinarith

/-- **Corollary 2.1 (Unified `O(m^2)` Bound for All Bounded-Torsion Abelian Groups)**:
Assuming Liao's characteristic-2 bound `hB₂ : ValidDiagBound 2 8`, for EVERY integer `m ≥ 2` there
exists a valid diagonal PFR constant `B_m` satisfying:
1. `ValidDiagBound m B_m`,
2. `B_m < 10 * m^2`,
3. If `m` is composite (`¬ m.Prime`), `B_m < 5 * m^2`,
4. `1 + 2 * B_m < 20 * m^2`,
5. For every finite abelian group `G` of torsion `m`, every nonempty `A : Finset G`, and every
   `K ≥ 1` with `|A + A| ≤ K * |A|`, `A` is covered by at most `m * K^(20 * m^2)` translates of
   a subgroup `H' ≤ G` with `|H'| ≤ |A|`. -/
theorem corollary_unified_all_torsion (hB₂ : ValidDiagBound.{0} 2 8) {m : ℕ} (hm : 2 ≤ m) :
    ∃ B_m : ℝ,
      ValidDiagBound.{0} m B_m ∧
      B_m < 10 * (m : ℝ) ^ 2 ∧
      (¬ m.Prime → B_m < 5 * (m : ℝ) ^ 2) ∧
      1 + 2 * B_m < 20 * (m : ℝ) ^ 2 ∧
      (∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
        HasTorsion m G →
        ∀ (A : Finset G) (_hA : A.Nonempty) (K : ℝ),
          1 ≤ K → ((A + A).card : ℝ) ≤ K * (A.card : ℝ) →
          ∃ (H' : AddSubgroup G) (X : Finset G),
            (Dist.subgroupFinset H').card ≤ A.card ∧
            (X.card : ℝ) ≤ (m : ℝ) * K ^ (20 * (m : ℝ) ^ 2) ∧
            ∀ a ∈ A, ∃ x ∈ X, a - x ∈ H') := by
  let l := m.primeFactorsList
  let B_m : ℝ := (l.map primeDiagBound).sum +
    (l.dropLast.map (fun q => (2 : ℝ) + (bukhF q : ℝ))).sum
  have hvalid : ValidDiagBound.{0} m B_m :=
    corollary_prime_factorization hm primeDiagBound
      (fun q hq => primeDiagBound_valid hB₂ (Nat.prime_of_mem_primeFactorsList hq))
  have hm0 : m ≠ 0 := by omega
  have hprod_l : l.prod = m := Nat.prod_primeFactorsList hm0
  have hbounds : B_m < 10 * (m : ℝ) ^ 2 ∧ (¬ m.Prime → B_m < 5 * (m : ℝ) ^ 2) ∧
      1 + 2 * B_m < 20 * (m : ℝ) ^ 2 := by
    by_cases hmp : m.Prime
    · have hl_single : l = [m] := primeFactorsList_of_prime hmp
      have hBm_eq : B_m = primeDiagBound m := by
        dsimp [B_m]; rw [hl_single]; simp
      rw [hBm_eq]
      by_cases hm2 : m = 2
      · subst hm2
        unfold primeDiagBound
        rw [if_pos rfl]
        refine ⟨by norm_num, fun h => absurd hmp h, by norm_num⟩
      · have hm3 : 3 ≤ m := by have := hmp.two_le; omega
        have hodd : Odd m := hmp.odd_of_ne_two hm2
        unfold primeDiagBound
        rw [if_neg hm2]
        have hle := oddTorsionBound_le hm3 hodd
        have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
        refine ⟨by nlinarith, fun h => absurd hmp h, by nlinarith⟩
    · have hlen2 : 2 ≤ l.length := by
        by_contra hlt
        have hlen1 : l.length ≤ 1 := by omega
        match hl : l with
        | [] => simp at hprod_l; omega
        | [q] =>
          have hq : q.Prime := Nat.prime_of_mem_primeFactorsList (by
            change q ∈ l; rw [hl]; simp)
          simp at hprod_l
          subst hprod_l; exact hmp hq
        | _ :: _ :: _ => simp at hlen1
      have hne : l ≠ [] := by intro h0; rw [h0] at hlen2; simp at hlen2
      have hdrop : (l.dropLast.map (fun q => (2 : ℝ) + (bukhF q : ℝ))).sum ≤
          (l.map (fun q => (2 : ℝ) + (bukhF q : ℝ))).sum :=
        list_sum_dropLast_le (fun q => (2 : ℝ) + (bukhF q : ℝ))
          (fun q => by have : (0 : ℝ) ≤ (bukhF q : ℝ) := Nat.cast_nonneg _; linarith) l
      have hsum_add : (l.map primeDiagBound).sum + (l.map (fun q => (2 : ℝ) + (bukhF q : ℝ))).sum =
          (l.map (fun q => primeDiagBound q + (2 + (bukhF q : ℝ)))).sum :=
        list_map_add_sum primeDiagBound (fun q => (2 : ℝ) + (bukhF q : ℝ)) l
      have hsum_lt : (l.map (fun q => primeDiagBound q + (2 + (bukhF q : ℝ)))).sum <
          (l.map (fun q : ℕ => (10 : ℝ) * (q : ℝ) ^ 2)).sum :=
        list_map_lt_sum (fun q => primeDiagBound q + (2 + (bukhF q : ℝ)))
          (fun q : ℕ => (10 : ℝ) * (q : ℝ) ^ 2) l hne
          (fun q hq => primeDiagBound_add_bukh_lt (Nat.prime_of_mem_primeFactorsList hq))
      have hsq_sum : (l.map (fun q : ℕ => (10 : ℝ) * (q : ℝ) ^ 2)).sum =
          (10 : ℝ) * (((l.map (fun q : ℕ => q ^ 2)).sum : ℕ) : ℝ) :=
        list_map_ten_sq_sum l
      have hsq_prod : (l.map (fun q : ℕ => q ^ 2)).prod = m ^ 2 := by
        rw [list_map_sq_prod, hprod_l]
      have hsq_le : 2 * (l.map (fun q : ℕ => q ^ 2)).sum ≤ m ^ 2 := by
        rw [← hsq_prod]
        refine two_mul_sum_le_prod (l.map (fun q : ℕ => q ^ 2)) (by simpa using hlen2) ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
        have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactorsList hq).two_le
        nlinarith
      have hsq_R : (2 : ℝ) * (((l.map (fun q : ℕ => q ^ 2)).sum : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast hsq_le
      have hBm_lt5 : B_m < 5 * (m : ℝ) ^ 2 := by dsimp [B_m]; linarith
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      refine ⟨by nlinarith, fun _ => hBm_lt5, by nlinarith⟩
  refine ⟨B_m, hvalid, hbounds.1, hbounds.2.1, hbounds.2.2, ?_⟩
  intro G _ _ _ htor A hA K hK hdoub
  obtain ⟨H', X, hH'A, hXcard, hXcov⟩ := covering_of_validDiagBound_add hm htor hvalid hA hK hdoub
  refine ⟨H', X, hH'A, ?_, hXcov⟩
  have hmp : (maxPrimeFactor m : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr maxPrimeFactor_le
  have hpow : K ^ (1 + 2 * B_m) ≤ K ^ (20 * (m : ℝ) ^ 2) :=
    Real.rpow_le_rpow_of_exponent_le hK hbounds.2.2.le
  have hpow_nn : 0 ≤ K ^ (20 * (m : ℝ) ^ 2) := Real.rpow_nonneg (by linarith) _
  have hmp_nn : (0 : ℝ) ≤ (maxPrimeFactor m : ℝ) := Nat.cast_nonneg _
  calc (X.card : ℝ)
      ≤ (maxPrimeFactor m : ℝ) * K ^ (1 + 2 * B_m) := hXcard
    _ ≤ (maxPrimeFactor m : ℝ) * K ^ (20 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow hmp_nn
    _ ≤ (m : ℝ) * K ^ (20 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hmp hpow_nn

end PFRTorsion
