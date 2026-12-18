module

public import PFRShear.Extremal
public import Mathlib.Analysis.Complex.Exponential

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform `44L` Bound and Asymptotic `(27/5)L` Walsh-Hadamard Telescoping

This module formalizes Section 5 of *Polarizing the Shear in Bounded-Torsion PFR*:

- Symmetric masks `symMask Q s` (`N_s`, summing `2^(s-2)` copies of `Q - Q'`),
  doubling bounds via Lemma 4.1 (`projection_estimate`), doubling without group
  division `H(N + 2 • S) ≤ H(S) + 3 δ`, dyadic sums, diminishing returns via
  convolution submodularity, and general dyadic masking.
- **Section 5.1 (`uniform_44L_pairCap`)**: Uniform pair cap `B(m), B_+(m) ≤ 44 L`
  for every `m ≥ 2` (`L = logCeil m`) by ten-coordinate shared shear comparisons.
- **Section 5.2 (`walsh_hadamard_initial_bound`, `walsh_hadamard_polar_arith`)**:
  Symbolic Walsh-Hadamard matrix identity over `ℤ` for any `k : ℕ`, telescoping
  entropy inequality, initial shear-law entropy bound `H(Z_0) - h ≤ (99/100) b D`
  at `b = (27/5) L ≥ 2^2060`, and the polarization arithmetic contradiction lemma.
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators

/-! ## Section 1: General `FinLaw`, Convolution Power, and Gap Helpers -/

section Helpers

variable {α β γ ω : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype ω]

/-- Subadditivity of Shannon entropy for any finite family of jointly distributed variables. -/
lemma uh_shannonH_pi_le_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Ω : FinLaw ω) (f : ω → (ι → α)) :
    shannonH (Ω.map f) ≤ ∑ i : ι, shannonH (Ω.map (fun w => f w i)) := by
  have hsub : ∀ (s : Finset ι),
      shannonH (Ω.map (fun w (i : s) => f w i.1)) ≤
        ∑ i ∈ s, shannonH (Ω.map (fun w => f w i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have hconst : ∀ g : (i : (∅ : Finset ι)) → α,
          (Ω.map (fun w (i : (∅ : Finset ι)) => f w i.1)).p g = 1 := by
        intro g
        have huniq : ∀ w : ω, (fun (i : (∅ : Finset ι)) => f w i.1) = g := fun w =>
          funext (fun i => False.elim (Finset.notMem_empty i.1 i.2))
        classical
        rw [FinLaw.map_p]
        have hfilt : Finset.univ.filter (fun w : ω => (fun (i : (∅ : Finset ι)) => f w i.1) = g) =
            Finset.univ := by
          ext w; simp [huniq w]
        rw [hfilt, Ω.sum_eq_one]
      simp [shannonH, hconst, eta_one]
    | @insert a s ha ih =>
      let e : ((i : ↥(insert a s)) → α) ≃ α × ((i : ↥s) → α) :=
        { toFun := fun g => (g ⟨a, Finset.mem_insert_self a s⟩,
            fun i => g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i =>
            if h : i.1 = a then p.1
            else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun g => by
            funext ⟨i, hi⟩
            by_cases h : i = a
            · subst h; simp
            · simp [h]
          right_inv := fun ⟨x, g⟩ => by
            apply Prod.ext
            · simp
            · funext i
              have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
              simp [hne] }
      have hbij : shannonH (Ω.map (fun w (i : ↥(insert a s)) => f w i.1)) =
          shannonH (Ω.map (fun w => (f w a, fun (i : ↥s) => f w i.1))) := by
        rw [← shannonH_map_equiv _ e, FinLaw.map_comp]
        rfl
      rw [hbij, Finset.sum_insert ha]
      have hmarg := shannonH_le_add_marginals (Ω.map (fun w => (f w a, fun (i : ↥s) => f w i.1)))
      have hfst : (Ω.map (fun w => (f w a, fun (i : ↥s) => f w i.1))).fst =
          Ω.map (fun w => f w a) := by
        unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
      have hsnd : (Ω.map (fun w => (f w a, fun (i : ↥s) => f w i.1))).snd =
          Ω.map (fun w (i : ↥s) => f w i.1) := by
        unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [hfst, hsnd] at hmarg
      linarith
  have huniv := hsub Finset.univ
  have heq : shannonH (Ω.map f) = shannonH (Ω.map (fun w (i : (Finset.univ : Finset ι)) => f w i.1)) :=
    shannonH_map_eq_of_bij Ω _ _
      (fun g i => g i.1) (fun g i => g ⟨i, Finset.mem_univ i⟩)
      (fun _ => rfl) (fun _ => rfl)
  rw [heq]
  exact huniv

/-- Reindexing an independent product law along a bijection of index types preserves the product law. -/
lemma pi_map_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (e : ι₁ ≃ ι₂) (Y : ι₂ → FinLaw α) :
    (FinLaw.pi (fun i₁ : ι₁ => Y (e i₁))).map (fun v (i₂ : ι₂) => v (e.symm i₂)) =
      FinLaw.pi Y := by
  let ePi : (ι₁ → α) ≃ (ι₂ → α) :=
    { toFun := fun v i₂ => v (e.symm i₂)
      invFun := fun w i₁ => w (e i₁)
      left_inv := fun v => funext (fun i₁ => by simp)
      right_inv := fun w => funext (fun i₂ => by simp) }
  ext w
  change ((FinLaw.pi (fun i₁ : ι₁ => Y (e i₁))).map ePi).p w = (FinLaw.pi Y).p w
  rw [FinLaw.map_p_of_equiv]
  simp only [FinLaw.pi, ePi, Equiv.coe_fn_symm_mk]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

/-- Marginal of a single coordinate from an independent product law `FinLaw.pi`. -/
lemma pi_map_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → FinLaw α) (i : ι) :
    (FinLaw.pi X).map (fun v => v i) = X i := by
  classical
  ext a
  rw [FinLaw.map_p]
  let rest := Finset.univ.erase i
  let extend : (rest → α) → (ι → α) := fun u k =>
    if h : k = i then a else u ⟨k, Finset.mem_erase.mpr ⟨h, Finset.mem_univ k⟩⟩
  have hfilt : Finset.univ.filter (fun v : ι → α => v i = a) = Finset.univ.image extend := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hv
      refine ⟨fun k => v k.1, funext fun k => ?_⟩
      dsimp only [extend]
      split_ifs with h
      · exact h ▸ hv.symm
      · rfl
    · rintro ⟨u, rfl⟩
      simp [extend]
  rw [hfilt, Finset.sum_image (fun u₁ _ u₂ _ h => funext fun k => by
    have hk := congrFun h k.1
    have hne : k.1 ≠ i := (Finset.mem_erase.mp k.2).1
    simpa [extend, hne] using hk)]
  have hprod : ∀ u : rest → α,
      (FinLaw.pi X).p (extend u) = (X i).p a * ∏ k : rest, (X k.1).p (u k) := by
    intro u
    simp only [FinLaw.pi]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : extend u i = a := by simp [extend]
    rw [hi]
    congr 1
    rw [← Finset.prod_attach rest]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    have hne : k.1 ≠ i := (Finset.mem_erase.mp k.2).1
    simp [extend, hne]
  simp_rw [hprod, ← Finset.mul_sum]
  have hsum1 : ∑ u : rest → α, ∏ k : rest, (X k.1).p (u k) = 1 := by
    rw [← Fintype.prod_sum (fun k : rest => fun y : α => (X k.1).p y)]
    exact Finset.prod_eq_one (fun k _ => (X k.1).sum_eq_one)
  rw [hsum1, mul_one]

/-- Pushing forward a product of `pi` laws along coordinatewise mapping equals `pi` of pushforwards. -/
lemma pi_map_coordwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → FinLaw α) (f : ι → α → β) :
    (FinLaw.pi X).map (fun v i => f i (v i)) = FinLaw.pi (fun i => (X i).map (f i)) := by
  classical
  ext w
  rw [FinLaw.map_p]
  simp only [FinLaw.pi, FinLaw.map_p]
  have hlhs : ∑ v ∈ Finset.univ.filter (fun v : ι → α => (fun i => f i (v i)) = w),
        ∏ i : ι, (X i).p (v i) =
      ∑ v : ι → α, ∏ i : ι, if f i (v i) = w i then (X i).p (v i) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : (fun i => f i (v i)) = w
    · simp only [hv, ↓reduceIte]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      have hi := congrFun hv i
      simp [hi]
    · simp only [hv, ↓reduceIte]
      have hex : ∃ i : ι, f i (v i) ≠ w i := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      obtain ⟨i₀, hi₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])).symm
  rw [hlhs, ← Fintype.prod_sum (fun i : ι => fun a : α => if f i a = w i then (X i).p a else 0)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact (Finset.sum_filter _ _).symm

/-- Splitting `FinLaw.pi` across a `Finset` and its complement as an independent product. -/
lemma pi_split_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : ι → FinLaw α) (s : Finset ι) :
    let e : (ι → α) ≃ (↥s → α) × (↥(sᶜ : Finset ι) → α) :=
      { toFun := fun v => (fun i => v i.1, fun i => v i.1)
        invFun := fun pq i =>
          if h : i ∈ s then pq.1 ⟨i, h⟩ else pq.2 ⟨i, Finset.mem_compl.mpr h⟩
        left_inv := fun v => funext (fun i => by by_cases h : i ∈ s <;> simp [h])
        right_inv := fun ⟨p, q⟩ => Prod.ext
          (funext (fun i => by simp [i.2]))
          (funext (fun i => by
            have h : i.1 ∉ s := Finset.mem_compl.mp i.2
            simp [h])) }
    (FinLaw.pi X).map e =
      (FinLaw.pi (fun i : ↥s => X i.1)).prod (FinLaw.pi (fun i : ↥(sᶜ : Finset ι) => X i.1)) := by
  intro e
  ext ⟨p, q⟩
  rw [FinLaw.map_p_of_equiv]
  simp only [FinLaw.pi, FinLaw.prod]
  have hpart : (Finset.univ : Finset ι) = s ∪ sᶜ := (Finset.union_compl s).symm
  rw [hpart, Finset.prod_union disjoint_compl_right]
  congr 1
  · rw [← Finset.prod_attach s]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp [e, i.2]
  · rw [← Finset.prod_attach sᶜ]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have h : i.1 ∉ s := Finset.mem_compl.mp i.2
    simp [e, h]

/-- Swapping nested `FinLaw.pi` indices (`ι₁ → ι₂ → α` to `ι₂ → ι₁ → α`). -/
lemma pi_pi_swap {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (X : ι₁ → ι₂ → FinLaw α) :
    (FinLaw.pi (fun i₁ : ι₁ => FinLaw.pi (fun i₂ : ι₂ => X i₁ i₂))).map
        (fun f i₂ i₁ => f i₁ i₂) =
      FinLaw.pi (fun i₂ : ι₂ => FinLaw.pi (fun i₁ : ι₁ => X i₁ i₂)) := by
  let e : (ι₁ → ι₂ → α) ≃ (ι₂ → ι₁ → α) :=
    { toFun := fun f i₂ i₁ => f i₁ i₂
      invFun := fun g i₁ i₂ => g i₂ i₁
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  ext g
  change ((FinLaw.pi (fun i₁ : ι₁ => FinLaw.pi (fun i₂ : ι₂ => X i₁ i₂))).map e).p g = _
  rw [FinLaw.map_p_of_equiv]
  simp only [FinLaw.pi, e, Equiv.coe_fn_symm_mk]
  exact Finset.prod_comm

/-- Conditioning on a deterministic function of `Y` gives at least the conditional entropy given `Y`. -/
lemma condH_le_of_det_cond (Ω : FinLaw ω) (X : ω → α) (Y : ω → β) (f : β → γ) :
    condH (Ω.map (fun w => (X w, Y w))) ≤ condH (Ω.map (fun w => (X w, f (Y w)))) := by
  have h := condH_pair_le Ω X Y (fun w => f (Y w))
  have hbij : condH (Ω.map (fun w => (X w, (Y w, f (Y w))))) =
      condH (Ω.map (fun w => (X w, Y w))) := by
    rw [condH_eq_sub, condH_eq_sub]
    have h1 : shannonH (Ω.map (fun w => (X w, (Y w, f (Y w))))) =
        shannonH (Ω.map (fun w => (X w, Y w))) :=
      shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, p.2.1)) (fun q => (q.1, (q.2, f q.2)))
        (fun _ => rfl) (fun _ => rfl)
    have h2 : shannonH ((Ω.map (fun w => (X w, (Y w, f (Y w))))).snd) =
        shannonH ((Ω.map (fun w => (X w, Y w))).snd) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]
      exact shannonH_map_eq_of_bij Ω _ _ Prod.fst (fun y => (y, f y))
        (fun _ => rfl) (fun _ => rfl)
    rw [h1, h2]
  linarith

/-- Conditional entropy is invariant under applying a bijection to the conditioning variable. -/
lemma uh_condH_map_snd_equiv (J : FinLaw (α × β)) (e : β ≃ γ) :
    condH (J.map (fun ab => (ab.1, e ab.2))) = condH J := by
  rw [condH_eq_sub, condH_eq_sub]
  have h1 : shannonH (J.map (fun ab => (ab.1, e ab.2))) = shannonH J :=
    shannonH_map_equiv J (Equiv.prodCongr (Equiv.refl α) e)
  have h2 : (J.map (fun ab => (ab.1, e ab.2))).snd = J.snd.map e := by
    unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
  rw [h1, h2, shannonH_map_equiv]

/-- Mutual information equals marginal entropy minus conditional entropy: `I(X : Y) = H(X) - H(X | Y)`. -/
lemma mutInfo_eq_sub_condH (J : FinLaw (α × β)) :
    mutInfo J = shannonH J.fst - condH J := by
  unfold mutInfo; rw [condH_eq_sub]; ring

/-- If `Y = f ∘ X`, then `H(X) = H(Y) + H(X | Y)`. -/
lemma shannonH_eq_add_condH_of_det (Ω : FinLaw ω) (X : ω → α) (f : α → β) :
    shannonH (Ω.map X) =
      shannonH (Ω.map (fun w => f (X w))) + condH (Ω.map (fun w => (X w, f (X w)))) := by
  have hpair := shannonH_pair_self_map Ω X f
  have hch := chain_rule (Ω.map (fun w => (X w, f (X w))))
  have hsnd : (Ω.map (fun w => (X w, f (X w)))).snd = Ω.map (fun w => f (X w)) := by
    unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
  rw [hsnd] at hch
  linarith

section GroupHelpers

variable {G H : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H]

lemma convAdd_assoc (X Y Z : FinLaw G) :
    (X.convAdd Y).convAdd Z = X.convAdd (Y.convAdd Z) := by
  ext w
  simp_rw [FinLaw.convAdd_p, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hdirect : ∑ b : G, ∑ a : G, X.p (w - b - a) * Y.p a * Z.p b =
      ∑ b : G, ∑ c : G, X.p (w - c) * (Y.p (c - b) * Z.p b) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    refine Finset.sum_bij (fun a _ => a + b) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a₁ _ a₂ _ h; exact add_right_cancel h
    · intro c _; exact ⟨c - b, Finset.mem_univ _, sub_add_cancel c b⟩
    · intro a _
      have h1 : w - b - a = w - (a + b) := by abel
      have h2 : a + b - b = a := add_sub_cancel_right a b
      rw [h1, h2, mul_assoc]
  rw [Finset.sum_comm] at hdirect
  exact hdirect.trans Finset.sum_comm

lemma convAdd_dirac_zero (X : FinLaw G) :
    X.convAdd (FinLaw.dirac 0) = X := by
  classical
  ext x
  rw [FinLaw.convAdd_p]
  have hdir : ∀ y : G, (FinLaw.dirac (0 : G)).p y = if y = 0 then 1 else 0 := fun y => rfl
  simp_rw [hdir]
  simp

lemma dirac_zero_convAdd (X : FinLaw G) :
    (FinLaw.dirac 0).convAdd X = X := by
  rw [FinLaw.convAdd_comm, convAdd_dirac_zero]

lemma map_convAdd_addHom (f : G →+ H) (X Y : FinLaw G) :
    (X.convAdd Y).map f = (X.map f).convAdd (Y.map f) := by
  unfold FinLaw.convAdd
  rw [FinLaw.map_comp, ← FinLaw.map_prod_map, FinLaw.map_comp]
  congr 1; funext p; exact map_add f p.1 p.2

lemma neg_convAdd (X Y : FinLaw G) :
    (X.convAdd Y).neg = X.neg.convAdd Y.neg :=
  map_convAdd_addHom (AddMonoidHom.mk' (fun x : G => -x) (fun a b => neg_add a b)) X Y

lemma prod_map_add (A : FinLaw α) (B : FinLaw β) (f : α → G) (g : β → G) :
    (A.prod B).map (fun p => f p.1 + g p.2) = (A.map f).convAdd (B.map g) := by
  unfold FinLaw.convAdd
  rw [← FinLaw.map_prod_map, FinLaw.map_comp]
  rfl

lemma pi_prod_map_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y : ι → FinLaw G) :
    ((FinLaw.pi X).prod (FinLaw.pi Y)).map (fun xy i => xy.1 i + xy.2 i) =
      FinLaw.pi (fun i => (X i).convAdd (Y i)) := by
  classical
  ext qvec
  rw [FinLaw.map_p]
  change ∑ xy ∈ Finset.univ.filter (fun xy : (ι → G) × (ι → G) =>
        (fun i => xy.1 i + xy.2 i) = qvec),
      ((∏ i : ι, (X i).p (xy.1 i)) * (∏ i : ι, (Y i).p (xy.2 i))) =
    ∏ i : ι, ((X i).convAdd (Y i)).p (qvec i)
  have hfilt : Finset.univ.filter (fun xy : (ι → G) × (ι → G) =>
        (fun i => xy.1 i + xy.2 i) = qvec) =
      Finset.univ.image (fun y : ι → G => (fun i => qvec i - y i, y)) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      refine ⟨y, Prod.ext (funext fun i => ?_) rfl⟩
      have hi := congrFun h i
      change qvec i - y i = x i
      rw [← hi]; abel
    · rintro ⟨y', h⟩
      have hx := congrArg Prod.fst h
      have hy := congrArg Prod.snd h
      subst hy; subst hx
      funext i; exact sub_add_cancel (qvec i) (y' i)
  rw [hfilt, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  simp_rw [← Finset.prod_mul_distrib, FinLaw.convAdd_p]
  exact (Fintype.prod_sum (fun i : ι => fun y : G => (X i).p (qvec i - y) * (Y i).p y)).symm

/-- `n`-fold independent convolution power of a probability law `X` on `G`. -/
noncomputable def convPow (X : FinLaw G) : ℕ → FinLaw G
  | 0 => FinLaw.dirac 0
  | n + 1 => (convPow X n).convAdd X

lemma convPow_zero (X : FinLaw G) : convPow X 0 = FinLaw.dirac 0 := rfl

lemma convPow_one (X : FinLaw G) : convPow X 1 = X :=
  dirac_zero_convAdd X

lemma convPow_succ (X : FinLaw G) (n : ℕ) : convPow X (n + 1) = (convPow X n).convAdd X := rfl

lemma convPow_add (X : FinLaw G) (n k : ℕ) :
    convPow X (n + k) = (convPow X n).convAdd (convPow X k) := by
  induction k with
  | zero => simp [convPow_zero, convAdd_dirac_zero]
  | succ k ih =>
    rw [Nat.add_succ, convPow_succ, convPow_succ, ih, convAdd_assoc]

lemma convPow_mul (X : FinLaw G) (a b : ℕ) :
    convPow X (a * b) = convPow (convPow X a) b := by
  induction b with
  | zero => simp [convPow_zero]
  | succ b ih =>
    rw [Nat.mul_succ, convPow_add, convPow_succ, ih]

lemma convPow_neg (X : FinLaw G) (n : ℕ) :
    (convPow X n).neg = convPow X.neg n := by
  induction n with
  | zero =>
    classical
    ext x
    rw [convPow_zero, convPow_zero, FinLaw.neg_p]
    change (if -x = 0 then (1 : ℝ) else 0) = if x = 0 then 1 else 0
    simp
  | succ n ih =>
    rw [convPow_succ, convPow_succ, neg_convAdd, ih]

lemma convPow_map_addHom (f : G →+ H) (X : FinLaw G) (n : ℕ) :
    (convPow X n).map f = convPow (X.map f) n := by
  induction n with
  | zero =>
    classical
    ext y
    rw [convPow_zero, convPow_zero, FinLaw.map_p]
    have hdir : ∀ x : G, (FinLaw.dirac (0 : G)).p x = if x = 0 then 1 else 0 := fun _ => rfl
    simp_rw [hdir]
    change ∑ x ∈ Finset.univ.filter (fun x : G => f x = y), (if x = 0 then (1 : ℝ) else 0) =
      if y = 0 then 1 else 0
    by_cases hy : y = 0
    · subst hy; simp [map_zero]
    · have h0 : (0 : G) ∉ Finset.univ.filter (fun x : G => f x = y) := by
        simp [map_zero, Ne.symm hy]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hy)]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hxne : x ≠ 0 := fun h => h0 (h ▸ hx)
      simp [hxne]
  | succ n ih =>
    rw [convPow_succ, convPow_succ, map_convAdd_addHom, ih]

lemma shannonH_convPow_mono (X : FinLaw G) {a b : ℕ} (hab : a ≤ b) :
    shannonH (convPow X a) ≤ shannonH (convPow X b) := by
  have h : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
  rw [h, convPow_add]
  exact shannonH_le_convAdd_left _ _

/-- Sum of i.i.d. copies indexed by a finite set equals `convPow X s.card`. -/
lemma pi_sum_eq_convPow_finset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : FinLaw G) (s : Finset ι) :
    (FinLaw.pi (fun _ : ↥s => X)).map (fun v => ∑ i : ↥s, v i) = convPow X s.card := by
  induction s using Finset.induction_on with
  | empty =>
    classical
    ext x
    rw [Finset.card_empty, convPow_zero, FinLaw.map_p]
    change ∑ v ∈ Finset.univ.filter (fun _ : (i : (∅ : Finset ι)) → G => (0 : G) = x),
        (FinLaw.pi (fun _ : (∅ : Finset ι) => X)).p v = if x = 0 then 1 else 0
    have hp : ∀ v : (i : (∅ : Finset ι)) → G,
        (FinLaw.pi (fun _ : (∅ : Finset ι) => X)).p v = 1 := fun _ => by simp [FinLaw.pi]
    simp_rw [hp]
    by_cases hx : x = 0
    · subst hx
      simp
    · have hne : (0 : G) ≠ x := Ne.symm hx
      simp [hne, hx]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, convPow_succ]
    let e : (↥(insert a s) → G) ≃ G × (↥s → G) :=
      { toFun := fun v => (v ⟨a, Finset.mem_insert_self a s⟩,
          fun i => v ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if h : i.1 = a then p.1
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun v => funext fun ⟨i, hi⟩ => by
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨x, v⟩ => Prod.ext (by simp) (funext fun i => by
          have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
          simp [hne]) }
    have hmap_e : (FinLaw.pi (fun _ : ↥(insert a s) => X)).map e =
        X.prod (FinLaw.pi (fun _ : ↥s => X)) := by
      ext ⟨x, v⟩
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
      rw [← Fintype.prod_equiv e' _ _ (fun _ => rfl), Fintype.prod_option]
      congr 1
      · simp [e, e']
      · refine Finset.prod_congr rfl (fun i _ => ?_)
        have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
        simp [e, e', hne]
    have hsum_eq : (fun v : ↥(insert a s) → G => ∑ i : ↥(insert a s), v i) =
        (fun p : G × (↥s → G) => (∑ i : ↥s, p.2 i) + p.1) ∘ e := by
      funext v
      dsimp only [Function.comp_apply, e]
      rw [Finset.univ_eq_attach]
      have h1 : ∑ i ∈ (insert a s).attach, v i =
          v ⟨a, Finset.mem_insert_self a s⟩ + ∑ i ∈ s.attach, v ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := by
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
        change ∑ i : ↥(insert a s), v i = _
        rw [← Fintype.sum_equiv e' _ _ (fun _ => rfl), Fintype.sum_option]
        rfl
      rw [h1, add_comm]
      rfl
    rw [hsum_eq, ← FinLaw.map_comp, hmap_e]
    have hprod := prod_map_add X (FinLaw.pi (fun _ : ↥s => X)) id (fun v => ∑ i : ↥s, v i)
    rw [FinLaw.map_id, ih] at hprod
    rw [FinLaw.convAdd_comm]
    have hcomm : (X.prod (FinLaw.pi (fun _ : ↥s => X))).map (fun p => (∑ i : ↥s, p.2 i) + p.1) =
        (X.prod (FinLaw.pi (fun _ : ↥s => X))).map (fun p => p.1 + ∑ i : ↥s, p.2 i) := by
      congr 1; funext p; exact add_comm _ _
    rw [hcomm]
    exact hprod

/-- Sum of i.i.d. copies over any finite index type `ι` equals `convPow X (Fintype.card ι)`. -/
lemma pi_sum_eq_convPow {ι : Type*} [Fintype ι] [DecidableEq ι] (X : FinLaw G) :
    (FinLaw.pi (fun _ : ι => X)).map (fun v => ∑ i : ι, v i) = convPow X (Fintype.card ι) := by
  let e : ι ≃ ↥(Finset.univ : Finset ι) :=
    { toFun := fun i => ⟨i, Finset.mem_univ i⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hre : (FinLaw.pi (fun _ : ι => X)).map (fun v (i : ↥(Finset.univ : Finset ι)) => v (e.symm i)) =
      FinLaw.pi (fun _ : ↥(Finset.univ : Finset ι) => X) :=
    pi_map_reindex e (fun _ => X)
  have hfn : (fun v : ι → G => ∑ i : ι, v i) =
      (fun w : ↥(Finset.univ : Finset ι) → G => ∑ i : ↥(Finset.univ : Finset ι), w i) ∘
        (fun v (i : ↥(Finset.univ : Finset ι)) => v (e.symm i)) := by
    funext v
    exact (Fintype.sum_equiv e.symm _ _ (fun _ => rfl)).symm
  rw [hfn, ← FinLaw.map_comp, hre, pi_sum_eq_convPow_finset]
  simp

/-- Signed `{-1, 0, 1}`-combination of i.i.d. copies of `X` equals `(convPow X p).convAdd (convPow X.neg q)`. -/
lemma pi_signed_sum_eq_convPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : FinLaw G) (sgn : ι → ℤ) (hsgn : ∀ i, sgn i = 1 ∨ sgn i = -1 ∨ sgn i = 0) :
    (FinLaw.pi (fun _ : ι => X)).map (fun v => ∑ i : ι, sgn i • v i) =
      (convPow X (Finset.univ.filter (fun i => sgn i = 1)).card).convAdd
        (convPow X.neg (Finset.univ.filter (fun i => sgn i = -1)).card) := by
  classical
  let sPos : Finset ι := Finset.univ.filter (fun i => sgn i = 1)
  let sNeg : Finset ι := Finset.univ.filter (fun i => sgn i = -1)
  have hdisj : Disjoint sPos sNeg := by
    rw [Finset.disjoint_left]
    intro i hp hn
    simp only [sPos, sNeg, Finset.mem_filter, Finset.mem_univ, true_and] at hp hn
    omega
  -- Split ι into sPos, sNeg, and the rest (where sgn i = 0)
  have hsum_split : ∀ v : ι → G,
      ∑ i : ι, sgn i • v i = (∑ i : ↥sPos, v i.1) + (∑ i : ↥sNeg, -v i.1) := by
    intro v
    have h1 : ∑ i : ι, sgn i • v i = ∑ i ∈ sPos ∪ sNeg, sgn i • v i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hnot => ?_)
      rcases hsgn i with h | h | h
      · exact False.elim (hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
      · exact False.elim (hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)))
      · rw [h, zero_zsmul]
    rw [h1, Finset.sum_union hdisj]
    congr 1
    · rw [← Finset.sum_attach sPos]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : sgn i.1 = 1 := (Finset.mem_filter.mp i.2).2
      rw [hi, one_zsmul]
    · rw [← Finset.sum_attach sNeg]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : sgn i.1 = -1 := (Finset.mem_filter.mp i.2).2
      rw [hi, neg_one_zsmul]
  simp_rw [hsum_split]
  -- Split FinLaw.pi along sPos, then along sNeg inside sPosᶜ
  let sBoth := sPos ∪ sNeg
  have hsplit1 := pi_split_equiv (fun _ : ι => X) sBoth
  let e1 : (ι → G) ≃ (↥sBoth → G) × (↥(sBothᶜ : Finset ι) → G) :=
    { toFun := fun v => (fun i => v i.1, fun i => v i.1)
      invFun := fun pq i =>
        if h : i ∈ sBoth then pq.1 ⟨i, h⟩ else pq.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun v => funext (fun i => by by_cases h : i ∈ sBoth <;> simp [h])
      right_inv := fun ⟨p, q⟩ => Prod.ext
        (funext (fun i => by simp [i.2]))
        (funext (fun i => by
          have h : i.1 ∉ sBoth := Finset.mem_compl.mp i.2
          simp [h])) }
  have hdrop : (FinLaw.pi (fun _ : ι => X)).map
        (fun v => (∑ i : ↥sPos, v i.1) + ∑ i : ↥sNeg, -v i.1) =
      (FinLaw.pi (fun _ : ↥sBoth => X)).map
        (fun w => (∑ i : ↥sPos, w ⟨i.1, Finset.mem_union_left _ i.2⟩) +
          ∑ i : ↥sNeg, -w ⟨i.1, Finset.mem_union_right _ i.2⟩) := by
    have hcomp : (fun v : ι → G => (∑ i : ↥sPos, v i.1) + ∑ i : ↥sNeg, -v i.1) =
        (fun pq : (↥sBoth → G) × (↥(sBothᶜ : Finset ι) → G) =>
          (∑ i : ↥sPos, pq.1 ⟨i.1, Finset.mem_union_left _ i.2⟩) +
            ∑ i : ↥sNeg, -pq.1 ⟨i.1, Finset.mem_union_right _ i.2⟩) ∘ e1 := rfl
    rw [hcomp, ← FinLaw.map_comp, hsplit1]
    have hfst : ((FinLaw.pi (fun _ : ↥sBoth => X)).prod
          (FinLaw.pi (fun _ : ↥(sBothᶜ : Finset ι) => X))).map Prod.fst =
        FinLaw.pi (fun _ : ↥sBoth => X) := FinLaw.prod_fst _ _
    conv_rhs => rw [← hfst, FinLaw.map_comp]
    rfl
  rw [hdrop]
  -- Split sBoth into sPos and sNeg
  let e2 : (↥sBoth → G) ≃ (↥sPos → G) × (↥sNeg → G) :=
    { toFun := fun w => (fun i => w ⟨i.1, Finset.mem_union_left _ i.2⟩,
        fun i => w ⟨i.1, Finset.mem_union_right _ i.2⟩)
      invFun := fun pq i =>
        if h : i.1 ∈ sPos then pq.1 ⟨i.1, h⟩
        else pq.2 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
      left_inv := fun w => funext fun i => by
        by_cases h : i.1 ∈ sPos <;> simp [h]
      right_inv := fun ⟨p, q⟩ => Prod.ext
        (funext fun i => by simp [i.2])
        (funext fun i => by
          have hnot : i.1 ∉ sPos := Finset.disjoint_right.mp hdisj i.2
          simp [hnot]) }
  have hmap2 : (FinLaw.pi (fun _ : ↥sBoth => X)).map e2 =
      (FinLaw.pi (fun _ : ↥sPos => X)).prod (FinLaw.pi (fun _ : ↥sNeg => X)) := by
    ext ⟨p, q⟩
    rw [FinLaw.map_p_of_equiv]
    simp only [FinLaw.pi, FinLaw.prod]
    change ∏ i : ↥sBoth, X.p (e2.symm (p, q) i) =
        (∏ i : ↥sPos, X.p (p i)) * (∏ i : ↥sNeg, X.p (q i))
    let eU : ↥sPos ⊕ ↥sNeg ≃ ↥sBoth :=
      { toFun := fun x => match x with
          | Sum.inl i => ⟨i.1, Finset.mem_union_left _ i.2⟩
          | Sum.inr i => ⟨i.1, Finset.mem_union_right _ i.2⟩
        invFun := fun i =>
          if h : i.1 ∈ sPos then Sum.inl ⟨i.1, h⟩
          else Sum.inr ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩
        left_inv := fun x => by
          cases x with
          | inl i => simp [i.2]
          | inr i =>
            have hnot : i.1 ∉ sPos := Finset.disjoint_right.mp hdisj i.2
            simp [hnot]
        right_inv := fun i => by
          by_cases h : i.1 ∈ sPos <;> simp [h] }
    rw [← Fintype.prod_equiv eU _ _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl (fun i _ => ?_); simp [e2, eU, i.2]
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      have hnot : i.1 ∉ sPos := Finset.disjoint_right.mp hdisj i.2
      simp [e2, eU, hnot]
  have hcomp2 : (fun w : ↥sBoth → G =>
        (∑ i : ↥sPos, w ⟨i.1, Finset.mem_union_left _ i.2⟩) +
          ∑ i : ↥sNeg, -w ⟨i.1, Finset.mem_union_right _ i.2⟩) =
      (fun pq : (↥sPos → G) × (↥sNeg → G) => (∑ i : ↥sPos, pq.1 i) + ∑ i : ↥sNeg, -pq.2 i) ∘ e2 := rfl
  rw [hcomp2, ← FinLaw.map_comp, hmap2,
    prod_map_add (FinLaw.pi (fun _ : ↥sPos => X)) (FinLaw.pi (fun _ : ↥sNeg => X))
      (fun p => ∑ i : ↥sPos, p i) (fun q => ∑ i : ↥sNeg, -q i),
    pi_sum_eq_convPow_finset]
  congr 1
  have hneg_map : (FinLaw.pi (fun _ : ↥sNeg => X)).map (fun v => ∑ i : ↥sNeg, -v i) =
      (FinLaw.pi (fun _ : ↥sNeg => X.neg)).map (fun v => ∑ i : ↥sNeg, v i) := by
    have hcoord := pi_map_coordwise (fun _ : ↥sNeg => X) (fun _ (x : G) => -x)
    change (FinLaw.pi (fun _ : ↥sNeg => X)).map
      ((fun v : ↥sNeg → G => ∑ i : ↥sNeg, v i) ∘ (fun v i => -v i)) = _
    rw [← FinLaw.map_comp, hcoord]
    rfl
  rw [hneg_map, pi_sum_eq_convPow_finset]

/-- Fixed-sign gap drop under adding an independent variable. -/
lemma gapSign_convAdd_ge (F : AdmissiblePenalty G) (eps : Bool) (X W : FinLaw G) :
    gapSign F eps X - (shannonH (X.convAdd W) - shannonH X) ≤ gapSign F eps (X.convAdd W) := by
  unfold gapSign
  cases eps
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := (abs_le.mp (F.negInput.admissible_convAdd X W)).2
    change F.val (X.convAdd W).neg - F.val X.neg ≤ shannonH (X.convAdd W) - shannonH X at h
    linarith
  · simp only [↓reduceIte]
    have h := (abs_le.mp (F.admissible_convAdd X W)).2
    linarith

/-- Symmetric gap drop under adding an independent variable. -/
lemma gapSym_convAdd_ge (F : AdmissiblePenalty G) (X W : FinLaw G) :
    gapSym F X - (shannonH (X.convAdd W) - shannonH X) ≤ gapSym F (X.convAdd W) := by
  have hT := (gapSign_convAdd_ge F true X W).trans (gapSign_le_gapSym F true (X.convAdd W))
  have hF := (gapSign_convAdd_ge F false X W).trans (gapSign_le_gapSym F false (X.convAdd W))
  unfold gapSym gapSign at *
  simp only [↓reduceIte, Bool.false_eq_true] at hT hF
  have hmax : max (penMinSubgroup F - F.val X) (penMinSubgroup F - F.val X.neg) ≤
      max (penMinSubgroup F - F.val (X.convAdd W)) (penMinSubgroup F - F.val (X.convAdd W).neg) +
        (shannonH (X.convAdd W) - shannonH X) :=
    max_le (by linarith) (by linarith)
  linarith

/-- Unconditional fixed-sign conditioning stability:
    `gapSign F eps J.fst - mutInfo J ≤ condGapSign F (fun _ => eps) J`. -/
lemma condGapSign_ge_gapSign_sub_mutInfo (F : AdmissiblePenalty G) (eps : Bool)
    (J : FinLaw (G × γ)) :
    gapSign F eps J.fst - mutInfo J ≤ condGapSign F (fun _ => eps) J := by
  let J' : FinLaw ((G × γ) × Unit) := J.map (fun xc => (xc, ()))
  have hadm := (abs_le.mp (condGapSign_admissible_cond F (fun _ : Unit => eps) J')).1
  have hA : condGapSign F (fun _ : Unit => eps) (J'.map (fun t => (t.1.1, t.2))) =
      gapSign F eps J.fst := by
    unfold condGapSign
    have hsnd : (J'.map (fun t => (t.1.1, t.2))).snd.p () = 1 := by
      simpa using (J'.map (fun t => (t.1.1, t.2))).snd.sum_eq_one
    have hcond : (J'.map (fun t => (t.1.1, t.2))).condSnd () = J.fst := by
      have hpos : 0 < (J'.map (fun t => (t.1.1, t.2))).snd.p () := by rw [hsnd]; norm_num
      ext x
      rw [(J'.map (fun t => (t.1.1, t.2))).condSnd_p_of_pos hpos, hsnd, div_one]
      have hrew : J'.map (fun t => (t.1.1, t.2)) = J.fst.map (fun a => (a, ())) := by
        unfold J' FinLaw.fst; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      rw [hrew]
      exact FinLaw.map_p_of_equiv J.fst (Equiv.prodPUnit G).symm (x, ())
    simp [hsnd, hcond]
  have hB : condGapSign F (fun _ : γ × Unit => eps) (J'.map (fun t => (t.1.1, (t.1.2, t.2)))) =
      condGapSign F (fun _ : γ => eps) J := by
    have hrew : J'.map (fun t => (t.1.1, (t.1.2, t.2))) =
        J.map (fun xc => (xc.1, (Equiv.prodPUnit γ).symm xc.2)) := by
      unfold J'; rw [FinLaw.map_comp]; rfl
    rw [hrew]
    exact condGapSign_map_snd_equiv F (fun _ => eps) J (Equiv.prodPUnit γ).symm
  have hI : condMutInfo J' = mutInfo J := by
    rw [condMutInfo_eq_sum J']
    have hsnd : J'.snd.p () = 1 := by simpa using J'.snd.sum_eq_one
    have hcond : J'.condSnd () = J := by
      have hpos : 0 < J'.snd.p () := by rw [hsnd]; norm_num
      ext xc
      rw [J'.condSnd_p_of_pos hpos, hsnd, div_one]
      exact FinLaw.map_p_of_equiv J (Equiv.prodPUnit (G × γ)).symm (xc, ())
    simp [hsnd, hcond]
  rw [hA, hB, hI] at hadm
  linarith

end GroupHelpers

end Helpers

/-! ## Section 2: Doubling of `Q`-Linear Combinations, Symmetric Masks, Dyadic Sums, and Masking -/

section MasksAndDoubling

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Doubling bound for any `ℤ`-linear combination of independent copies of `Q = X + Y`
    that has at least one coefficient equal to `1`:
    `H(U + U') - H(U) ≤ D + (H(U) - h) / b`. -/
theorem doubling_of_Q_linComb {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {k : ℕ} (c : Fin k → ℤ) (j₀ : Fin k) (hj₀ : c j₀ = 1) :
    let Q := ctx.X.convAdd ctx.Y
    let U := (FinLaw.pi (fun _ : Fin k => Q)).map (fun q => ∑ j : Fin k, c j • q j)
    shannonH (U.convAdd U) - shannonH U ≤ ctx.D + (shannonH U - ctx.h) / b := by
  intro Q U
  -- Duplicate coefficients across two opposite-assignment blocks: n = 2 * k, r = 1
  let eIdx : Fin k × Bool ≃ Fin (2 * k) :=
    (Equiv.prodComm (Fin k) Bool).trans
      ((Equiv.prodCongr (Fintype.equivFinOfCardEq (by simp : Fintype.card Bool = 2)) (Equiv.refl _)).trans
        finProdFinEquiv)
  let assign : Fin (2 * k) → Bool := fun t => !(eIdx.symm t).2
  let M : Fin 1 → Fin (2 * k) → ℤ := fun _ t => c (eIdx.symm t).1
  let piv : Fin 1 ↪ Fin (2 * k) :=
    ⟨fun _ => eIdx (j₀, false), fun a b _ => Subsingleton.elim a b⟩
  have hpiv : ∀ j l : Fin 1, M j (piv l) = if j = l then 1 else 0 := by
    intro j l
    have hjl : j = l := Subsingleton.elim j l
    subst hjl
    simp only [↓reduceIte]
    change c (eIdx.symm (eIdx (j₀, false))).1 = 1
    rw [eIdx.symm_apply_apply]
    exact hj₀
  have hproj := projection_estimate ctx assign M piv hpiv
  dsimp only at hproj
  set colX : Fin (2 * k) → FinLaw G := fun i => if assign i then ctx.X else ctx.Y
  set colY : Fin (2 * k) → FinLaw G := fun i => if assign i then ctx.Y else ctx.X
  set Ω : FinLaw ((Fin (2 * k) → G) × (Fin (2 * k) → G)) := (FinLaw.pi colX).prod (FinLaw.pi colY)
  set P : ((Fin (2 * k) → G) × (Fin (2 * k) → G)) → (Fin 1 → G) := fun xy j => linComb (M j) xy.1
  set P' : ((Fin (2 * k) → G) × (Fin (2 * k) → G)) → (Fin 1 → G) := fun xy j => linComb (M j) xy.2
  -- Identify the laws of P 0, P' 0, and (P + P') 0
  have hHP : shannonH (Ω.map P) = shannonH U := by
    -- Ω.map P is bijective with (FinLaw.pi colX).map (fun x => linComb (M 0) x)
    have h1 : shannonH (Ω.map P) = shannonH ((FinLaw.pi colX).map (fun x => linComb (M 0) x)) := by
      have hfst : Ω.map Prod.fst = FinLaw.pi colX := FinLaw.prod_fst _ _
      have hcomp : Ω.map (fun xy => linComb (M 0) xy.1) =
          (FinLaw.pi colX).map (fun x => linComb (M 0) x) := by
        rw [← hfst, FinLaw.map_comp]; rfl
      rw [← hcomp]
      exact shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
        (fun _ => rfl) (fun _ => funext (fun j => by rw [Subsingleton.elim j 0]))
    rw [h1]
    -- Reindex Fin (2 * k) along eIdx.symm to Fin k × Bool
    have hre : (FinLaw.pi colX).map (fun x (jb : Fin k × Bool) => x (eIdx jb)) =
        FinLaw.pi (fun jb : Fin k × Bool => if !jb.2 then ctx.X else ctx.Y) :=
      pi_map_reindex eIdx.symm (fun jb : Fin k × Bool => if !jb.2 then ctx.X else ctx.Y)
    -- Split Fin k × Bool into (Fin k → G) × (Fin k → G) (false gets X, true gets Y)
    let eSplit : (Fin k × Bool → G) ≃ (Fin k → G) × (Fin k → G) :=
      { toFun := fun v => (fun j => v (j, false), fun j => v (j, true))
        invFun := fun xy jb => if jb.2 then xy.2 jb.1 else xy.1 jb.1
        left_inv := fun v => funext fun ⟨j, b⟩ => by cases b <;> rfl
        right_inv := fun ⟨x, y⟩ => Prod.ext rfl rfl }
    have hsp : (FinLaw.pi (fun jb : Fin k × Bool => if !jb.2 then ctx.X else ctx.Y)).map eSplit =
        (FinLaw.pi (fun _ : Fin k => ctx.X)).prod (FinLaw.pi (fun _ : Fin k => ctx.Y)) := by
      ext ⟨x, y⟩
      rw [FinLaw.map_p_of_equiv]
      simp only [FinLaw.pi, FinLaw.prod, Fintype.prod_prod_type, Fintype.prod_bool,
        Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, eSplit,
        Equiv.coe_fn_symm_mk]
      rw [Finset.prod_mul_distrib, mul_comm]
    have hlaw : (FinLaw.pi colX).map (fun x => linComb (M 0) x) = U := by
      have hfn : (fun x : Fin (2 * k) → G => linComb (M 0) x) =
          (fun xy : (Fin k → G) × (Fin k → G) => ∑ j : Fin k, c j • (xy.1 j + xy.2 j)) ∘
            (eSplit ∘ fun x (jb : Fin k × Bool) => x (eIdx jb)) := by
        funext x
        dsimp only [Function.comp_apply, linComb, M, eSplit]
        rw [← Fintype.sum_equiv eIdx (fun jb : Fin k × Bool => c jb.1 • x (eIdx jb))
          (fun t : Fin (2 * k) => c (eIdx.symm t).1 • x t) (fun jb => by simp)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Fintype.sum_bool, smul_add, add_comm]
        rfl
      rw [hfn, ← FinLaw.map_comp, ← FinLaw.map_comp, hre, hsp]
      have hq := pi_prod_map_add (fun _ : Fin k => ctx.X) (fun _ : Fin k => ctx.Y)
      change (((FinLaw.pi (fun _ : Fin k => ctx.X)).prod (FinLaw.pi (fun _ : Fin k => ctx.Y))).map
        ((fun q : Fin k → G => ∑ j : Fin k, c j • q j) ∘ (fun xy j => xy.1 j + xy.2 j))) = U
      rw [← FinLaw.map_comp, hq]
    rw [hlaw]
  have hHP' : shannonH (Ω.map P') = shannonH U := by
    have h1 : shannonH (Ω.map P') = shannonH ((FinLaw.pi colY).map (fun y => linComb (M 0) y)) := by
      have hsnd : Ω.map Prod.snd = FinLaw.pi colY := FinLaw.prod_snd _ _
      have hcomp : Ω.map (fun xy => linComb (M 0) xy.2) =
          (FinLaw.pi colY).map (fun y => linComb (M 0) y) := by
        rw [← hsnd, FinLaw.map_comp]; rfl
      rw [← hcomp]
      exact shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
        (fun _ => rfl) (fun _ => funext (fun j => by rw [Subsingleton.elim j 0]))
    rw [h1]
    have hre : (FinLaw.pi colY).map (fun y (jb : Fin k × Bool) => y (eIdx jb)) =
        FinLaw.pi (fun jb : Fin k × Bool => if !jb.2 then ctx.Y else ctx.X) :=
      pi_map_reindex eIdx.symm (fun jb : Fin k × Bool => if !jb.2 then ctx.Y else ctx.X)
    let eSplit : (Fin k × Bool → G) ≃ (Fin k → G) × (Fin k → G) :=
      { toFun := fun v => (fun j => v (j, true), fun j => v (j, false))
        invFun := fun xy jb => if jb.2 then xy.1 jb.1 else xy.2 jb.1
        left_inv := fun v => funext fun ⟨j, b⟩ => by cases b <;> rfl
        right_inv := fun ⟨x, y⟩ => Prod.ext rfl rfl }
    have hsp : (FinLaw.pi (fun jb : Fin k × Bool => if !jb.2 then ctx.Y else ctx.X)).map eSplit =
        (FinLaw.pi (fun _ : Fin k => ctx.X)).prod (FinLaw.pi (fun _ : Fin k => ctx.Y)) := by
      ext ⟨x, y⟩
      rw [FinLaw.map_p_of_equiv]
      simp only [FinLaw.pi, FinLaw.prod, Fintype.prod_prod_type, Fintype.prod_bool,
        Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, eSplit,
        Equiv.coe_fn_symm_mk]
      rw [Finset.prod_mul_distrib]
    have hlaw : (FinLaw.pi colY).map (fun y => linComb (M 0) y) = U := by
      have hfn : (fun y : Fin (2 * k) → G => linComb (M 0) y) =
          (fun xy : (Fin k → G) × (Fin k → G) => ∑ j : Fin k, c j • (xy.1 j + xy.2 j)) ∘
            (eSplit ∘ fun y (jb : Fin k × Bool) => y (eIdx jb)) := by
        funext y
        dsimp only [Function.comp_apply, linComb, M, eSplit]
        rw [← Fintype.sum_equiv eIdx (fun jb : Fin k × Bool => c jb.1 • y (eIdx jb))
          (fun t : Fin (2 * k) => c (eIdx.symm t).1 • y t) (fun jb => by simp)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Fintype.sum_bool, smul_add]
        rfl
      rw [hfn, ← FinLaw.map_comp, ← FinLaw.map_comp, hre, hsp]
      have hq := pi_prod_map_add (fun _ : Fin k => ctx.X) (fun _ : Fin k => ctx.Y)
      change (((FinLaw.pi (fun _ : Fin k => ctx.X)).prod (FinLaw.pi (fun _ : Fin k => ctx.Y))).map
        ((fun q : Fin k → G => ∑ j : Fin k, c j • q j) ∘ (fun xy j => xy.1 j + xy.2 j))) = U
      rw [← FinLaw.map_comp, hq]
    rw [hlaw]
  have hHPP' : shannonH (Ω.map (fun xy => P xy + P' xy)) = shannonH (U.convAdd U) := by
    have h1 : shannonH (Ω.map (fun xy => P xy + P' xy)) =
        shannonH (Ω.map (fun xy => linComb (M 0) (fun t => xy.1 t + xy.2 t))) := by
      have hlin : (fun xy : (Fin (2 * k) → G) × (Fin (2 * k) → G) => (P xy + P' xy) 0) =
          fun xy => linComb (M 0) (fun t => xy.1 t + xy.2 t) := by
        funext xy; exact (linComb_add (M 0) xy.1 xy.2).symm
      rw [← hlin]
      exact shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
        (fun _ => rfl) (fun _ => funext (fun j => by rw [Subsingleton.elim j 0]))
    rw [h1]
    have hQlaw : Ω.map (fun xy t => xy.1 t + xy.2 t) = FinLaw.pi (fun _ : Fin (2 * k) => Q) := by
      have h := pi_prod_map_add colX colY
      have hcolQ : (fun t : Fin (2 * k) => (colX t).convAdd (colY t)) = fun _ => Q := by
        funext t; dsimp only [colX, colY, Q]
        cases assign t
        · simp [FinLaw.convAdd_comm]
        · simp
      rwa [hcolQ] at h
    have hcomp : Ω.map (fun xy => linComb (M 0) (fun t => xy.1 t + xy.2 t)) =
        (FinLaw.pi (fun _ : Fin (2 * k) => Q)).map (fun q => linComb (M 0) q) := by
      rw [← hQlaw, FinLaw.map_comp]; rfl
    rw [hcomp]
    have hre : (FinLaw.pi (fun _ : Fin (2 * k) => Q)).map (fun q (jb : Fin k × Bool) => q (eIdx jb)) =
        FinLaw.pi (fun _ : Fin k × Bool => Q) := by
      exact pi_map_reindex eIdx.symm (fun _ => Q)
    let eSplit : (Fin k × Bool → G) ≃ (Fin k → G) × (Fin k → G) :=
      { toFun := fun v => (fun j => v (j, false), fun j => v (j, true))
        invFun := fun xy jb => if jb.2 then xy.2 jb.1 else xy.1 jb.1
        left_inv := fun v => funext fun ⟨j, b⟩ => by cases b <;> rfl
        right_inv := fun ⟨x, y⟩ => Prod.ext rfl rfl }
    have hsp : (FinLaw.pi (fun _ : Fin k × Bool => Q)).map eSplit =
        (FinLaw.pi (fun _ : Fin k => Q)).prod (FinLaw.pi (fun _ : Fin k => Q)) := by
      ext ⟨x, y⟩
      rw [FinLaw.map_p_of_equiv]
      simp only [FinLaw.pi, FinLaw.prod, Fintype.prod_prod_type, Fintype.prod_bool,
        eSplit, Equiv.coe_fn_symm_mk, ↓reduceIte, Bool.false_eq_true]
      rw [Finset.prod_mul_distrib, mul_comm]
    have hlaw : (FinLaw.pi (fun _ : Fin (2 * k) => Q)).map (fun q => linComb (M 0) q) =
        U.convAdd U := by
      have hfn : (fun q : Fin (2 * k) → G => linComb (M 0) q) =
          (fun xy : (Fin k → G) × (Fin k → G) =>
            (∑ j : Fin k, c j • xy.1 j) + ∑ j : Fin k, c j • xy.2 j) ∘
            (eSplit ∘ fun q (jb : Fin k × Bool) => q (eIdx jb)) := by
        funext q
        dsimp only [Function.comp_apply, linComb, M, eSplit]
        rw [← Fintype.sum_equiv eIdx (fun jb : Fin k × Bool => c jb.1 • q (eIdx jb))
          (fun t : Fin (2 * k) => c (eIdx.symm t).1 • q t) (fun jb => by simp)]
        rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Fintype.sum_bool, add_comm]
        rfl
      rw [hfn, ← FinLaw.map_comp, ← FinLaw.map_comp, hre, hsp]
      exact prod_map_add (FinLaw.pi (fun _ : Fin k => Q)) (FinLaw.pi (fun _ : Fin k => Q))
        (fun x => ∑ j : Fin k, c j • x j) (fun y => ∑ j : Fin k, c j • y j)
    rw [hlaw]
  have hI_nn : 0 ≤ condMutInfo (Ω.map (fun xy =>
      (((fun j => linComb (M j) xy.1, fun j => linComb (M j) xy.2),
        fun i => xy.1 i + xy.2 i),
       (fun j => linComb (M j) xy.1) + (fun j => linComb (M j) xy.2)))) :=
    condMutInfo_nonneg _
  rw [hHP, hHP', hHPP'] at hproj
  simp only [Nat.cast_one, one_mul, add_self_div_two] at hproj
  linarith

/-- Iterated `2^r`-fold doubling bound for any `ℤ`-linear combination of `Q` with a coefficient `1`. -/
theorem doubling_pow_of_Q_linComb {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {k : ℕ} (c : Fin k → ℤ) (j₀ : Fin k) (hj₀ : c j₀ = 1) (r : ℕ) :
    let Q := ctx.X.convAdd ctx.Y
    let U := (FinLaw.pi (fun _ : Fin k => Q)).map (fun q => ∑ j : Fin k, c j • q j)
    1 + (shannonH (convPow U (2 ^ r)) - ctx.h) / (b * ctx.D) ≤
      (1 + 1 / b) ^ r * (1 + (shannonH U - ctx.h) / (b * ctx.D)) := by
  intro Q U
  have hbpos : 0 < b := ctx.b_pos
  have hDpos : 0 < ctx.D := ctx.D_pos
  have hbDpos : 0 < b * ctx.D := mul_pos hbpos hDpos
  induction r with
  | zero =>
    simp [convPow_one]
  | succ r ih =>
    -- convPow U (2 ^ r) is itself a ℤ-linear combination of 2^r * k copies of Q with a coeff 1!
    have hstep : shannonH ((convPow U (2 ^ r)).convAdd (convPow U (2 ^ r))) -
        shannonH (convPow U (2 ^ r)) ≤ ctx.D + (shannonH (convPow U (2 ^ r)) - ctx.h) / b := by
      let c' : Fin (2 ^ r * k) → ℤ := fun t => c (finProdFinEquiv.symm t).2
      let j₀' : Fin (2 ^ r * k) := finProdFinEquiv (⟨0, by positivity⟩, j₀)
      have hj₀' : c' j₀' = 1 := by
        change c (finProdFinEquiv.symm (finProdFinEquiv (⟨0, by positivity⟩, j₀))).2 = 1
        rw [finProdFinEquiv.symm_apply_apply]
        exact hj₀
      have hU' : (FinLaw.pi (fun _ : Fin (2 ^ r * k) => Q)).map
            (fun q => ∑ t : Fin (2 ^ r * k), c' t • q t) = convPow U (2 ^ r) := by
        let e : Fin (2 ^ r * k) ≃ Fin (2 ^ r) × Fin k := finProdFinEquiv.symm
        have hre : (FinLaw.pi (fun _ : Fin (2 ^ r * k) => Q)).map
              (fun q (p : Fin (2 ^ r) × Fin k) => q (finProdFinEquiv p)) =
            FinLaw.pi (fun _ : Fin (2 ^ r) × Fin k => Q) :=
          pi_map_reindex e (fun _ => Q)
        let eCur : (Fin (2 ^ r) × Fin k → G) ≃ (Fin (2 ^ r) → Fin k → G) :=
          Equiv.curry (Fin (2 ^ r)) (Fin k) G
        have hcur : (FinLaw.pi (fun _ : Fin (2 ^ r) × Fin k => Q)).map eCur =
            FinLaw.pi (fun _ : Fin (2 ^ r) => FinLaw.pi (fun _ : Fin k => Q)) := by
          ext g
          rw [FinLaw.map_p_of_equiv]
          simp only [FinLaw.pi, eCur, Fintype.prod_prod_type]
          rfl
        have hfn : (fun q : Fin (2 ^ r * k) → G => ∑ t : Fin (2 ^ r * k), c' t • q t) =
            (fun m : Fin (2 ^ r) → G => ∑ a : Fin (2 ^ r), m a) ∘
              ((fun g (a : Fin (2 ^ r)) => ∑ j : Fin k, c j • g a j) ∘
                (eCur ∘ fun q (p : Fin (2 ^ r) × Fin k) => q (finProdFinEquiv p))) := by
          funext q
          dsimp only [Function.comp_apply, c', eCur]
          rw [← Fintype.sum_equiv finProdFinEquiv
            (fun p : Fin (2 ^ r) × Fin k => c p.2 • q (finProdFinEquiv p))
            (fun t : Fin (2 ^ r * k) => c (finProdFinEquiv.symm t).2 • q t)
            (fun p => by rw [finProdFinEquiv.symm_apply_apply])]
          rw [Fintype.sum_prod_type]
          rfl
        rw [hfn, ← FinLaw.map_comp, ← FinLaw.map_comp, ← FinLaw.map_comp, hre, hcur]
        have hcw := pi_map_coordwise (fun _ : Fin (2 ^ r) => FinLaw.pi (fun _ : Fin k => Q))
          (fun _ (v : Fin k → G) => ∑ j : Fin k, c j • v j)
        rw [hcw, pi_sum_eq_convPow]
        simp [U]
      have hdbl := doubling_of_Q_linComb ctx c' j₀' hj₀'
      dsimp only at hdbl
      rwa [hU'] at hdbl
    have hpow : convPow U (2 ^ (r + 1)) = (convPow U (2 ^ r)).convAdd (convPow U (2 ^ r)) := by
      rw [pow_succ, mul_two, convPow_add]
    rw [hpow]
    have hmul : 1 + (shannonH ((convPow U (2 ^ r)).convAdd (convPow U (2 ^ r))) - ctx.h) / (b * ctx.D) ≤
        (1 + 1 / b) * (1 + (shannonH (convPow U (2 ^ r)) - ctx.h) / (b * ctx.D)) := by
      have hnum : shannonH ((convPow U (2 ^ r)).convAdd (convPow U (2 ^ r))) - ctx.h ≤
          ctx.D + (1 + 1 / b) * (shannonH (convPow U (2 ^ r)) - ctx.h) := by
        have : (1 + 1 / b) * (shannonH (convPow U (2 ^ r)) - ctx.h) =
            (shannonH (convPow U (2 ^ r)) - ctx.h) + (shannonH (convPow U (2 ^ r)) - ctx.h) / b := by ring
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hbDpos)
      have heq : 1 + (ctx.D + (1 + 1 / b) * (shannonH (convPow U (2 ^ r)) - ctx.h)) / (b * ctx.D) =
          (1 + 1 / b) * (1 + (shannonH (convPow U (2 ^ r)) - ctx.h) / (b * ctx.D)) := by
        field_simp [ne_of_gt hbpos, ne_of_gt hDpos]; ring
      linarith
    have h1b : 0 ≤ 1 + 1 / b := by positivity
    calc 1 + (shannonH ((convPow U (2 ^ r)).convAdd (convPow U (2 ^ r))) - ctx.h) / (b * ctx.D)
        ≤ (1 + 1 / b) * (1 + (shannonH (convPow U (2 ^ r)) - ctx.h) / (b * ctx.D)) := hmul
      _ ≤ (1 + 1 / b) * ((1 + 1 / b) ^ r * (1 + (shannonH U - ctx.h) / (b * ctx.D))) :=
          mul_le_mul_of_nonneg_left ih h1b
      _ = (1 + 1 / b) ^ (r + 1) * (1 + (shannonH U - ctx.h) / (b * ctx.D)) := by
          rw [pow_succ]; ring

/-- Symmetric noise mask `N_s = convPow (Q - Q') (2^(s-2))` for `s ≥ 2`. -/
noncomputable def symMask (Q : FinLaw G) (s : ℕ) : FinLaw G :=
  convPow (Q.convSub Q) (2 ^ (s - 2))

lemma symMask_neg (Q : FinLaw G) (s : ℕ) : (symMask Q s).neg = symMask Q s := by
  unfold symMask
  rw [convPow_neg]
  congr 1
  rw [FinLaw.convSub_eq_convAdd_neg, neg_convAdd, FinLaw.neg_neg, FinLaw.convAdd_comm]

lemma symMask_succ (Q : FinLaw G) {s : ℕ} (hs : 2 ≤ s) :
    symMask Q (s + 1) = (symMask Q s).convAdd (symMask Q s) := by
  unfold symMask
  have heq : s + 1 - 2 = (s - 2) + 1 := by omega
  rw [heq, pow_succ, mul_two, convPow_add]

lemma symMask_eq_convAdd_pow (Q : FinLaw G) (s : ℕ) :
    symMask Q s = (convPow Q (2 ^ (s - 2))).convAdd (convPow Q.neg (2 ^ (s - 2))) := by
  unfold symMask
  induction (2 ^ (s - 2)) with
  | zero => simp [convPow_zero, convAdd_dirac_zero]
  | succ n ih =>
    rw [convPow_succ, convPow_succ, convPow_succ, ih, FinLaw.convSub_eq_convAdd_neg]
    calc ((convPow Q n).convAdd (convPow Q.neg n)).convAdd (Q.convAdd Q.neg)
        = (convPow Q n).convAdd ((convPow Q.neg n).convAdd (Q.convAdd Q.neg)) := convAdd_assoc _ _ _
      _ = (convPow Q n).convAdd (Q.convAdd ((convPow Q.neg n).convAdd Q.neg)) := by
          congr 1
          rw [← convAdd_assoc, FinLaw.convAdd_comm (convPow Q.neg n) Q, convAdd_assoc]
      _ = ((convPow Q n).convAdd Q).convAdd ((convPow Q.neg n).convAdd Q.neg) :=
          (convAdd_assoc _ _ _).symm

lemma symMask_mono (Q : FinLaw G) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    shannonH (symMask Q s₁) ≤ shannonH (symMask Q s₂) :=
  shannonH_convPow_mono (Q.convSub Q) (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right h 2))

lemma symMask_ge_Q (Q : FinLaw G) (s : ℕ) :
    shannonH Q ≤ shannonH (symMask Q s) := by
  rw [symMask_eq_convAdd_pow]
  have h1 : 1 ≤ 2 ^ (s - 2) := Nat.one_le_pow _ _ (by omega)
  have h2 := shannonH_convPow_mono Q h1
  rw [convPow_one] at h2
  exact h2.trans (shannonH_le_convAdd_left _ _)

/-- Base case `s = 2`: `H(Q - Q') - h ≤ (3 + 2/b) D` via Ruzsa triangle + Lemma 4.1. -/
theorem symMask_two_entropy {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) :
    let Q := ctx.X.convAdd ctx.Y
    shannonH (symMask Q 2) - ctx.h ≤ (3 + 2 / b) * ctx.D := by
  intro Q
  -- Step 1: Ruzsa triangle gives (H(X - X') + H(Y - Y')) / 2 - h ≤ 2 D
  have hXtri := ruzsa_triangle_indep ctx.X ctx.X ctx.Y.neg
  have hYtri := ruzsa_triangle_indep ctx.Y ctx.Y ctx.X.neg
  rw [FinLaw.convSub_eq_convAdd_neg ctx.X ctx.Y.neg, FinLaw.neg_neg, shannonH_neg] at hXtri
  rw [FinLaw.convSub_eq_convAdd_neg ctx.Y ctx.X.neg, FinLaw.neg_neg, shannonH_neg,
    FinLaw.convAdd_comm ctx.Y ctx.X] at hYtri
  have hHQ : shannonH Q = ctx.h + ctx.D := by
    unfold Q ExtremalCtx.h ExtremalCtx.D ruzsaSum; ring
  have hz_le : (shannonH (ctx.X.convSub ctx.X) + shannonH (ctx.Y.convSub ctx.Y)) / 2 - ctx.h ≤
      2 * ctx.D := by
    unfold ExtremalCtx.h at *
    linarith
  -- Step 2: Lemma 4.1 with n = 2, r = 1, assign = [true, true], M = [[1, -1]], piv = 0
  let assign : Fin 2 → Bool := fun _ => true
  let M : Fin 1 → Fin 2 → ℤ := fun _ i => if i = 0 then 1 else -1
  let piv : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩
  have hpiv : ∀ j l : Fin 1, M j (piv l) = if j = l then 1 else 0 := by
    intro j l; rw [Subsingleton.elim j l]; simp only [↓reduceIte]; rfl
  have hproj := projection_estimate ctx assign M piv hpiv
  dsimp only at hproj
  set Ω := (FinLaw.pi (fun _ : Fin 2 => ctx.X)).prod (FinLaw.pi (fun _ : Fin 2 => ctx.Y))
  have hpi2 : ∀ Z : FinLaw G, (FinLaw.pi (fun _ : Fin 2 => Z)).map (fun v => v 0 - v 1) =
      Z.convSub Z := by
    intro Z
    let e : (Fin 2 → G) ≃ G × G :=
      { toFun := fun v => (v 0, v 1)
        invFun := fun p i => if i = 0 then p.1 else p.2
        left_inv := fun v => funext fun i => by fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    have hme : (FinLaw.pi (fun _ : Fin 2 => Z)).map e = Z.prod Z := by
      ext ⟨a, c⟩
      rw [FinLaw.map_p_of_equiv]
      simp [FinLaw.pi, FinLaw.prod, Fin.prod_univ_two, e]
    change (FinLaw.pi (fun _ : Fin 2 => Z)).map ((fun p : G × G => p.1 - p.2) ∘ e) = _
    rw [← FinLaw.map_comp, hme]; rfl
  have hlin2 : ∀ v : Fin 2 → G, linComb (M 0) v = v 0 - v 1 := fun v => by
    simp [linComb, M, Fin.sum_univ_two, sub_eq_add_neg]
  have hHP : shannonH (Ω.map (fun xy j => linComb (M j) xy.1)) = shannonH (ctx.X.convSub ctx.X) := by
    have h1 : shannonH (Ω.map (fun xy j => linComb (M j) xy.1)) =
        shannonH (Ω.map (fun xy => xy.1 0 - xy.1 1)) :=
      shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
        (fun xy => by simp [hlin2])
        (fun xy => funext fun j => by rw [Subsingleton.elim j 0]; simp [hlin2])
    rw [h1]
    have hfst : Ω.map Prod.fst = FinLaw.pi (fun _ : Fin 2 => ctx.X) := FinLaw.prod_fst _ _
    have hcomp : Ω.map (fun xy => xy.1 0 - xy.1 1) =
        (FinLaw.pi (fun _ : Fin 2 => ctx.X)).map (fun v => v 0 - v 1) := by
      rw [← hfst, FinLaw.map_comp]; rfl
    rw [hcomp, hpi2]
  have hHP' : shannonH (Ω.map (fun xy j => linComb (M j) xy.2)) = shannonH (ctx.Y.convSub ctx.Y) := by
    have h1 : shannonH (Ω.map (fun xy j => linComb (M j) xy.2)) =
        shannonH (Ω.map (fun xy => xy.2 0 - xy.2 1)) :=
      shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
        (fun xy => by simp [hlin2])
        (fun xy => funext fun j => by rw [Subsingleton.elim j 0]; simp [hlin2])
    rw [h1]
    have hsnd : Ω.map Prod.snd = FinLaw.pi (fun _ : Fin 2 => ctx.Y) := FinLaw.prod_snd _ _
    have hcomp : Ω.map (fun xy => xy.2 0 - xy.2 1) =
        (FinLaw.pi (fun _ : Fin 2 => ctx.Y)).map (fun v => v 0 - v 1) := by
      rw [← hsnd, FinLaw.map_comp]; rfl
    rw [hcomp, hpi2]
  have hHPP' : shannonH (Ω.map (fun xy => (fun j => linComb (M j) xy.1) + (fun j => linComb (M j) xy.2))) =
      shannonH (symMask Q 2) := by
    have h1 : shannonH (Ω.map (fun xy => (fun j => linComb (M j) xy.1) + (fun j => linComb (M j) xy.2))) =
        shannonH (Ω.map (fun xy => (xy.1 0 + xy.2 0) - (xy.1 1 + xy.2 1))) :=
      shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
        (fun xy => by simp [hlin2]; abel)
        (fun xy => funext fun j => by rw [Subsingleton.elim j 0]; simp [hlin2]; abel)
    rw [h1]
    have hQ2 : Ω.map (fun xy i => xy.1 i + xy.2 i) = FinLaw.pi (fun _ : Fin 2 => Q) :=
      pi_prod_map_add (fun _ : Fin 2 => ctx.X) (fun _ : Fin 2 => ctx.Y)
    have hcomp : Ω.map (fun xy => (xy.1 0 + xy.2 0) - (xy.1 1 + xy.2 1)) =
        (FinLaw.pi (fun _ : Fin 2 => Q)).map (fun v => v 0 - v 1) := by
      rw [← hQ2, FinLaw.map_comp]; rfl
    rw [hcomp, hpi2]
    simp [symMask, convPow_one]
  have hI_nn : 0 ≤ condMutInfo (Ω.map (fun xy =>
      (((fun j => linComb (M j) xy.1, fun j => linComb (M j) xy.2),
        fun i => xy.1 i + xy.2 i),
       (fun j => linComb (M j) xy.1) + (fun j => linComb (M j) xy.2)))) :=
    condMutInfo_nonneg _
  have hcolX : (fun i : Fin 2 => if assign i then ctx.X else ctx.Y) = fun _ => ctx.X := rfl
  have hcolY : (fun i : Fin 2 => if assign i then ctx.Y else ctx.X) = fun _ => ctx.Y := rfl
  simp only [hcolX, hcolY, Nat.cast_one, one_mul] at hproj
  rw [hHP, hHP', hHPP'] at hproj
  have hbpos : 0 < b := ctx.b_pos
  have hdiv : ((shannonH (ctx.X.convSub ctx.X) + shannonH (ctx.Y.convSub ctx.Y)) / 2 - ctx.h) / b ≤
      (2 * ctx.D) / b := div_le_div_of_nonneg_right hz_le (le_of_lt hbpos)
  have hrew : (3 + 2 / b) * ctx.D = ctx.D + 2 * ctx.D + (2 * ctx.D) / b := by ring
  linarith

/-- Growth bound for `N_s` (`s ≥ 2`): `a_s := 1 + (H(N_s) - h) / (b D) ≤ (1 + 1/b)^(s+1)`,
    and one-step doubling `H(N_{s+1}) - H(N_s) ≤ a_s * D`. -/
theorem symMask_entropy_bound {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {s : ℕ} (hs : 2 ≤ s) :
    let Q := ctx.X.convAdd ctx.Y
    let a_s := 1 + (shannonH (symMask Q s) - ctx.h) / (b * ctx.D)
    1 ≤ a_s ∧
    a_s ≤ (1 + 1 / b) ^ (s + 1) ∧
    shannonH (symMask Q (s + 1)) - shannonH (symMask Q s) ≤ a_s * ctx.D := by
  intro Q a_s
  have hbpos : 0 < b := ctx.b_pos
  have hDpos : 0 < ctx.D := ctx.D_pos
  have hbDpos : 0 < b * ctx.D := mul_pos hbpos hDpos
  have hHQ : shannonH Q = ctx.h + ctx.D := by
    unfold Q ExtremalCtx.h ExtremalCtx.D ruzsaSum; ring
  have ha1 : 1 ≤ a_s := by
    have hge := symMask_ge_Q Q s
    have hpos : 0 ≤ (shannonH (symMask Q s) - ctx.h) / (b * ctx.D) :=
      div_nonneg (by linarith) (le_of_lt hbDpos)
    dsimp only [a_s]; linarith
  -- Express N_2 = Q - Q' as ℤ-linear combination of 2 copies of Q with coeff 1 at index 0
  let c2 : Fin 2 → ℤ := fun i => if i = 0 then 1 else -1
  have hN2 : (FinLaw.pi (fun _ : Fin 2 => Q)).map (fun q => ∑ i : Fin 2, c2 i • q i) =
      symMask Q 2 := by
    have h := pi_signed_sum_eq_convPow Q c2 (fun i => by fin_cases i <;> simp [c2])
    have hp : (Finset.univ.filter (fun i : Fin 2 => c2 i = 1)).card = 1 := by decide
    have hn : (Finset.univ.filter (fun i : Fin 2 => c2 i = -1)).card = 1 := by decide
    rw [hp, hn, convPow_one, convPow_one, ← FinLaw.convSub_eq_convAdd_neg] at h
    simpa [symMask, convPow_one] using h
  -- Apply doubling_pow_of_Q_linComb with r = s - 2
  have hpow := doubling_pow_of_Q_linComb ctx c2 0 (by simp [c2]) (s - 2)
  dsimp only at hpow
  rw [hN2] at hpow
  have hmask_eq : convPow (symMask Q 2) (2 ^ (s - 2)) = symMask Q s := by
    unfold symMask
    simp only [Nat.sub_self, pow_zero, convPow_one]
  rw [hmask_eq] at hpow
  have hbase : 1 + (shannonH (symMask Q 2) - ctx.h) / (b * ctx.D) ≤ (1 + 1 / b) ^ 3 := by
    have h2 := symMask_two_entropy ctx
    dsimp only at h2
    have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt hbDpos)
    have hsimp : (3 + 2 / b) * ctx.D / (b * ctx.D) = 3 / b + 2 / b ^ 2 := by
      field_simp [ne_of_gt hbpos, ne_of_gt hDpos]
    rw [hsimp] at hdiv
    have hcube : (1 + 1 / b) ^ 3 - (1 + 3 / b + 2 / b ^ 2) = 1 / b ^ 2 + 1 / b ^ 3 := by ring
    have hrem : 0 ≤ 1 / b ^ 2 + 1 / b ^ 3 := by positivity
    linarith
  have ha_le : a_s ≤ (1 + 1 / b) ^ (s + 1) := by
    have h1b : 0 ≤ (1 + 1 / b) ^ (s - 2) := by positivity
    calc a_s ≤ (1 + 1 / b) ^ (s - 2) * (1 + (shannonH (symMask Q 2) - ctx.h) / (b * ctx.D)) := hpow
      _ ≤ (1 + 1 / b) ^ (s - 2) * (1 + 1 / b) ^ 3 := mul_le_mul_of_nonneg_left hbase h1b
      _ = (1 + 1 / b) ^ (s + 1) := by
          rw [← pow_add]; congr 1; omega
  -- One-step doubling H(N_{s+1}) - H(N_s) ≤ a_s * D
  have hstep : shannonH (symMask Q (s + 1)) - shannonH (symMask Q s) ≤ a_s * ctx.D := by
    rw [symMask_succ Q hs]
    let cs : Fin (2 ^ (s - 1)) → ℤ := fun i => if i.val < 2 ^ (s - 2) then 1 else -1
    have hpos_idx : 0 < 2 ^ (s - 1) := by positivity
    have h0_lt : 0 < 2 ^ (s - 2) := by positivity
    have hNs : (FinLaw.pi (fun _ : Fin (2 ^ (s - 1)) => Q)).map
          (fun q => ∑ i : Fin (2 ^ (s - 1)), cs i • q i) = symMask Q s := by
      have h := pi_signed_sum_eq_convPow Q cs (fun i => by dsimp only [cs]; split_ifs <;> simp)
      have hhalf : 2 ^ (s - 1) = 2 ^ (s - 2) + 2 ^ (s - 2) := by
        have : s - 1 = (s - 2) + 1 := by omega
        rw [this, pow_succ, mul_two]
      have hcp : (Finset.univ.filter (fun i : Fin (2 ^ (s - 1)) => cs i = 1)).card = 2 ^ (s - 2) := by
        have hfilt : Finset.univ.filter (fun i : Fin (2 ^ (s - 1)) => cs i = 1) =
            Finset.univ.image (fun j : Fin (2 ^ (s - 2)) => (⟨j.val, by omega⟩ : Fin (2 ^ (s - 1)))) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cs]
          constructor
          · intro hi
            have hlt : i.val < 2 ^ (s - 2) := by by_contra hge; simp [hge] at hi
            exact ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; simp [j.isLt]
        have hinj : Function.Injective (fun j : Fin (2 ^ (s - 2)) =>
            (⟨j.val, by omega⟩ : Fin (2 ^ (s - 1)))) := fun a b hab =>
          Fin.ext (by simpa using congrArg Fin.val hab)
        rw [hfilt, Finset.card_image_of_injective Finset.univ hinj,
          Finset.card_univ, Fintype.card_fin]
      have hcn : (Finset.univ.filter (fun i : Fin (2 ^ (s - 1)) => cs i = -1)).card = 2 ^ (s - 2) := by
        have hfilt : Finset.univ.filter (fun i : Fin (2 ^ (s - 1)) => cs i = -1) =
            Finset.univ.image (fun j : Fin (2 ^ (s - 2)) =>
              (⟨2 ^ (s - 2) + j.val, by omega⟩ : Fin (2 ^ (s - 1)))) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cs]
          constructor
          · intro hi
            have hge : ¬ i.val < 2 ^ (s - 2) := by intro hlt; simp [hlt] at hi
            exact ⟨⟨i.val - 2 ^ (s - 2), by omega⟩, Fin.ext (by dsimp only; omega)⟩
          · rintro ⟨j, rfl⟩
            have hnot : ¬ (2 ^ (s - 2) + j.val < 2 ^ (s - 2)) := by omega
            simp [hnot]
        have hinj : Function.Injective (fun j : Fin (2 ^ (s - 2)) =>
            (⟨2 ^ (s - 2) + j.val, by omega⟩ : Fin (2 ^ (s - 1)))) := by
          intro a b hab
          have hval : 2 ^ (s - 2) + a.val = 2 ^ (s - 2) + b.val := congrArg Fin.val hab
          exact Fin.ext (by omega)
        rw [hfilt, Finset.card_image_of_injective Finset.univ hinj,
          Finset.card_univ, Fintype.card_fin]
      rw [hcp, hcn, ← symMask_eq_convAdd_pow] at h
      exact h
    have hdbl := doubling_of_Q_linComb ctx cs ⟨0, hpos_idx⟩ (by simp [cs, h0_lt])
    dsimp only at hdbl
    rw [hNs] at hdbl
    have heq : a_s * ctx.D = ctx.D + (shannonH (symMask Q s) - ctx.h) / b := by
      dsimp only [a_s]
      field_simp [ne_of_gt hbpos, ne_of_gt hDpos]
    linarith
  exact ⟨ha1, ha_le, hstep⟩

/-- Doubling without division: for symmetric `N` with `H(N + N') - H(N) ≤ δ`,
    `H(N + 2 • N') ≤ H(N) + 3 δ`. -/
lemma shannonH_self_add_two_smul_le (N : FinLaw G) (hneg : N.neg = N) {δ : ℝ}
    (hδ : shannonH (N.convAdd N) - shannonH N ≤ δ) :
    shannonH (N.convAdd (N.map (fun x => (2 : ℕ) • x))) ≤ shannonH N + 3 * δ := by
  let J : FinLaw (G × G) := (N.prod N).map (fun p => (p.1 + p.2, -p.2))
  have htri := ruzsa_triangle J N
  have hdiff : J.map (fun ab => ab.1 - ab.2) = N.convAdd (N.map (fun x => (2 : ℕ) • x)) := by
    unfold J
    rw [FinLaw.map_comp]
    have hfn : ((fun ab : G × G => ab.1 - ab.2) ∘ fun p : G × G => (p.1 + p.2, -p.2)) =
        fun p => p.1 + (2 : ℕ) • p.2 := by
      funext p; dsimp only [Function.comp_apply]; rw [two_nsmul]; abel
    rw [hfn]
    have hp := prod_map_add N N id (fun x => (2 : ℕ) • x)
    rwa [FinLaw.map_id] at hp
  have hfst : J.fst = N.convAdd N := by
    unfold J FinLaw.fst FinLaw.convAdd; rw [FinLaw.map_comp]; rfl
  have hsnd : J.snd = N := by
    unfold J FinLaw.snd; rw [FinLaw.map_comp]
    have h1 : (N.prod N).map (Prod.snd ∘ fun p : G × G => (p.1 + p.2, -p.2)) =
        ((N.prod N).map Prod.snd).neg := by
      unfold FinLaw.neg; rw [FinLaw.map_comp]; rfl
    rw [h1, show (N.prod N).map Prod.snd = N from FinLaw.prod_snd N N, hneg]
  rw [hdiff, hfst, hsnd, FinLaw.convSub_eq_convAdd_neg, FinLaw.convSub_eq_convAdd_neg, hneg] at htri
  have hsub := submodularity_convolution N N N
  linarith

/-- Step bound for dyadic sums without division: if `S = N + W`, then
    `H(N + 2 • S) ≤ H(S) + 3 δ`. -/
lemma shannonH_convAdd_two_smul_le (N W : FinLaw G) (hneg : N.neg = N) {δ : ℝ}
    (hδ : shannonH (N.convAdd N) - shannonH N ≤ δ) :
    shannonH (N.convAdd ((N.convAdd W).map (fun x => (2 : ℕ) • x))) ≤
      shannonH (N.convAdd W) + 3 * δ := by
  let f : G →+ G := AddMonoidHom.mk' (fun x : G => (2 : ℕ) • x) (fun a b => smul_add 2 a b)
  have hsub := submodularity_convolution (N.map f) (W.map f) N
  have hdp := shannonH_map_convAdd_sub_le f N W
  have hself := shannonH_self_add_two_smul_le N hneg hδ
  have hmap : (N.convAdd W).map f = (N.map f).convAdd (W.map f) := map_convAdd_addHom f N W
  rw [← hmap, FinLaw.convAdd_comm ((N.convAdd W).map f) N, FinLaw.convAdd_comm (N.map f) N] at hsub
  change shannonH (N.convAdd ((N.convAdd W).map f)) - shannonH ((N.convAdd W).map f) ≤
      shannonH (N.convAdd (N.map f)) - shannonH (N.map f) at hsub
  have hf_eq1 : (N.convAdd W).map f = (N.convAdd W).map (fun x => (2 : ℕ) • x) := rfl
  have hf_eq2 : N.map f = N.map (fun x => (2 : ℕ) • x) := rfl
  rw [hf_eq1, hf_eq2] at hsub hdp
  linarith

/-- Dyadic sum `∑_{j=0}^{K-1} 2^j • N_j` of `K` independent copies of `N`. -/
noncomputable def uhDyadicSum (N : FinLaw G) (K : ℕ) : FinLaw G :=
  (FinLaw.pi (fun _ : Fin K => N)).map (fun v => ∑ j : Fin K, (2 ^ j.val) • v j)

lemma uhDyadicSum_neg (N : FinLaw G) (hneg : N.neg = N) (K : ℕ) :
    (uhDyadicSum N K).neg = uhDyadicSum N K := by
  unfold uhDyadicSum FinLaw.neg
  rw [FinLaw.map_comp]
  have hcoord := pi_map_coordwise (fun _ : Fin K => N) (fun _ (x : G) => -x)
  have hN : (fun _ : Fin K => N.map (fun x => -x)) = fun _ => N := by
    funext _; exact hneg
  rw [hN] at hcoord
  have hcomp : (fun x : G => -x) ∘ (fun v : Fin K → G => ∑ j : Fin K, (2 ^ j.val) • v j) =
      (fun v : Fin K → G => ∑ j : Fin K, (2 ^ j.val) • v j) ∘ (fun v j => -v j) := by
    funext v; simp [Finset.sum_neg_distrib]
  rw [hcomp, ← FinLaw.map_comp, hcoord]

lemma uhDyadicSum_one (N : FinLaw G) : uhDyadicSum N 1 = N := by
  unfold uhDyadicSum
  have hfn : (fun v : Fin 1 → G => ∑ j : Fin 1, (2 ^ j.val) • v j) = fun v => v 0 := by
    funext v; simp
  rw [hfn]
  exact pi_map_eval (fun _ : Fin 1 => N) 0

lemma uhDyadicSum_succ (N : FinLaw G) (K : ℕ) :
    uhDyadicSum N (K + 1) = N.convAdd ((uhDyadicSum N K).map (fun x => (2 : ℕ) • x)) := by
  let e : (Fin (K + 1) → G) ≃ G × (Fin K → G) :=
    { toFun := fun v => (v 0, fun j => v j.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun v => funext fun i => by refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun ⟨x, v⟩ => Prod.ext (by simp) (funext fun j => by simp) }
  have hmap_e : (FinLaw.pi (fun _ : Fin (K + 1) => N)).map e =
      N.prod (FinLaw.pi (fun _ : Fin K => N)) := by
    ext ⟨x, v⟩
    rw [FinLaw.map_p_of_equiv]
    simp only [FinLaw.pi, FinLaw.prod, e, Equiv.coe_fn_symm_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
  unfold uhDyadicSum
  have hfn : (fun v : Fin (K + 1) → G => ∑ j : Fin (K + 1), (2 ^ j.val) • v j) =
      (fun p : G × (Fin K → G) => p.1 + (2 : ℕ) • ∑ j : Fin K, (2 ^ j.val) • p.2 j) ∘ e := by
    funext v
    dsimp only [Function.comp_apply, e]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_nsmul, Fin.val_succ, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [pow_succ, mul_nsmul]; rfl
  rw [hfn, ← FinLaw.map_comp, hmap_e]
  have hp := prod_map_add N (FinLaw.pi (fun _ : Fin K => N)) (fun x => x)
    (fun v => (2 : ℕ) • ∑ j : Fin K, (2 ^ j.val) • v j)
  have hid : N.map (fun x => x) = N := FinLaw.map_id N
  rw [hid] at hp
  rw [hp, FinLaw.map_comp]
  rfl

/-- Entropy bound for dyadic sums of symmetric `N`:
    `H(∑_{j=0}^{K-1} 2^j • N_j) ≤ H(N) + 3 (K - 1) δ` for every `K ≥ 1`. -/
theorem shannonH_uhDyadicSum_le (N : FinLaw G) (hneg : N.neg = N) {δ : ℝ}
    (hδ : shannonH (N.convAdd N) - shannonH N ≤ δ) {K : ℕ} (hK : 1 ≤ K) :
    shannonH (uhDyadicSum N K) ≤ shannonH N + 3 * ((K - 1 : ℕ) : ℝ) * δ := by
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, (Nat.sub_add_cancel hK).symm⟩
  induction m with
  | zero =>
    simp [uhDyadicSum_one]
  | succ m ih =>
    rw [uhDyadicSum_succ]
    have hform : ∃ W : FinLaw G, uhDyadicSum N (m + 1) = N.convAdd W := by
      cases m with
      | zero => exact ⟨FinLaw.dirac 0, by rw [uhDyadicSum_one, convAdd_dirac_zero]⟩
      | succ m' => exact ⟨(uhDyadicSum N (m' + 1)).map (fun x => (2 : ℕ) • x), uhDyadicSum_succ N (m' + 1)⟩
    obtain ⟨W, hW⟩ := hform
    rw [hW]
    have hstep := shannonH_convAdd_two_smul_le N W hneg hδ
    rw [← hW] at hstep
    rw [← hW]
    have ihm := ih (by omega)
    simp only [Nat.add_sub_cancel] at ihm ⊢
    push_cast
    linarith

/-- Diminishing returns (submodularity of convolution along `convPow`):
    `C * (H(R + V^{*(C+1)}) - H(R + V^{*C})) ≤ H(R + V^{*C}) - H(R)`. -/
theorem submodularity_convPow (R V : FinLaw G) (C : ℕ) :
    (C : ℝ) * (shannonH ((R.convAdd (convPow V C)).convAdd V) -
      shannonH (R.convAdd (convPow V C))) ≤
    shannonH (R.convAdd (convPow V C)) - shannonH R := by
  have hdec : ∀ i : ℕ, i < C →
      shannonH ((R.convAdd (convPow V C)).convAdd V) - shannonH (R.convAdd (convPow V C)) ≤
        shannonH (R.convAdd (convPow V (i + 1))) - shannonH (R.convAdd (convPow V i)) := by
    intro i hi
    have hC : C = i + (C - i) := (Nat.add_sub_of_le (le_of_lt hi)).symm
    have hsplit : R.convAdd (convPow V C) = (R.convAdd (convPow V i)).convAdd (convPow V (C - i)) := by
      conv_lhs => rw [hC, convPow_add]
      exact (convAdd_assoc _ _ _).symm
    rw [hsplit]
    have hsub := submodularity_convolution (R.convAdd (convPow V i)) (convPow V (C - i)) V
    have hsucc : (R.convAdd (convPow V i)).convAdd V = R.convAdd (convPow V (i + 1)) := by
      rw [convPow_succ, convAdd_assoc]
    rwa [hsucc] at hsub
  have hsum : ∑ _i ∈ Finset.range C,
        (shannonH ((R.convAdd (convPow V C)).convAdd V) - shannonH (R.convAdd (convPow V C))) ≤
      ∑ i ∈ Finset.range C,
        (shannonH (R.convAdd (convPow V (i + 1))) - shannonH (R.convAdd (convPow V i))) :=
    Finset.sum_le_sum (fun i hi => hdec i (Finset.mem_range.mp hi))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun i => shannonH (R.convAdd (convPow V i))),
    convPow_zero, convAdd_dirac_zero] at hsum
  exact hsum

/-- Diminishing returns applied to a sub-sum `V = Q^{*p} - Q^{*q}` fitting `C` disjoint times
    inside `N_{s-1}` (`s ≥ 3`):
    `C * (H(V + N_s) - H(N_s)) ≤ H(N_s) - H(N_{s-1})`. -/
theorem symMask_diminishing_returns (Q : FinLaw G) {s C p q : ℕ} (hs : 3 ≤ s)
    (hp : C * p ≤ 2 ^ (s - 3)) (hq : C * q ≤ 2 ^ (s - 3)) :
    let V := (convPow Q p).convAdd (convPow Q.neg q)
    (C : ℝ) * (shannonH (V.convAdd (symMask Q s)) - shannonH (symMask Q s)) ≤
      shannonH (symMask Q s) - shannonH (symMask Q (s - 1)) := by
  intro V
  have hsplit : symMask Q (s - 1) =
      ((convPow Q (2 ^ (s - 3) - C * p)).convAdd (convPow Q.neg (2 ^ (s - 3) - C * q))).convAdd
        (convPow V C) := by
    have hsub : s - 1 - 2 = s - 3 := by omega
    rw [symMask_eq_convAdd_pow, hsub]
    have hVpow : ∀ c : ℕ, convPow V c = (convPow Q (c * p)).convAdd (convPow Q.neg (c * q)) := by
      intro c
      unfold V
      induction c with
      | zero => simp [convPow_zero, convAdd_dirac_zero]
      | succ c ih =>
        rw [convPow_succ, ih, Nat.succ_mul, Nat.succ_mul, convPow_add, convPow_add]
        calc ((convPow Q (c * p)).convAdd (convPow Q.neg (c * q))).convAdd
              ((convPow Q p).convAdd (convPow Q.neg q))
            = (convPow Q (c * p)).convAdd ((convPow Q.neg (c * q)).convAdd
                ((convPow Q p).convAdd (convPow Q.neg q))) := convAdd_assoc _ _ _
          _ = (convPow Q (c * p)).convAdd ((convPow Q p).convAdd
                ((convPow Q.neg (c * q)).convAdd (convPow Q.neg q))) := by
              congr 1; rw [← convAdd_assoc, FinLaw.convAdd_comm (convPow Q.neg (c * q)), convAdd_assoc]
          _ = ((convPow Q (c * p)).convAdd (convPow Q p)).convAdd
                ((convPow Q.neg (c * q)).convAdd (convPow Q.neg q)) := (convAdd_assoc _ _ _).symm
    rw [hVpow C]
    have hQp : convPow Q (2 ^ (s - 3)) =
        (convPow Q (2 ^ (s - 3) - C * p)).convAdd (convPow Q (C * p)) := by
      rw [← convPow_add, Nat.sub_add_cancel hp]
    have hQq : convPow Q.neg (2 ^ (s - 3)) =
        (convPow Q.neg (2 ^ (s - 3) - C * q)).convAdd (convPow Q.neg (C * q)) := by
      rw [← convPow_add, Nat.sub_add_cancel hq]
    rw [hQp, hQq]
    calc ((convPow Q (2 ^ (s - 3) - C * p)).convAdd (convPow Q (C * p))).convAdd
          ((convPow Q.neg (2 ^ (s - 3) - C * q)).convAdd (convPow Q.neg (C * q)))
        = (convPow Q (2 ^ (s - 3) - C * p)).convAdd ((convPow Q (C * p)).convAdd
            ((convPow Q.neg (2 ^ (s - 3) - C * q)).convAdd (convPow Q.neg (C * q)))) :=
          convAdd_assoc _ _ _
      _ = (convPow Q (2 ^ (s - 3) - C * p)).convAdd ((convPow Q.neg (2 ^ (s - 3) - C * q)).convAdd
            ((convPow Q (C * p)).convAdd (convPow Q.neg (C * q)))) := by
          congr 1; rw [← convAdd_assoc, FinLaw.convAdd_comm (convPow Q (C * p)), convAdd_assoc]
      _ = ((convPow Q (2 ^ (s - 3) - C * p)).convAdd (convPow Q.neg (2 ^ (s - 3) - C * q))).convAdd
            ((convPow Q (C * p)).convAdd (convPow Q.neg (C * q))) := (convAdd_assoc _ _ _).symm
  set U := (convPow Q (2 ^ (s - 3) - C * p)).convAdd (convPow Q.neg (2 ^ (s - 3) - C * q))
  set R := (symMask Q (s - 1)).convAdd U
  have hNs : symMask Q s = R.convAdd (convPow V C) := by
    have hs1 : s = (s - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ s)).symm
    conv_lhs => rw [hs1, symMask_succ Q (by omega)]
    conv_lhs => arg 2; rw [hsplit]
    exact (convAdd_assoc _ _ _).symm
  have hdim := submodularity_convPow R V C
  rw [← hNs, FinLaw.convAdd_comm (symMask Q s) V] at hdim
  have hRge : shannonH (symMask Q (s - 1)) ≤ shannonH R := shannonH_le_convAdd_left _ _
  linarith

/-- General dyadic masking bound: if `Z w = ∑_{j : Fin K} 2^j • V w j`, then masking
    each bit slice `V_j` with an independent copy of `M` yields
    `H(Z) ≤ H(uhDyadicSum M K) + ∑_j (H(V_j + M) - H(M))`. -/
theorem shannonH_dyadic_mask_le {ω : Type*} [Fintype ω] (Ω : FinLaw ω)
    {K : ℕ} (V : ω → (Fin K → G)) (Z : ω → G)
    (hZ : ∀ w, Z w = ∑ j : Fin K, (2 ^ j.val) • V w j) (M : FinLaw G) :
    shannonH (Ω.map Z) ≤
      shannonH (uhDyadicSum M K) +
        ∑ j : Fin K, (shannonH ((Ω.map (fun w => V w j)).convAdd M) - shannonH M) := by
  let Ω' : FinLaw (ω × (Fin K → G)) := Ω.prod (FinLaw.pi (fun _ : Fin K => M))
  let T : ω × (Fin K → G) → (Fin K → G) := fun wm j => V wm.1 j + wm.2 j
  let W : ω × (Fin K → G) → G := fun wm => ∑ j : Fin K, (2 ^ j.val) • wm.2 j
  -- Step 1: H(Z | T) = H(W | T) ≤ H(W) = H(uhDyadicSum M K)
  have hZT_eq : condH (Ω'.map (fun wm => (Z wm.1, T wm))) =
      condH (Ω'.map (fun wm => (W wm, T wm))) := by
    rw [condH_eq_sub, condH_eq_sub]
    have hsnd : (Ω'.map (fun wm => (Z wm.1, T wm))).snd = (Ω'.map (fun wm => (W wm, T wm))).snd := by
      unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    rw [hsnd]
    congr 1
    refine shannonH_map_eq_of_bij Ω' _ _
      (fun pt => ((∑ j : Fin K, (2 ^ j.val) • pt.2 j) - pt.1, pt.2))
      (fun wt => ((∑ j : Fin K, (2 ^ j.val) • wt.2 j) - wt.1, wt.2))
      (fun wm => Prod.ext (by
        dsimp only [W, T]
        rw [hZ wm.1]
        simp_rw [smul_add, Finset.sum_add_distrib]
        abel) rfl)
      (fun wm => Prod.ext (by
        dsimp only [W, T]
        rw [hZ wm.1]
        simp_rw [smul_add, Finset.sum_add_distrib]
        abel) rfl)
  have hWT_le : condH (Ω'.map (fun wm => (W wm, T wm))) ≤ shannonH (uhDyadicSum M K) := by
    have hle : condH (Ω'.map (fun wm => (W wm, T wm))) ≤ shannonH (Ω'.map W) := by
      have hmi := mutInfo_nonneg (Ω'.map (fun wm => (W wm, T wm)))
      unfold mutInfo at hmi
      rw [condH_eq_sub]
      have hfst : (Ω'.map (fun wm => (W wm, T wm))).fst = Ω'.map W := by
        unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
      rw [hfst] at hmi
      linarith
    have hWlaw : Ω'.map W = uhDyadicSum M K := by
      have hsnd : Ω'.map Prod.snd = FinLaw.pi (fun _ : Fin K => M) := FinLaw.prod_snd _ _
      unfold uhDyadicSum
      rw [← hsnd, FinLaw.map_comp]; rfl
    rwa [hWlaw] at hle
  -- Step 2: I(Z : T) ≤ I(V : T) by data processing
  have hI_dp : mutInfo (Ω'.map (fun wm => (Z wm.1, T wm))) ≤
      mutInfo (Ω'.map (fun wm => (V wm.1, T wm))) := by
    have h := mutInfo_map_fst_le (Ω'.map (fun wm => (V wm.1, T wm)))
      (fun v : Fin K → G => ∑ j : Fin K, (2 ^ j.val) • v j)
    rw [FinLaw.map_comp] at h
    have heq : Ω'.map ((fun p : (Fin K → G) × (Fin K → G) =>
          (∑ j : Fin K, (2 ^ j.val) • p.1 j, p.2)) ∘ fun wm => (V wm.1, T wm)) =
        Ω'.map (fun wm => (Z wm.1, T wm)) := by
      congr 1; funext wm; exact Prod.ext (hZ wm.1).symm rfl
    rwa [heq] at h
  -- Step 3: Compute I(V : T) = H(T) - K * H(M) ≤ ∑ j, (H(V_j + M) - H(M))
  have hIVT : mutInfo (Ω'.map (fun wm => (V wm.1, T wm))) ≤
      ∑ j : Fin K, (shannonH ((Ω.map (fun w => V w j)).convAdd M) - shannonH M) := by
    unfold mutInfo
    have hfst : (Ω'.map (fun wm => (V wm.1, T wm))).fst = Ω.map V := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]
      have h1 : Ω'.map Prod.fst = Ω := FinLaw.prod_fst _ _
      rw [← h1, FinLaw.map_comp]; rfl
    have hsnd : (Ω'.map (fun wm => (V wm.1, T wm))).snd = Ω'.map T := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have hjoint : shannonH (Ω'.map (fun wm => (V wm.1, T wm))) =
        shannonH (Ω.map V) + ∑ _j : Fin K, shannonH M := by
      have hbij : shannonH (Ω'.map (fun wm => (V wm.1, T wm))) =
          shannonH (Ω'.map (fun wm => (V wm.1, wm.2))) :=
        shannonH_map_eq_of_bij Ω' _ _
          (fun vt => (vt.1, fun j => vt.2 j - vt.1 j))
          (fun vm => (vm.1, fun j => vm.1 j + vm.2 j))
          (fun wm => Prod.ext rfl (funext fun j => by dsimp only [T]; abel))
          (fun _ => rfl)
      have hprod : Ω'.map (fun wm => (V wm.1, wm.2)) =
          (Ω.map V).prod (FinLaw.pi (fun _ : Fin K => M)) := by
        unfold Ω'
        have h := FinLaw.map_prod_map Ω (FinLaw.pi (fun _ : Fin K => M)) V id
        rw [FinLaw.map_id] at h
        exact h
      rw [hbij, hprod, shannonH_prod, shannonH_pi]
    have hT_sub : shannonH (Ω'.map T) ≤
        ∑ j : Fin K, shannonH ((Ω.map (fun w => V w j)).convAdd M) := by
      have hsub := uh_shannonH_pi_le_sum Ω' T
      refine hsub.trans (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_)))
      congr 1
      unfold Ω' T
      rw [prod_map_add Ω (FinLaw.pi (fun _ : Fin K => M)) (fun w => V w j) (fun m => m j),
        pi_map_eval]
    rw [hfst, hsnd, hjoint, Finset.sum_sub_distrib]
    linarith
  -- Step 4: H(Z) = H(Z | T) + I(Z : T)
  have hHZ : shannonH (Ω.map Z) =
      condH (Ω'.map (fun wm => (Z wm.1, T wm))) + mutInfo (Ω'.map (fun wm => (Z wm.1, T wm))) := by
    unfold mutInfo
    rw [condH_eq_sub]
    have hfst : (Ω'.map (fun wm => (Z wm.1, T wm))).fst = Ω.map Z := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]
      have h1 : Ω'.map Prod.fst = Ω := FinLaw.prod_fst _ _
      rw [← h1, FinLaw.map_comp]; rfl
    rw [hfst]; ring
  linarith

end MasksAndDoubling

/-! ## Section 3: Binary/Centered Digits and `r = 10` Initial Entropy Bound -/

section CenteredDigits

/-- Reconstruct any natural number `n < 2^K` from its lowest `K` bits. -/
lemma nat_eq_sum_testBit : ∀ (K n : ℕ), n < 2 ^ K →
    ∑ j : Fin K, (if n.testBit j.val then (2 ^ j.val : ℕ) else 0) = n := by
  intro K
  induction K with
  | zero =>
    intro n hn
    simp only [pow_zero] at hn
    simp [show n = 0 by omega]
  | succ K ih =>
    intro n hn
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Fin.val_succ, Nat.testBit_succ]
    have hdiv : n / 2 < 2 ^ K := by
      rw [pow_succ'] at hn; omega
    have htail : ∑ j : Fin K, (if (n / 2).testBit j.val then 2 ^ (j.val + 1) else 0) =
        2 * ∑ j : Fin K, (if (n / 2).testBit j.val then 2 ^ j.val else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs
      · rw [pow_succ']
      · simp
    rw [htail, ih (n / 2) hdiv, Nat.testBit_zero]
    have hmod : (if decide (n % 2 = 1) = true then 1 else 0) = n % 2 := by
      by_cases h : n % 2 = 1
      · simp [h]
      · have h0 : n % 2 = 0 := by omega
        simp [h0]
    rw [hmod]
    omega

/-- Signed integer version of bit reconstruction. -/
lemma nat_eq_sum_testBit_int (K n : ℕ) (hn : n < 2 ^ K) :
    ∑ j : Fin K, (2 ^ j.val : ℤ) * (if n.testBit j.val then (1 : ℤ) else 0) = (n : ℤ) := by
  have hnat := nat_eq_sum_testBit K n hn
  have hcast : ((∑ j : Fin K, (if n.testBit j.val then (2 ^ j.val : ℕ) else 0) : ℕ) : ℤ) = (n : ℤ) :=
    congrArg Nat.cast hnat
  rw [Nat.cast_sum] at hcast
  rw [← hcast]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs <;> simp

/-- Exactly half of `{0, ..., 2^K - 1}` have bit `j` set (for `j < K`). -/
lemma card_range_two_pow_filter_testBit {K j : ℕ} (hj : j < K) :
    ((Finset.range (2 ^ K)).filter (fun n => n.testBit j = true)).card = 2 ^ (K - 1) := by
  let S₁ := (Finset.range (2 ^ K)).filter (fun n => n.testBit j = true)
  let S₀ := (Finset.range (2 ^ K)).filter (fun n => n.testBit j = false)
  have hbij : S₁.card = S₀.card := by
    refine Finset.card_bij (fun n _ => n ^^^ 2 ^ j) ?_ ?_ ?_
    · intro n hn
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_range] at hn ⊢
      refine ⟨Nat.xor_lt_two_pow hn.1 (Nat.pow_lt_pow_right (by omega) hj), ?_⟩
      rw [Nat.testBit_xor, Nat.testBit_two_pow_self, hn.2]
      rfl
    · intro a _ b _ hab
      have h := congrArg (fun x => x ^^^ 2 ^ j) hab
      simpa [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using h
    · intro n hn
      simp only [S₁, S₀, Finset.mem_filter, Finset.mem_range] at hn ⊢
      refine ⟨n ^^^ 2 ^ j, ⟨Nat.xor_lt_two_pow hn.1 (Nat.pow_lt_pow_right (by omega) hj), ?_⟩, ?_⟩
      · rw [Nat.testBit_xor, Nat.testBit_two_pow_self, hn.2]
        rfl
      · simp [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  have hsum : S₁.card + S₀.card = 2 ^ K := by
    have hdisj : Disjoint S₁ S₀ := by
      rw [Finset.disjoint_left]
      intro n h1 h0
      simp only [S₁, S₀, Finset.mem_filter] at h1 h0
      rw [h1.2] at h0
      exact Bool.noConfusion h0.2
    have hunion : S₁ ∪ S₀ = Finset.range (2 ^ K) := by
      ext n
      simp only [S₁, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      cases h : n.testBit j <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hK : 2 ^ K = 2 * 2 ^ (K - 1) := by
    have h1 : K = (K - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ K)).symm
    conv_lhs => rw [h1, pow_succ']
  dsimp only [S₁] at hbij hsum
  omega

/-- Centered binary digit `∈ {-1, 0, 1}` of residue `a : Fin m` at bit position `j`. -/
def centeredBit (m : ℕ) (a : Fin m) (j : ℕ) : ℤ :=
  if 2 * a.val ≤ m then
    if a.val.testBit j then 1 else 0
  else
    if (m - a.val).testBit j then -1 else 0

lemma centeredBit_values (m : ℕ) (a : Fin m) (j : ℕ) :
    centeredBit m a j = 1 ∨ centeredBit m a j = -1 ∨ centeredBit m a j = 0 := by
  unfold centeredBit
  split_ifs <;> simp

lemma centeredBit_eq_one_iff {m : ℕ} {a : Fin m} {j : ℕ} :
    centeredBit m a j = 1 ↔ 2 * a.val ≤ m ∧ a.val.testBit j = true := by
  unfold centeredBit
  by_cases h : 2 * a.val ≤ m
  · simp only [h, ↓reduceIte, true_and]
    cases hb : a.val.testBit j <;> simp
  · simp only [h, ↓reduceIte, false_and, iff_false]
    split_ifs <;> norm_num

lemma centeredBit_eq_neg_one_iff {m : ℕ} {a : Fin m} {j : ℕ} :
    centeredBit m a j = -1 ↔ ¬ 2 * a.val ≤ m ∧ (m - a.val).testBit j = true := by
  unfold centeredBit
  by_cases h : 2 * a.val ≤ m
  · simp only [h, ↓reduceIte, not_true_eq_false, false_and, iff_false]
    split_ifs <;> norm_num
  · simp only [h, ↓reduceIte, not_false_eq_true, true_and]
    cases hb : (m - a.val).testBit j <;> simp

lemma centeredBit_reconstruct {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 2 ≤ m)
    (hG : IsTorsion m G) (a : Fin m) (g : G) :
    ∑ j : Fin (logCeil m), (2 ^ j.val : ℕ) • (centeredBit m a j.val • g) = a.val • g := by
  let L := logCeil m
  have hmL : m ≤ 2 ^ L := le_two_pow_logCeil
  have hsum_zsmul : ∑ j : Fin L, (2 ^ j.val : ℕ) • (centeredBit m a j.val • g) =
      (∑ j : Fin L, (2 ^ j.val : ℤ) * centeredBit m a j.val) • g := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← natCast_zsmul, mul_zsmul]
    simp
  rw [hsum_zsmul]
  by_cases hhalf : 2 * a.val ≤ m
  · have halt : a.val < 2 ^ L := by
      have : a.val < m := a.isLt
      omega
    have heq : ∑ j : Fin L, (2 ^ j.val : ℤ) * centeredBit m a j.val = (a.val : ℤ) := by
      have hcb : ∀ j : Fin L, centeredBit m a j.val = if a.val.testBit j.val then 1 else 0 :=
        fun j => by simp [centeredBit, hhalf]
      simp_rw [hcb]
      exact nat_eq_sum_testBit_int L a.val halt
    rw [heq, natCast_zsmul]
  · have hsublt : m - a.val < 2 ^ L := by omega
    have heq : ∑ j : Fin L, (2 ^ j.val : ℤ) * centeredBit m a j.val = -((m - a.val : ℕ) : ℤ) := by
      have hcb : ∀ j : Fin L, centeredBit m a j.val = -(if (m - a.val).testBit j.val then 1 else 0) := by
        intro j; simp only [centeredBit, hhalf, ↓reduceIte]; split_ifs <;> norm_num
      simp_rw [hcb, mul_neg, Finset.sum_neg_distrib]
      congr 1
      exact nat_eq_sum_testBit_int L (m - a.val) hsublt
    rw [heq, neg_zsmul, natCast_zsmul]
    have hma : (m - a.val) • g + a.val • g = m • g := by
      rw [← add_nsmul, Nat.sub_add_cancel (le_of_lt a.isLt)]
    have hm0 : m • g = 0 := hG g
    rw [hm0] at hma
    exact eq_neg_of_add_eq_zero_left (add_comm (a.val • g) ((m - a.val) • g) ▸ hma) |>.symm

/-- For `m ≥ 3` (`L = logCeil m ≥ 2`), at most `2^(L-2)` residues have positive bit `j`. -/
lemma card_centeredBit_pos_le {m : ℕ} (hm : 3 ≤ m) (j : Fin (logCeil m)) :
    (Finset.univ.filter (fun a : Fin m => centeredBit m a j.val = 1)).card ≤
      2 ^ (logCeil m - 2) := by
  have hmL : m ≤ 2 ^ logCeil m := le_two_pow_logCeil
  have hL2 : 2 ≤ logCeil m := by
    by_contra hlt
    have hle1 : logCeil m ≤ 1 := by omega
    have : 2 ^ logCeil m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
    omega
  have hpowL : 2 ^ logCeil m = 2 * 2 ^ (logCeil m - 1) := by
    have : logCeil m = (logCeil m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  by_cases hj : j.val = logCeil m - 1
  · have hle1 : (Finset.univ.filter (fun a : Fin m => centeredBit m a j.val = 1)).card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
      obtain ⟨hha, hba⟩ := centeredBit_eq_one_iff.mp (Finset.mem_filter.mp ha).2
      obtain ⟨hhb, hbb⟩ := centeredBit_eq_one_iff.mp (Finset.mem_filter.mp hb).2
      have ha_eq : a.val = 2 ^ (logCeil m - 1) := by
        have hale : a.val ≤ 2 ^ (logCeil m - 1) := by omega
        by_contra hne
        have halt : a.val < 2 ^ (logCeil m - 1) := by omega
        have hf := Nat.testBit_lt_two_pow halt
        rw [hj, hf] at hba
        exact Bool.noConfusion hba
      have hb_eq : b.val = 2 ^ (logCeil m - 1) := by
        have hble : b.val ≤ 2 ^ (logCeil m - 1) := by omega
        by_contra hne
        have hblt : b.val < 2 ^ (logCeil m - 1) := by omega
        have hf := Nat.testBit_lt_two_pow hblt
        rw [hj, hf] at hbb
        exact Bool.noConfusion hbb
      exact Fin.ext (ha_eq.trans hb_eq.symm)
    exact hle1.trans (Nat.one_le_pow _ _ (by omega))
  · have hjlt : j.val < logCeil m - 1 := by have := j.isLt; omega
    have hcard_le : (Finset.univ.filter (fun a : Fin m => centeredBit m a j.val = 1)).card ≤
        ((Finset.range (2 ^ (logCeil m - 1))).filter (fun n => n.testBit j.val = true)).card := by
      refine Finset.card_le_card_of_injOn (fun a : Fin m => a.val) ?_ ?_
      · intro a ha
        obtain ⟨hha, hba⟩ := centeredBit_eq_one_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have halt : a.val < 2 ^ (logCeil m - 1) := by
          have hale : a.val ≤ 2 ^ (logCeil m - 1) := by omega
          by_contra hge
          have heq : a.val = 2 ^ (logCeil m - 1) := by omega
          rw [heq, Nat.testBit_two_pow] at hba
          have hne : logCeil m - 1 ≠ j.val := by omega
          simp [hne] at hba
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr halt, hba⟩)
      · intro a _ b _ hab; exact Fin.ext hab
    have hhalf := card_range_two_pow_filter_testBit hjlt
    have hsub : logCeil m - 1 - 1 = logCeil m - 2 := by omega
    rw [hsub] at hhalf
    omega

/-- For `m ≥ 3` (`L = logCeil m ≥ 2`), at most `2^(L-2)` residues have negative bit `j`. -/
lemma card_centeredBit_neg_le {m : ℕ} (hm : 3 ≤ m) (j : Fin (logCeil m)) :
    (Finset.univ.filter (fun a : Fin m => centeredBit m a j.val = -1)).card ≤
      2 ^ (logCeil m - 2) := by
  have hmL : m ≤ 2 ^ logCeil m := le_two_pow_logCeil
  have hL2 : 2 ≤ logCeil m := by
    by_contra hlt
    have hle1 : logCeil m ≤ 1 := by omega
    have : 2 ^ logCeil m ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
    omega
  have hpowL : 2 ^ logCeil m = 2 * 2 ^ (logCeil m - 1) := by
    have : logCeil m = (logCeil m - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  by_cases hj : j.val = logCeil m - 1
  · have hemp : Finset.univ.filter (fun a : Fin m => centeredBit m a j.val = -1) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ha
      obtain ⟨hha, hba⟩ := centeredBit_eq_neg_one_iff.mp ha
      have hlt : m - a.val < 2 ^ (logCeil m - 1) := by omega
      have hf := Nat.testBit_lt_two_pow hlt
      rw [hj, hf] at hba
      exact Bool.noConfusion hba
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _
  · have hjlt : j.val < logCeil m - 1 := by have := j.isLt; omega
    have hcard_le : (Finset.univ.filter (fun a : Fin m => centeredBit m a j.val = -1)).card ≤
        ((Finset.range (2 ^ (logCeil m - 1))).filter (fun n => n.testBit j.val = true)).card := by
      refine Finset.card_le_card_of_injOn (fun a : Fin m => m - a.val) ?_ ?_
      · intro a ha
        obtain ⟨hha, hba⟩ := centeredBit_eq_neg_one_iff.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
        have hlt : m - a.val < 2 ^ (logCeil m - 1) := by have := a.isLt; omega
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hba⟩)
      · intro a _ b _ hab
        dsimp only at hab
        exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    have hhalf := card_range_two_pow_filter_testBit hjlt
    have hsub : logCeil m - 1 - 1 = logCeil m - 2 := by omega
    rw [hsub] at hhalf
    omega

/-- Initial `r = 10` coordinate entropy bound for EVERY `m ≥ 2` (`L = logCeil m ≥ 1`):
    `t / (b * D) ≤ (1 + 1/b)^(10L + 1) * (1 + (4L - 3)/b) - 1`. -/
theorem ten_coord_t_bound {G : Type*} [AddCommGroup G] [Fintype G]
    {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) :
    let Idx := Fin 10 → Fin m
    let Ω : FinLaw ((Idx → G) × (Idx → G)) :=
      (FinLaw.pi (fun _ : Idx => ctx.X)).prod (FinLaw.pi (fun _ : Idx => ctx.Y))
    let A₀ : (Idx → G) × (Idx → G) → G := fun xy => ∑ i : Idx, (i 0).val • xy.1 i
    let A'₀ : (Idx → G) × (Idx → G) → G := fun xy => ∑ i : Idx, (i 0).val • xy.2 i
    let t := (shannonH (Ω.map A₀) + shannonH (Ω.map A'₀)) / 2 - ctx.h
    let L := logCeil m
    t / (b * ctx.D) ≤ (1 + 1 / b) ^ (10 * L + 1) * (1 + (4 * (L : ℝ) - 3) / b) - 1 := by
  intro Idx Ω A₀ A'₀ t L
  set Q := ctx.X.convAdd ctx.Y
  have hbpos : 0 < b := ctx.b_pos
  have hDpos : 0 < ctx.D := ctx.D_pos
  have hbDpos : 0 < b * ctx.D := mul_pos hbpos hDpos
  -- Step 1: t ≤ H(Z₀) - h where Z₀ = A₀ + A'₀
  let Z₀ : (Idx → G) × (Idx → G) → G := fun xy => A₀ xy + A'₀ xy
  have hZ₀_conv : Ω.map Z₀ = (Ω.map A₀).convAdd (Ω.map A'₀) := by
    have hA₀ : Ω.map A₀ = (FinLaw.pi (fun _ : Idx => ctx.X)).map (fun x => ∑ i : Idx, (i 0).val • x i) := by
      have hfst := FinLaw.prod_fst (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
      unfold FinLaw.fst at hfst
      rw [← hfst, FinLaw.map_comp]; rfl
    have hA'₀ : Ω.map A'₀ = (FinLaw.pi (fun _ : Idx => ctx.Y)).map (fun y => ∑ i : Idx, (i 0).val • y i) := by
      have hsnd := FinLaw.prod_snd (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
      unfold FinLaw.snd at hsnd
      rw [← hsnd, FinLaw.map_comp]; rfl
    rw [hA₀, hA'₀]
    exact prod_map_add (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
      (fun x => ∑ i : Idx, (i 0).val • x i) (fun y => ∑ i : Idx, (i 0).val • y i)
  have ht_le_Z₀ : t ≤ shannonH (Ω.map Z₀) - ctx.h := by
    have h1 : shannonH (Ω.map A₀) ≤ shannonH (Ω.map Z₀) := by
      rw [hZ₀_conv]; exact shannonH_le_convAdd_left _ _
    have h2 : shannonH (Ω.map A'₀) ≤ shannonH (Ω.map Z₀) := by
      rw [hZ₀_conv]; exact shannonH_le_convAdd_right _ _
    dsimp only [t]; linarith
  -- Express Ω.map Z₀ directly in terms of Q_i = X_i + Y_i
  have hZ₀_Q : Ω.map Z₀ = (FinLaw.pi (fun _ : Idx => Q)).map (fun q => ∑ i : Idx, (i 0).val • q i) := by
    have hQlaw := pi_prod_map_add (fun _ : Idx => ctx.X) (fun _ : Idx => ctx.Y)
    have hcomp : Z₀ = (fun q : Idx → G => ∑ i : Idx, (i 0).val • q i) ∘ (fun xy i => xy.1 i + xy.2 i) := by
      funext xy; dsimp only [Function.comp_apply, Z₀, A₀, A'₀]
      simp_rw [smul_add, Finset.sum_add_distrib]
    rw [hcomp, ← FinLaw.map_comp, hQlaw]
  -- Split into m = 2 (L = 1) and m ≥ 3 (L ≥ 2)
  rcases eq_or_lt_of_le hm with rfl | hm3
  · -- Case m = 2: L = 1, Z₀ = convPow Q 512 = symMask Q 10 (since -g = g in 2-torsion!)
    have hL1 : L = 1 := logCeil_two
    have hneg_id : ∀ g : G, -g = g := fun g => by
      have h2 : g + g = 0 := by simpa [two_nsmul] using hG g
      exact (eq_neg_of_add_eq_zero_left h2).symm
    have hQneg : Q.neg = Q := by
      ext x; rw [FinLaw.neg_p, hneg_id]
    have hmask10 : symMask Q 10 = convPow Q 512 := by
      rw [symMask_eq_convAdd_pow, hQneg, ← convPow_add]
      congr 1
    have hZ₀_eq : Ω.map Z₀ = symMask Q 10 := by
      rw [hZ₀_Q, hmask10]
      let sgn : Idx → ℤ := fun i => if (i 0).val = 1 then 1 else 0
      have hfn : (fun q : Idx → G => ∑ i : Idx, (i 0).val • q i) =
          fun q => ∑ i : Idx, sgn i • q i := by
        funext q; refine Finset.sum_congr rfl (fun i _ => ?_)
        have h2 : (i 0).val = 0 ∨ (i 0).val = 1 := by omega
        rcases h2 with h0 | h1
        · simp [sgn, h0]
        · simp [sgn, h1]
      rw [hfn, pi_signed_sum_eq_convPow Q sgn (fun i => by dsimp only [sgn]; split_ifs <;> simp)]
      have hc0 : (Finset.univ.filter (fun i : Idx => sgn i = -1)).card = 0 := by
        have hemp : Finset.univ.filter (fun i : Idx => sgn i = -1) = ∅ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, sgn]; split_ifs <;> decide
        rw [hemp, Finset.card_empty]
      have hc1 : (Finset.univ.filter (fun i : Idx => sgn i = 1)).card = 512 := by
        let e : (Fin 9 → Fin 2) ≃ { i : Idx // sgn i = 1 } :=
          { toFun := fun f => ⟨Fin.cons 1 f, by simp [sgn]⟩
            invFun := fun i j => i.1 j.succ
            left_inv := fun f => funext fun j => by simp
            right_inv := fun ⟨i, hi⟩ => Subtype.ext (funext fun k => by
              refine Fin.cases ?_ ?_ k
              · simp only [Fin.cons_zero]
                dsimp only [sgn] at hi
                have h1 : (i 0).val = 1 := by by_contra hne; simp [hne] at hi
                exact Fin.ext h1.symm
              · intro j; simp) }
        have hcard := Fintype.card_congr e
        rw [Fintype.card_subtype, Fintype.card_pi] at hcard
        simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ] at hcard
        exact hcard.symm
      rw [hc1, hc0, convPow_zero, convAdd_dirac_zero]
    obtain ⟨_, ha10, _⟩ := symMask_entropy_bound ctx (s := 10) (by omega)
    have hdiv : t / (b * ctx.D) ≤ (shannonH (symMask Q 10) - ctx.h) / (b * ctx.D) := by
      rw [← hZ₀_eq]
      exact div_le_div_of_nonneg_right ht_le_Z₀ (le_of_lt hbDpos)
    have h1b_ge : (1 : ℝ) ≤ 1 + 1 / b := by
      have : 0 ≤ 1 / b := by positivity
      linarith
    have hpow_nn : 0 ≤ (1 + 1 / b) ^ 11 := by positivity
    rw [hL1]
    have h41 : (4 * ((1 : ℕ) : ℝ) - 3) / b = 1 / b := by push_cast; ring
    rw [h41]
    calc t / (b * ctx.D)
        ≤ (1 + 1 / b) ^ 11 - 1 := by linarith
      _ ≤ (1 + 1 / b) ^ 11 * (1 + 1 / b) - 1 := by nlinarith
  · -- Case m ≥ 3: L ≥ 2, centered digits + masking with N_{10L} + uhDyadicSum!
    have hm3' : 3 ≤ m := hm3
    have hL2 : 2 ≤ L := by
      have h2 : 2 ^ 1 < m := by omega
      by_contra hlt
      have hle1 : L ≤ 1 := by omega
      have : 2 ^ L ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
      have : m ≤ 2 ^ L := le_two_pow_logCeil
      omega
    set s := 10 * L
    have hs2 : 2 ≤ s := by omega
    obtain ⟨ha_ge1, ha_le, hstep⟩ := symMask_entropy_bound ctx hs2
    set a_s := 1 + (shannonH (symMask Q s) - ctx.h) / (b * ctx.D)
    -- Decompose Z₀ via centered digits V : (Idx → G) → (Fin L → G)
    let ΩQ := FinLaw.pi (fun _ : Idx => Q)
    let V : (Idx → G) → (Fin L → G) := fun q j => ∑ i : Idx, centeredBit m (i 0) j.val • q i
    let ZQ : (Idx → G) → G := fun q => ∑ i : Idx, (i 0).val • q i
    have hZQ_eq : ∀ q : Idx → G, ZQ q = ∑ j : Fin L, (2 ^ j.val) • V q j := by
      intro q
      dsimp only [ZQ, V]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact (centeredBit_reconstruct hm hG (i 0) (q i)).symm
    have hmask := shannonH_dyadic_mask_le ΩQ V ZQ hZQ_eq (symMask Q s)
    -- Bound each bit masking cost H(V_j + N_s) - H(N_s) ≤ H(N_{s+1}) - H(N_s) ≤ a_s * D
    have hbit_le : ∀ j : Fin L,
        shannonH ((ΩQ.map (fun q => V q j)).convAdd (symMask Q s)) - shannonH (symMask Q s) ≤
          a_s * ctx.D := by
      intro j
      have hVj := pi_signed_sum_eq_convPow Q
        (fun i : Idx => centeredBit m (i 0) j.val)
        (fun i => centeredBit_values m (i 0) j.val)
      change ΩQ.map (fun q => V q j) =
          (convPow Q (Finset.univ.filter (fun i : Idx => centeredBit m (i 0) j.val = 1)).card).convAdd
            (convPow Q.neg (Finset.univ.filter (fun i : Idx => centeredBit m (i 0) j.val = -1)).card) at hVj
      -- Count positive and negative entries on Idx = Fin 10 → Fin m
      have hcard_mul : ∀ v : ℤ,
          (Finset.univ.filter (fun i : Idx => centeredBit m (i 0) j.val = v)).card =
            m ^ 9 * (Finset.univ.filter (fun a : Fin m => centeredBit m a j.val = v)).card := by
        intro v
        let e : (Fin 9 → Fin m) × { a : Fin m // centeredBit m a j.val = v } ≃
            { i : Idx // centeredBit m (i 0) j.val = v } :=
          { toFun := fun p => ⟨Fin.cons p.2.1 p.1, by simpa using p.2.2⟩
            invFun := fun i => (fun k => i.1 k.succ, ⟨i.1 0, i.2⟩)
            left_inv := fun ⟨f, ⟨a, ha⟩⟩ => Prod.ext (funext fun k => by simp) (Subtype.ext (by simp))
            right_inv := fun ⟨i, hi⟩ => Subtype.ext (funext fun k => by
              refine Fin.cases ?_ ?_ k <;> simp) }
        have h := Fintype.card_congr e
        rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_subtype, Fintype.card_subtype] at h
        simpa [Finset.prod_const] using h.symm
      have hmL : m ≤ 2 ^ L := le_two_pow_logCeil
      have hpow_mul : (2 ^ L) ^ 9 * 2 ^ (L - 2) = 2 ^ (s - 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1; dsimp only [s]; omega
      have hp_le : (Finset.univ.filter (fun i : Idx => centeredBit m (i 0) j.val = 1)).card ≤ 2 ^ (s - 2) := by
        rw [hcard_mul 1, ← hpow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hmL 9) (card_centeredBit_pos_le hm3' j)
      have hq_le : (Finset.univ.filter (fun i : Idx => centeredBit m (i 0) j.val = -1)).card ≤ 2 ^ (s - 2) := by
        rw [hcard_mul (-1), ← hpow_mul]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left hmL 9) (card_centeredBit_neg_le hm3' j)
      -- Since p, q ≤ 2^(s-2), V_j is a summand of N_s, so H(V_j + N_s) ≤ H(N_s + N_s) = H(N_{s+1})!
      set p := (Finset.univ.filter (fun i : Idx => centeredBit m (i 0) j.val = 1)).card
      set q := (Finset.univ.filter (fun i : Idx => centeredBit m (i 0) j.val = -1)).card
      have hNsplit : symMask Q s =
          ((convPow Q p).convAdd (convPow Q.neg q)).convAdd
            ((convPow Q (2 ^ (s - 2) - p)).convAdd (convPow Q.neg (2 ^ (s - 2) - q))) := by
        rw [symMask_eq_convAdd_pow]
        have hQp : convPow Q (2 ^ (s - 2)) = (convPow Q p).convAdd (convPow Q (2 ^ (s - 2) - p)) := by
          rw [← convPow_add, Nat.add_sub_of_le hp_le]
        have hQq : convPow Q.neg (2 ^ (s - 2)) = (convPow Q.neg q).convAdd (convPow Q.neg (2 ^ (s - 2) - q)) := by
          rw [← convPow_add, Nat.add_sub_of_le hq_le]
        rw [hQp, hQq]
        calc ((convPow Q p).convAdd (convPow Q (2 ^ (s - 2) - p))).convAdd
              ((convPow Q.neg q).convAdd (convPow Q.neg (2 ^ (s - 2) - q)))
            = (convPow Q p).convAdd ((convPow Q (2 ^ (s - 2) - p)).convAdd
                ((convPow Q.neg q).convAdd (convPow Q.neg (2 ^ (s - 2) - q)))) := convAdd_assoc _ _ _
          _ = (convPow Q p).convAdd ((convPow Q.neg q).convAdd
                ((convPow Q (2 ^ (s - 2) - p)).convAdd (convPow Q.neg (2 ^ (s - 2) - q)))) := by
              congr 1; rw [← convAdd_assoc, FinLaw.convAdd_comm (convPow Q (2 ^ (s - 2) - p)), convAdd_assoc]
          _ = ((convPow Q p).convAdd (convPow Q.neg q)).convAdd
                ((convPow Q (2 ^ (s - 2) - p)).convAdd (convPow Q.neg (2 ^ (s - 2) - q))) :=
              (convAdd_assoc _ _ _).symm
      have hHle : shannonH ((ΩQ.map (fun q => V q j)).convAdd (symMask Q s)) ≤
          shannonH (symMask Q (s + 1)) := by
        rw [symMask_succ Q hs2, hVj]
        have hrew : (symMask Q s).convAdd (symMask Q s) =
            (((convPow Q p).convAdd (convPow Q.neg q)).convAdd (symMask Q s)).convAdd
              ((convPow Q (2 ^ (s - 2) - p)).convAdd (convPow Q.neg (2 ^ (s - 2) - q))) := by
          conv_lhs => arg 1; rw [hNsplit]
          rw [convAdd_assoc, FinLaw.convAdd_comm ((convPow Q (2 ^ (s - 2) - p)).convAdd
                (convPow Q.neg (2 ^ (s - 2) - q))) (symMask Q s), ← convAdd_assoc]
        rw [hrew]
        exact shannonH_le_convAdd_left _ _
      linarith
    -- Bound uhDyadicSum (symMask Q s) L ≤ H(N_s) + 3 * (L - 1) * a_s * D
    have hstep' : shannonH ((symMask Q s).convAdd (symMask Q s)) - shannonH (symMask Q s) ≤
        a_s * ctx.D := by
      rwa [← symMask_succ Q hs2]
    have hdyad := shannonH_uhDyadicSum_le (symMask Q s) (symMask_neg Q s) hstep' (by omega : 1 ≤ L)
    -- Combine masking + dyadic sum!
    have hsum_bits : ∑ j : Fin L,
          (shannonH ((ΩQ.map (fun q => V q j)).convAdd (symMask Q s)) - shannonH (symMask Q s)) ≤
        (L : ℝ) * (a_s * ctx.D) := by
      calc ∑ j : Fin L,
            (shannonH ((ΩQ.map (fun q => V q j)).convAdd (symMask Q s)) - shannonH (symMask Q s))
          ≤ ∑ _j : Fin L, (a_s * ctx.D) := Finset.sum_le_sum (fun j _ => hbit_le j)
        _ = (L : ℝ) * (a_s * ctx.D) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast_L : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ L)
    rw [hcast_L] at hdyad
    have hHZ₀ : shannonH (Ω.map Z₀) - ctx.h ≤
        (shannonH (symMask Q s) - ctx.h) + (4 * (L : ℝ) - 3) * a_s * ctx.D := by
      rw [hZ₀_Q]
      change shannonH (ΩQ.map ZQ) - ctx.h ≤ _
      linarith
    have ht_bound : t ≤ (shannonH (symMask Q s) - ctx.h) + (4 * (L : ℝ) - 3) * a_s * ctx.D :=
      ht_le_Z₀.trans hHZ₀
    have hdiv := div_le_div_of_nonneg_right ht_bound (le_of_lt hbDpos)
    have hrhs_eq : ((shannonH (symMask Q s) - ctx.h) + (4 * (L : ℝ) - 3) * a_s * ctx.D) / (b * ctx.D) =
        a_s * (1 + (4 * (L : ℝ) - 3) / b) - 1 := by
      dsimp only [a_s]
      field_simp [ne_of_gt hbpos, ne_of_gt hDpos]
      ring
    rw [hrhs_eq] at hdiv
    have hfac_nn : 0 ≤ 1 + (4 * (L : ℝ) - 3) / b := by
      have hL_r : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL2
      have hnum : 0 ≤ 4 * (L : ℝ) - 3 := by linarith
      have : 0 ≤ (4 * (L : ℝ) - 3) / b := div_nonneg hnum (le_of_lt hbpos)
      linarith
    have hmul : a_s * (1 + (4 * (L : ℝ) - 3) / b) ≤
        (1 + 1 / b) ^ (10 * L + 1) * (1 + (4 * (L : ℝ) - 3) / b) :=
      mul_le_mul_of_nonneg_right ha_le hfac_nn
    linarith

end CenteredDigits

/-! ## Section 4: Ten-Coordinate Shared Shear Comparisons and Uniform `44L` Bound -/

section Uniform44L

/-- Modular addition on `Fin m` (`m ≥ 2`). -/
def finAddMod {m : ℕ} (hm : 2 ≤ m) (a b : Fin m) : Fin m :=
  ⟨(a.val + b.val) % m, Nat.mod_lt _ (by omega)⟩

/-- Modular subtraction on `Fin m` (`m ≥ 2`). -/
def finSubMod {m : ℕ} (hm : 2 ≤ m) (a b : Fin m) : Fin m :=
  ⟨(a.val + (m - b.val)) % m, Nat.mod_lt _ (by omega)⟩

lemma finAddMod_subMod {m : ℕ} (hm : 2 ≤ m) (a b : Fin m) :
    finAddMod hm (finSubMod hm a b) b = a := by
  apply Fin.ext
  dsimp only [finAddMod, finSubMod]
  have hb : b.val < m := b.isLt
  have ha : a.val < m := a.isLt
  rw [Nat.mod_add_mod, show a.val + (m - b.val) + b.val = a.val + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt ha]

lemma finSubMod_addMod {m : ℕ} (hm : 2 ≤ m) (a b : Fin m) :
    finSubMod hm (finAddMod hm a b) b = a := by
  apply Fin.ext
  dsimp only [finAddMod, finSubMod]
  have hb : b.val < m := b.isLt
  have ha : a.val < m := a.isLt
  rw [Nat.mod_add_mod, show a.val + b.val + (m - b.val) = a.val + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt ha]

lemma finAddMod_nsmul {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 2 ≤ m)
    (hG : IsTorsion m G) (a b : Fin m) (g : G) :
    (finAddMod hm a b).val • g = a.val • g + b.val • g := by
  dsimp only [finAddMod]
  have hdiv : a.val + b.val = ((a.val + b.val) / m) * m + (a.val + b.val) % m := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod (a.val + b.val) m).symm
  rw [← add_nsmul]
  conv_rhs => rw [hdiv, add_nsmul, mul_nsmul', hG g, smul_zero, zero_add]

/-- Coordinate swap bijection on `Fin 10 → Fin m`. -/
def swapIdx10 {m : ℕ} (j k : Fin 10) : (Fin 10 → Fin m) ≃ (Fin 10 → Fin m) where
  toFun := fun i l => i (Equiv.swap j k l)
  invFun := fun i l => i (Equiv.swap j k l)
  left_inv := fun i => funext fun l => by simp
  right_inv := fun i => funext fun l => by simp

/-- Coordinate shear bijection on `Fin 10 → Fin m`: replaces coordinate `k` by `i k - i j (mod m)`
    so its inverse adds `i j` to `i k (mod m)`. -/
def shearIdx10 {m : ℕ} (hm : 2 ≤ m) (j k : Fin 10) (hjk : j ≠ k) :
    (Fin 10 → Fin m) ≃ (Fin 10 → Fin m) where
  toFun := fun i l => if l = k then finSubMod hm (i k) (i j) else i l
  invFun := fun i l => if l = k then finAddMod hm (i k) (i j) else i l
  left_inv := fun i => funext fun l => by
    by_cases hl : l = k
    · subst hl; simp [hjk, finAddMod_subMod]
    · simp [hl]
  right_inv := fun i => funext fun l => by
    by_cases hl : l = k
    · subst hl; simp [hjk, finSubMod_addMod]
    · simp [hl]

lemma sum_shearIdx10_ne {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 2 ≤ m)
    (j k l : Fin 10) (hjk : j ≠ k) (hlk : l ≠ k) (x : (Fin 10 → Fin m) → G) :
    ∑ i : Fin 10 → Fin m, (i l).val • x (shearIdx10 hm j k hjk i) =
      ∑ i : Fin 10 → Fin m, (i l).val • x i := by
  refine Fintype.sum_equiv (shearIdx10 hm j k hjk) _ _ (fun i => ?_)
  dsimp only [shearIdx10]
  simp [hlk]

lemma sum_shearIdx10_eq {G : Type*} [AddCommGroup G] {m : ℕ} (hm : 2 ≤ m)
    (hG : IsTorsion m G) (j k : Fin 10) (hjk : j ≠ k) (x : (Fin 10 → Fin m) → G) :
    ∑ i : Fin 10 → Fin m, (i k).val • x (shearIdx10 hm j k hjk i) =
      (∑ i : Fin 10 → Fin m, (i k).val • x i) + ∑ i : Fin 10 → Fin m, (i j).val • x i := by
  rw [← Finset.sum_add_distrib]
  refine Fintype.sum_equiv (shearIdx10 hm j k hjk) _ _ (fun i => ?_)
  have h1 : finAddMod hm (shearIdx10 hm j k hjk i k) (shearIdx10 hm j k hjk i j) = i k := by
    dsimp only [shearIdx10]
    simp [hjk, finAddMod_subMod]
  rw [← finAddMod_nsmul hm hG, h1]

lemma sum_swapIdx10 {G : Type*} [AddCommGroup G] {m : ℕ} (j k l : Fin 10)
    (x : (Fin 10 → Fin m) → G) :
    ∑ i : Fin 10 → Fin m, (i l).val • x (swapIdx10 j k i) =
      ∑ i : Fin 10 → Fin m, (i (Equiv.swap j k l)).val • x i := by
  refine Fintype.sum_equiv (swapIdx10 j k) _ _ (fun i => ?_)
  simp [swapIdx10]

/-- Inductive lower bound `S_i(a, inv)` on `s_i / D` (`0 ≤ i ≤ 9`) in `growth_test`. -/
noncomputable def dropSeq (a inv : ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
    let f := 1 - a - (1 + a) * inv
    (3 * dropSeq a inv i + f) / (3 + inv)

/-- Rational computable version of `dropSeq`. -/
def dropSeqQ (a inv : ℚ) : ℕ → ℚ
  | 0 => 0
  | i + 1 =>
    let f := 1 - a - (1 + a) * inv
    (3 * dropSeqQ a inv i + f) / (3 + inv)

lemma dropSeqQ_cast (a inv : ℚ) (i : ℕ) :
    (dropSeqQ a inv i : ℝ) = dropSeq (a : ℝ) (inv : ℝ) i := by
  induction i with
  | zero => simp [dropSeqQ, dropSeq]
  | succ i ih =>
    simp only [dropSeqQ, dropSeq]
    push_cast
    rw [ih]

/-- Weighted-sum gap `growthGap a inv` from `growth_test` in `verify_pfr_f2.py`:
    `k = 3` on `i = 2..6` (`p = 1`, `den = 14`), `k = 2` on `i = 7, 8` (`p = 1`, `den = 6`),
    and `(k, p) = (1, 3/7)` (`den = 2`) and `(2, 4/7)` (`den = 6`) on `i = 9`. -/
noncomputable def growthGap (a inv : ℝ) : ℝ :=
  let f := 1 - a - (1 + a) * inv
  let term (i k : ℕ) (w : ℝ) : ℝ :=
    w * (((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * inv) * f - 2 * (1 + a) + dropSeq a inv i)
  term 2 3 (1 / 14) + term 3 3 (1 / 14) + term 4 3 (1 / 14) +
    term 5 3 (1 / 14) + term 6 3 (1 / 14) +
    term 7 2 (1 / 6) + term 8 2 (1 / 6) +
    term 9 1 (3 / 14) + term 9 2 (2 / 21)

/-- Rational computable version of `growthGap`. -/
def growthGapQ (a inv : ℚ) : ℚ :=
  let f := 1 - a - (1 + a) * inv
  let term (i k : ℕ) (w : ℚ) : ℚ :=
    w * (((k : ℚ) - ((k * (k - 1) : ℕ) : ℚ) / 2 * inv) * f - 2 * (1 + a) + dropSeqQ a inv i)
  term 2 3 (1 / 14) + term 3 3 (1 / 14) + term 4 3 (1 / 14) +
    term 5 3 (1 / 14) + term 6 3 (1 / 14) +
    term 7 2 (1 / 6) + term 8 2 (1 / 6) +
    term 9 1 (3 / 14) + term 9 2 (2 / 21)

lemma growthGapQ_cast (a inv : ℚ) :
    (growthGapQ a inv : ℝ) = growthGap (a : ℝ) (inv : ℝ) := by
  unfold growthGapQ growthGap
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_one, Rat.cast_natCast, dropSeqQ_cast]

lemma dropSeq_antitone {a₁ a₂ inv₁ inv₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hi₁ : 0 ≤ inv₁) (hi : inv₁ ≤ inv₂)
    (hf₂ : 0 ≤ 1 - a₂ - (1 + a₂) * inv₂) (i : ℕ) :
    0 ≤ dropSeq a₂ inv₂ i ∧ dropSeq a₂ inv₂ i ≤ dropSeq a₁ inv₁ i := by
  have hf_le : 1 - a₂ - (1 + a₂) * inv₂ ≤ 1 - a₁ - (1 + a₁) * inv₁ := by nlinarith
  have hd1 : 0 < 3 + inv₁ := by linarith
  have hd2 : 0 < 3 + inv₂ := by linarith
  induction i with
  | zero => simp [dropSeq]
  | succ i ih =>
    obtain ⟨h0, hle⟩ := ih
    simp only [dropSeq]
    constructor
    · exact div_nonneg (by linarith) (le_of_lt hd2)
    · have hnum : 3 * dropSeq a₂ inv₂ i + (1 - a₂ - (1 + a₂) * inv₂) ≤
          3 * dropSeq a₁ inv₁ i + (1 - a₁ - (1 + a₁) * inv₁) := by linarith
      have hnum0 : 0 ≤ 3 * dropSeq a₂ inv₂ i + (1 - a₂ - (1 + a₂) * inv₂) := by linarith
      calc (3 * dropSeq a₂ inv₂ i + (1 - a₂ - (1 + a₂) * inv₂)) / (3 + inv₂)
          ≤ (3 * dropSeq a₂ inv₂ i + (1 - a₂ - (1 + a₂) * inv₂)) / (3 + inv₁) :=
            div_le_div_of_nonneg_left hnum0 hd1 (by linarith)
        _ ≤ (3 * dropSeq a₁ inv₁ i + (1 - a₁ - (1 + a₁) * inv₁)) / (3 + inv₁) :=
            div_le_div_of_nonneg_right hnum (le_of_lt hd1)

lemma growthGap_antitone {a₁ a₂ inv₁ inv₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂)
    (hi₁ : 0 ≤ inv₁) (hi : inv₁ ≤ inv₂) (hi₂ : inv₂ ≤ 1 / 44)
    (hf₂ : 0 ≤ 1 - a₂ - (1 + a₂) * inv₂) :
    growthGap a₂ inv₂ ≤ growthGap a₁ inv₁ := by
  have hf_le : 1 - a₂ - (1 + a₂) * inv₂ ≤ 1 - a₁ - (1 + a₁) * inv₁ := by nlinarith
  have hterm : ∀ (i k : ℕ) (w : ℝ), 1 ≤ k → k ≤ 3 → 0 ≤ w →
      w * (((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * inv₂) * (1 - a₂ - (1 + a₂) * inv₂) -
        2 * (1 + a₂) + dropSeq a₂ inv₂ i) ≤
      w * (((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * inv₁) * (1 - a₁ - (1 + a₁) * inv₁) -
        2 * (1 + a₁) + dropSeq a₁ inv₁ i) := by
    intro i k w hk1 hk3 hw
    have hdrop := (dropSeq_antitone ha₁ ha hi₁ hi hf₂ i).2
    have hcoeff_nn : 0 ≤ (k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * inv₂ := by
      have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl <;> norm_num <;> linarith
    have hcoeff_le : (k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * inv₂ ≤
        (k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * inv₁ := by
      have hnn : 0 ≤ ((k * (k - 1) : ℕ) : ℝ) / 2 := by positivity
      nlinarith
    have hprod : ((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * inv₂) * (1 - a₂ - (1 + a₂) * inv₂) ≤
        ((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * inv₁) * (1 - a₁ - (1 + a₁) * inv₁) :=
      mul_le_mul hcoeff_le hf_le hf₂ (le_trans hcoeff_nn hcoeff_le)
    exact mul_le_mul_of_nonneg_left (by linarith) hw
  unfold growthGap
  have t2 := hterm 2 3 (1 / 14) (by omega) (by omega) (by norm_num)
  have t3 := hterm 3 3 (1 / 14) (by omega) (by omega) (by norm_num)
  have t4 := hterm 4 3 (1 / 14) (by omega) (by omega) (by norm_num)
  have t5 := hterm 5 3 (1 / 14) (by omega) (by omega) (by norm_num)
  have t6 := hterm 6 3 (1 / 14) (by omega) (by omega) (by norm_num)
  have t7 := hterm 7 2 (1 / 6) (by omega) (by omega) (by norm_num)
  have t8 := hterm 8 2 (1 / 6) (by omega) (by omega) (by norm_num)
  have t9a := hterm 9 1 (3 / 14) (by omega) (by omega) (by norm_num)
  have t9b := hterm 9 2 (2 / 21) (by omega) (by omega) (by norm_num)
  linarith

/-- Order-5 Taylor upper bound for `Real.exp x` on `[0, 1]`. -/
lemma exp_le_taylor5 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have h := Real.exp_bound' hx0 hx1 (n := 5) (by omega)
  have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial, Nat.cast_one, div_one, pow_one, Nat.cast_mul]
    ring
  have htail : x ^ 5 * ((5 : ℕ) + 1) / ((Nat.factorial 5 : ℕ) * (5 : ℕ)) = x ^ 5 / 100 := by
    norm_num [Nat.factorial]; ring
  rw [hsum, htail] at h
  exact h

/-- Certified positivity of `growthGap` (`> 1/100`) for every `L ≥ 1` at `b = 44 L`. -/
theorem growthGap_pos_for_all_L {L : ℕ} (hL : 1 ≤ L) :
    let b : ℝ := 44 * (L : ℝ)
    let a : ℝ := (1 + 1 / b) ^ (10 * L + 1) * (1 + (4 * (L : ℝ) - 3) / b) - 1
    0 < 1 - a - (1 + a) * (1 / b) ∧ 1 / 100 < growthGap a (1 / b) := by
  intro b a
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbpos : 0 < b := by positivity
  have hinv_nn : 0 ≤ 1 / b := by positivity
  have ha_nn : 0 ≤ a := by
    have h1 : (1 : ℝ) ≤ (1 + 1 / b) ^ (10 * L + 1) := one_le_pow₀ (by linarith)
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    have h2 : (1 : ℝ) ≤ 1 + (4 * (L : ℝ) - 3) / b := by
      have : 0 ≤ (4 * (L : ℝ) - 3) / b := div_nonneg (by linarith) (le_of_lt hbpos)
      linarith
    have : 1 ≤ (1 + 1 / b) ^ (10 * L + 1) * (1 + (4 * (L : ℝ) - 3) / b) := by nlinarith
    dsimp only [a]; linarith
  -- Helper: check a rational box (lo, facQ, uQ) given lo ≤ L and (1 + (4L-3)/b) ≤ facQ
  have hbox : ∀ (lo : ℕ) (hlo : 1 ≤ lo) (hloL : lo ≤ L) (uQ facQ : ℚ),
      let zQ : ℚ := (10 * lo + 1 : ℚ) / (44 * lo)
      (1 + zQ + zQ ^ 2 / 2 + zQ ^ 3 / 6 + zQ ^ 4 / 24 + zQ ^ 5 / 100 ≤ uQ) →
      1 + (4 * (L : ℝ) - 3) / b ≤ (facQ : ℝ) →
      (0 : ℚ) < 1 - (uQ * facQ - 1) - (1 + (uQ * facQ - 1)) * (1 / (44 * lo)) →
      (1 / 100 : ℚ) < growthGapQ (uQ * facQ - 1) (1 / (44 * lo)) →
      0 < 1 - a - (1 + a) * (1 / b) ∧ 1 / 100 < growthGap a (1 / b) := by
    intro lo hlo hloL uQ facQ zQ htay hfac hfQ hgQ
    have hlo_r : (lo : ℝ) ≤ (L : ℝ) := by exact_mod_cast hloL
    have hlo_pos : (0 : ℝ) < (lo : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_le : 1 / b ≤ ((1 / (44 * lo : ℚ) : ℚ) : ℝ) := by
      push_cast
      rw [one_div_le_one_div hbpos (by positivity)]
      dsimp only [b]; linarith
    have hinv2_le : ((1 / (44 * lo : ℚ) : ℚ) : ℝ) ≤ 1 / 44 := by
      push_cast
      have : (1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      linarith
    have hz_le : ((10 * L + 1 : ℕ) : ℝ) / b ≤ (zQ : ℝ) := by
      have h1 : ((10 * L + 1 : ℕ) : ℝ) / b = 10 / 44 + 1 / (44 * (L : ℝ)) := by
        dsimp only [b]; push_cast; field_simp [ne_of_gt hLpos]
      have h2 : (zQ : ℝ) = 10 / 44 + 1 / (44 * (lo : ℝ)) := by
        dsimp only [zQ]; push_cast; field_simp [ne_of_gt hlo_pos]
      rw [h1, h2]
      have : 1 / (44 * (L : ℝ)) ≤ 1 / (44 * (lo : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hzQ0 : (0 : ℝ) ≤ (zQ : ℝ) := by dsimp only [zQ]; push_cast; positivity
    have hzQ1 : (zQ : ℝ) ≤ 1 := by
      dsimp only [zQ]; push_cast
      have : (1 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
      rw [div_le_one (by positivity)]
      linarith
    have hpow_le_u : (1 + 1 / b) ^ (10 * L + 1) ≤ (uQ : ℝ) := by
      have h1 : (1 + 1 / b) ^ (10 * L + 1) ≤ Real.exp (((10 * L + 1 : ℕ) : ℝ) / b) := by
        have hstep : 1 + 1 / b ≤ Real.exp (1 / b) := by linarith [Real.add_one_le_exp (1 / b)]
        calc (1 + 1 / b) ^ (10 * L + 1)
            ≤ (Real.exp (1 / b)) ^ (10 * L + 1) := pow_le_pow_left₀ (by positivity) hstep _
          _ = Real.exp (((10 * L + 1 : ℕ) : ℝ) * (1 / b)) := (Real.exp_natCast_mul _ _).symm
          _ = Real.exp (((10 * L + 1 : ℕ) : ℝ) / b) := by ring_nf
      have h2 : Real.exp (((10 * L + 1 : ℕ) : ℝ) / b) ≤ Real.exp (zQ : ℝ) :=
        Real.exp_le_exp.mpr hz_le
      have h3 := exp_le_taylor5 hzQ0 hzQ1
      have h4 : (1 : ℝ) + (zQ : ℝ) + (zQ : ℝ) ^ 2 / 2 + (zQ : ℝ) ^ 3 / 6 + (zQ : ℝ) ^ 4 / 24 +
          (zQ : ℝ) ^ 5 / 100 ≤ (uQ : ℝ) := by exact_mod_cast htay
      linarith
    have ha_le : a ≤ ((uQ * facQ - 1 : ℚ) : ℝ) := by
      have hfac0 : 0 ≤ 1 + (4 * (L : ℝ) - 3) / b := by
        have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        have : 0 ≤ (4 * (L : ℝ) - 3) / b := div_nonneg (by linarith) (le_of_lt hbpos)
        linarith
      have hu0 : 0 ≤ (uQ : ℝ) := le_trans (by positivity) hpow_le_u
      have hmul : (1 + 1 / b) ^ (10 * L + 1) * (1 + (4 * (L : ℝ) - 3) / b) ≤
          (uQ : ℝ) * (facQ : ℝ) :=
        mul_le_mul hpow_le_u hfac hfac0 hu0
      push_cast; dsimp only [a]; linarith
    have hf2_pos : 0 < 1 - ((uQ * facQ - 1 : ℚ) : ℝ) -
        (1 + ((uQ * facQ - 1 : ℚ) : ℝ)) * ((1 / (44 * lo : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hfQ
    have hg2_gt : (1 / 100 : ℝ) <
        growthGap ((uQ * facQ - 1 : ℚ) : ℝ) ((1 / (44 * lo : ℚ) : ℚ) : ℝ) := by
      rw [← growthGapQ_cast]
      have hcast : ((1 / 100 : ℚ) : ℝ) < (growthGapQ (uQ * facQ - 1) (1 / (44 * lo : ℚ)) : ℝ) :=
        Rat.cast_lt.mpr hgQ
      simpa using hcast
    have hanti := growthGap_antitone ha_nn ha_le hinv_nn hinv_le hinv2_le (le_of_lt hf2_pos)
    refine ⟨?_, lt_of_lt_of_le hg2_gt hanti⟩
    nlinarith
  -- Helper: bound 1 + (4L - 3)/(44L) on L ≤ hi or for all L
  have hfac_hi : ∀ (hi : ℕ), 1 ≤ hi → L ≤ hi →
      1 + (4 * (L : ℝ) - 3) / b ≤ ((1 + (4 * (hi : ℚ) - 3) / (44 * hi) : ℚ) : ℝ) := by
    intro hi hhi hLhi
    have hhi_r : (L : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hLhi
    have hhi_pos : (0 : ℝ) < (hi : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (4 * (L : ℝ) - 3) / b = 4 / 44 - 3 / (44 * (L : ℝ)) := by
      dsimp only [b]; field_simp [ne_of_gt hLpos]
    have h2 : ((1 + (4 * (hi : ℚ) - 3) / (44 * hi) : ℚ) : ℝ) = 1 + 4 / 44 - 3 / (44 * (hi : ℝ)) := by
      push_cast; field_simp [ne_of_gt hhi_pos]; ring
    rw [h1, h2]
    have h3 : 3 / (44 * (hi : ℝ)) ≤ 3 / (44 * (L : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hfac_inf : 1 + (4 * (L : ℝ) - 3) / b ≤ ((1 + 4 / 44 : ℚ) : ℝ) := by
    have h1 : (4 * (L : ℝ) - 3) / b = 4 / 44 - 3 / (44 * (L : ℝ)) := by
      dsimp only [b]; field_simp [ne_of_gt hLpos]
    have h2 : ((1 + 4 / 44 : ℚ) : ℝ) = 1 + 4 / 44 := by norm_num
    rw [h1, h2]
    have : 0 ≤ 3 / (44 * (L : ℝ)) := by positivity
    linarith
  -- Cover all L ≥ 1 with 8 verified rational boxes
  by_cases h1 : L ≤ 1
  · exact hbox 1 (by omega) (by omega) (1285 / 1000) (1 + (4 * 1 - 3) / (44 * 1))
      (by norm_num) (hfac_hi 1 (by omega) h1) (by norm_num) (by norm_num [growthGapQ, dropSeqQ])
  · by_cases h2 : L ≤ 2
    · exact hbox 2 (by omega) (by omega) (1270 / 1000) (1 + (4 * 2 - 3) / (44 * 2))
        (by norm_num) (hfac_hi 2 (by omega) h2) (by norm_num) (by norm_num [growthGapQ, dropSeqQ])
    · by_cases h3 : L ≤ 3
      · exact hbox 3 (by omega) (by omega) (1265 / 1000) (1 + (4 * 3 - 3) / (44 * 3))
          (by norm_num) (hfac_hi 3 (by omega) h3) (by norm_num) (by norm_num [growthGapQ, dropSeqQ])
      · by_cases h5 : L ≤ 5
        · exact hbox 4 (by omega) (by omega) (1263 / 1000) (1 + (4 * 5 - 3) / (44 * 5))
            (by norm_num) (hfac_hi 5 (by omega) h5) (by norm_num) (by norm_num [growthGapQ, dropSeqQ])
        · by_cases h8 : L ≤ 8
          · exact hbox 6 (by omega) (by omega) (1260 / 1000) (1 + (4 * 8 - 3) / (44 * 8))
              (by norm_num) (hfac_hi 8 (by omega) h8) (by norm_num) (by norm_num [growthGapQ, dropSeqQ])
          · by_cases h14 : L ≤ 14
            · exact hbox 9 (by omega) (by omega) (1259 / 1000) (1 + (4 * 14 - 3) / (44 * 14))
                (by norm_num) (hfac_hi 14 (by omega) h14) (by norm_num) (by norm_num [growthGapQ, dropSeqQ])
            · by_cases h31 : L ≤ 31
              · exact hbox 15 (by omega) (by omega) (12572 / 10000) (1 + (4 * 31 - 3) / (44 * 31))
                  (by norm_num) (hfac_hi 31 (by omega) h31) (by norm_num) (by norm_num [growthGapQ, dropSeqQ])
              · exact hbox 32 (by omega) (by omega) (12561 / 10000) (1 + 4 / 44)
                  (by norm_num) hfac_inf (by norm_num) (by norm_num [growthGapQ, dropSeqQ])

/-- Pure algebraic weighted-sum contradiction from `growthGap a inv > 0`. -/
lemma growthGap_contradiction {a inv D E : ℝ} {e : Fin 10 → ℝ}
    (hD : 0 < D) (hgap : 0 < growthGap a inv) (he1 : 0 ≤ e 1)
    (hE : E = e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9)
    (hstep : ∀ (i : Fin 10), 1 ≤ i.val → ∀ k : ℕ,
      (((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * inv) * (1 - a - (1 + a) * inv) -
        2 * (1 + a) + dropSeq a inv i.val) * D + E ≤
      ((2 : ℝ) ^ (k + 1) - 2) * e i) : False := by
  have b2 := hstep 2 (by decide) 3
  have b3 := hstep 3 (by decide) 3
  have b4 := hstep 4 (by decide) 3
  have b5 := hstep 5 (by decide) 3
  have b6 := hstep 6 (by decide) 3
  have b7 := hstep 7 (by decide) 2
  have b8 := hstep 8 (by decide) 2
  have b9a := hstep 9 (by decide) 1
  have b9b := hstep 9 (by decide) 2
  have hv2 : (2 : Fin 10).val = 2 := rfl
  have hv3 : (3 : Fin 10).val = 3 := rfl
  have hv4 : (4 : Fin 10).val = 4 := rfl
  have hv5 : (5 : Fin 10).val = 5 := rfl
  have hv6 : (6 : Fin 10).val = 6 := rfl
  have hv7 : (7 : Fin 10).val = 7 := rfl
  have hv8 : (8 : Fin 10).val = 8 := rfl
  have hv9 : (9 : Fin 10).val = 9 := rfl
  rw [hv2] at b2; rw [hv3] at b3; rw [hv4] at b4; rw [hv5] at b5; rw [hv6] at b6
  rw [hv7] at b7; rw [hv8] at b8; rw [hv9] at b9a b9b
  norm_num only [Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_zero,
    Nat.cast_one] at b2 b3 b4 b5 b6 b7 b8 b9a b9b
  have hcomb : growthGap a inv * D + E ≤ e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 := by
    unfold growthGap
    norm_num only
    linarith
  have hpos : 0 < growthGap a inv * D := mul_pos hgap hD
  linarith

/-- Ten-coordinate product law `(X^{Fin 10 → Fin m}, Y^{Fin 10 → Fin m})`. -/
def tenΩ {G : Type} [AddCommGroup G] [Fintype G] {m : ℕ} (X Y : FinLaw G) :
    FinLaw (((Fin 10 → Fin m) → G) × ((Fin 10 → Fin m) → G)) :=
  (FinLaw.pi (fun _ : Fin 10 → Fin m => X)).prod (FinLaw.pi (fun _ : Fin 10 → Fin m => Y))

/-- Coordinate `j` linear combination of the `X`-array. -/
def tenA {G : Type} [AddCommGroup G] {m : ℕ} (j : Fin 10)
    (xy : ((Fin 10 → Fin m) → G) × ((Fin 10 → Fin m) → G)) : G :=
  ∑ i : Fin 10 → Fin m, (i j).val • xy.1 i

/-- Coordinate `j` linear combination of the `Y`-array. -/
def tenA' {G : Type} [AddCommGroup G] {m : ℕ} (j : Fin 10)
    (xy : ((Fin 10 → Fin m) → G) × ((Fin 10 → Fin m) → G)) : G :=
  ∑ i : Fin 10 → Fin m, (i j).val • xy.2 i

/-- Coordinate `j` sum `A_j + A'_j`. -/
def tenZ {G : Type} [AddCommGroup G] {m : ℕ} (j : Fin 10)
    (xy : ((Fin 10 → Fin m) → G) × ((Fin 10 → Fin m) → G)) : G :=
  tenA j xy + tenA' j xy

/-- Prefix `(Z_0, ..., Z_{k-1})` of the ten-coordinate sum array. -/
def tenZpref {G : Type} [AddCommGroup G] {m : ℕ} (k : ℕ) (hk : k ≤ 10)
    (xy : ((Fin 10 → Fin m) → G) × ((Fin 10 → Fin m) → G)) : Fin k → G :=
  fun j => tenZ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩ xy

/-- Prefix drop `s_i = H(Z_0) - H(Z_i | Z_{<i})` of the ten-coordinate array. -/
noncomputable def tenS {G : Type} [AddCommGroup G] [Fintype G] {m : ℕ}
    (X Y : FinLaw G) (i : Fin 10) : ℝ :=
  shannonH ((tenΩ (m := m) X Y).map (tenZ 0)) -
    condH ((tenΩ (m := m) X Y).map (fun xy => (tenZ i xy, tenZpref i.val (le_of_lt i.isLt) xy)))

/-- Conditional mutual information `e_i = I(A_0 : Z_i | Z_{<i})` of the ten-coordinate array. -/
noncomputable def tenE {G : Type} [AddCommGroup G] [Fintype G] {m : ℕ}
    (X Y : FinLaw G) (i : Fin 10) : ℝ :=
  condMutInfo ((tenΩ (m := m) X Y).map (fun xy => ((tenA 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy)))

/-- Cumulative mutual information `E_k = H(A_0 | Z_0) - H(A_0 | Z_{\le k})` (`k ≤ 9`). -/
noncomputable def tenEof {G : Type} [AddCommGroup G] [Fintype G] {m : ℕ}
    (X Y : FinLaw G) (k : ℕ) (hk : k ≤ 9) : ℝ :=
  condH ((tenΩ (m := m) X Y).map (fun xy => (tenA 0 xy, tenZpref 1 (by omega) xy))) -
    condH ((tenΩ (m := m) X Y).map (fun xy => (tenA 0 xy, tenZpref (k + 1) (by omega) xy)))

/-- Pivoting on the single coordinate `(1, 0, ..., 0)` splits off one copy of `X` from `A_0`. -/
lemma ten_coord_A0_split {G : Type} [AddCommGroup G] [Fintype G]
    {m : ℕ} (hm : 2 ≤ m) (X : FinLaw G) :
    ∃ W : FinLaw G,
      (FinLaw.pi (fun _ : Fin 10 → Fin m => X)).map
        (fun x => ∑ i : Fin 10 → Fin m, (i 0).val • x i) = X.convAdd W := by
  let Idx := Fin 10 → Fin m
  let iPivot : Idx := fun j => if j = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hsp := pi_split_equiv (fun _ : Idx => X) ({iPivot} : Finset Idx)
  let e : (Idx → G) ≃ (↥({iPivot} : Finset Idx) → G) × (↥(({iPivot} : Finset Idx)ᶜ) → G) :=
    { toFun := fun v => (fun i => v i.1, fun i => v i.1)
      invFun := fun pq i =>
        if h : i ∈ ({iPivot} : Finset Idx) then pq.1 ⟨i, h⟩ else pq.2 ⟨i, Finset.mem_compl.mpr h⟩
      left_inv := fun v => funext fun i => by by_cases h : i ∈ ({iPivot} : Finset Idx) <;> simp [h]
      right_inv := fun ⟨p, q⟩ => Prod.ext (funext fun i => by simp [i.2])
        (funext fun i => by have h : i.1 ∉ ({iPivot} : Finset Idx) := Finset.mem_compl.mp i.2; simp [h]) }
  have hsum : (fun x : Idx → G => ∑ i : Idx, (i 0).val • x i) =
      (fun pq : (↥({iPivot} : Finset Idx) → G) × (↥(({iPivot} : Finset Idx)ᶜ) → G) =>
        pq.1 ⟨iPivot, Finset.mem_singleton_self iPivot⟩ +
          ∑ i : ↥(({iPivot} : Finset Idx)ᶜ), (i.1 0).val • pq.2 i) ∘ e := by
    funext x; dsimp only [Function.comp_apply, e]
    have hpart : (Finset.univ : Finset Idx) = {iPivot} ∪ ({iPivot} : Finset Idx)ᶜ :=
      (Finset.union_compl _).symm
    rw [hpart, Finset.sum_union disjoint_compl_right, Finset.sum_singleton,
      ← Finset.sum_attach (({iPivot} : Finset Idx)ᶜ)]
    congr 1; simp [iPivot]
  rw [hsum, ← FinLaw.map_comp, hsp,
    prod_map_add (FinLaw.pi (fun _ : ↥({iPivot} : Finset Idx) => X))
      (FinLaw.pi (fun _ : ↥(({iPivot} : Finset Idx)ᶜ) => X))
      (fun p => p ⟨iPivot, Finset.mem_singleton_self iPivot⟩)
      (fun q => ∑ i : ↥(({iPivot} : Finset Idx)ᶜ), (i.1 0).val • q i),
    pi_map_eval]
  exact ⟨_, rfl⟩

/-- Projection estimate for the ten-coordinate array: `d + E_9 ≤ D + t / b`. -/
lemma ten_coord_proj_bound {G : Type} [AddCommGroup G] [Fintype G]
    {m : ℕ} (hm : 2 ≤ m) {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b) :
    let Ω := tenΩ (m := m) ctx.X ctx.Y
    let t := (shannonH (Ω.map (tenA 0)) + shannonH (Ω.map (tenA' 0))) / 2 - ctx.h
    let d := shannonH (Ω.map (tenZ 0)) - ctx.h - t
    let E9 := condH (Ω.map (fun xy => (tenA 0 xy, tenZpref 1 (by omega) xy))) -
      condH (Ω.map (fun xy => (tenA 0 xy, tenZpref 10 (le_refl 10) xy)))
    d + E9 ≤ ctx.D + t / b := by
  intro Ω t d E9
  let Idx := Fin 10 → Fin m
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let assign : Fin (Fintype.card Idx) → Bool := fun _ => true
  let M : Fin 1 → Fin (Fintype.card Idx) → ℤ := fun _ k => ((eIdx.symm k) 0).val
  let i₀ : Idx := fun j => if j = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let piv : Fin 1 ↪ Fin (Fintype.card Idx) :=
    ⟨fun _ => eIdx i₀, fun a b _ => Subsingleton.elim a b⟩
  have hpiv : ∀ j l : Fin 1, M j (piv l) = if j = l then 1 else 0 := by
    intro j l; rw [Subsingleton.elim j l]; simp only [↓reduceIte]
    change ((eIdx.symm (eIdx i₀)) 0).val = (1 : ℤ)
    rw [eIdx.symm_apply_apply]; simp [i₀]
  have hproj := projection_estimate ctx assign M piv hpiv
  dsimp only at hproj
  set Ω' := (FinLaw.pi (fun _ : Fin (Fintype.card Idx) => ctx.X)).prod
    (FinLaw.pi (fun _ : Fin (Fintype.card Idx) => ctx.Y))
  have hΩ_to_Ω' : Ω.map (fun xy => (fun k => xy.1 (eIdx.symm k), fun k => xy.2 (eIdx.symm k))) = Ω' := by
    have hp := FinLaw.map_prod_map (FinLaw.pi (fun _ : Idx => ctx.X))
      (FinLaw.pi (fun _ : Idx => ctx.Y)) (fun x k => x (eIdx.symm k)) (fun y k => y (eIdx.symm k))
    rw [pi_map_reindex eIdx (fun _ => ctx.X), pi_map_reindex eIdx (fun _ => ctx.Y)] at hp
    exact hp
  have hlinX : ∀ x : Idx → G, linComb (M 0) (fun k => x (eIdx.symm k)) = ∑ i : Idx, (i 0).val • x i := by
    intro x; unfold linComb M
    rw [← Fintype.sum_equiv eIdx (fun i => ((i 0).val : ℤ) • x i)
      (fun k => ((eIdx.symm k 0).val : ℤ) • x (eIdx.symm k)) (fun i => by simp)]
    refine Finset.sum_congr rfl (fun i _ => natCast_zsmul _ _)
  have hHP : shannonH (Ω'.map (fun xy j => linComb (M j) xy.1)) = shannonH (Ω.map (tenA 0)) := by
    rw [← hΩ_to_Ω', FinLaw.map_comp]
    refine shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
      (fun xy => by dsimp only [Function.comp_apply, tenA]; exact hlinX xy.1)
      (fun xy => funext fun j => by
        rw [Subsingleton.elim j 0]; dsimp only [Function.comp_apply, tenA]; exact (hlinX xy.1).symm)
  have hHP' : shannonH (Ω'.map (fun xy j => linComb (M j) xy.2)) = shannonH (Ω.map (tenA' 0)) := by
    rw [← hΩ_to_Ω', FinLaw.map_comp]
    refine shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
      (fun xy => by dsimp only [Function.comp_apply, tenA']; exact hlinX xy.2)
      (fun xy => funext fun j => by
        rw [Subsingleton.elim j 0]; dsimp only [Function.comp_apply, tenA']; exact (hlinX xy.2).symm)
  have hHPP' : shannonH (Ω'.map (fun xy => (fun j => linComb (M j) xy.1) + (fun j => linComb (M j) xy.2))) =
      shannonH (Ω.map (tenZ 0)) := by
    rw [← hΩ_to_Ω', FinLaw.map_comp]
    refine shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
      (fun xy => by
        change linComb (M 0) (fun k => xy.1 (eIdx.symm k)) + linComb (M 0) (fun k => xy.2 (eIdx.symm k)) = _
        rw [hlinX, hlinX]; rfl)
      (fun xy => funext fun j => by
        rw [Subsingleton.elim j 0]
        change tenZ 0 xy = linComb (M 0) (fun k => xy.1 (eIdx.symm k)) + linComb (M 0) (fun k => xy.2 (eIdx.symm k))
        rw [hlinX, hlinX]; rfl)
  have hI_ge : E9 ≤
      condMutInfo (Ω'.map (fun xy =>
        (((fun j => linComb (M j) xy.1, fun j => linComb (M j) xy.2),
          fun k => xy.1 k + xy.2 k),
         (fun j => linComb (M j) xy.1) + (fun j => linComb (M j) xy.2)))) := by
    rw [← hΩ_to_Ω', FinLaw.map_comp]
    have hdp1 := condMutInfo_map_fst_le Ω
      (fun xy => (fun j => linComb (M j) (fun k => xy.1 (eIdx.symm k)),
        fun j => linComb (M j) (fun k => xy.2 (eIdx.symm k))))
      (fun xy k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k))
      (fun xy => (fun j => linComb (M j) (fun k => xy.1 (eIdx.symm k))) +
        (fun j => linComb (M j) (fun k => xy.2 (eIdx.symm k))))
      (fun pp => pp.1 0)
    have hdp2 := condMutInfo_map_fst_le Ω
      (fun xy k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k))
      (fun xy => tenA 0 xy)
      (fun xy => tenZ 0 xy)
      (fun q (j : Fin 10) => ∑ i : Idx, (i j).val • q (eIdx i))
    have hsymm : condMutInfo (Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))) =
        condMutInfo (Ω.map (fun xy => ((fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k), tenA 0 xy), tenZ 0 xy))) := by
      unfold condMutInfo
      have h1 : (Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))).map
            (fun p => (p.1.1, p.2)) =
          (Ω.map (fun xy => ((fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k), tenA 0 xy), tenZ 0 xy))).map
            (fun p => (p.1.2, p.2)) := by rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      have h2 : (Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))).map
            (fun p => (p.1.2, p.2)) =
          (Ω.map (fun xy => ((fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k), tenA 0 xy), tenZ 0 xy))).map
            (fun p => (p.1.1, p.2)) := by rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      have h3 : (Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))).map Prod.snd =
          (Ω.map (fun xy => ((fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k), tenA 0 xy), tenZ 0 xy))).map Prod.snd := by
        rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      have h4 : shannonH (Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))) =
          shannonH (Ω.map (fun xy => ((fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k), tenA 0 xy), tenZ 0 xy))) :=
        shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1.swap, p.2)) (fun p => (p.1.swap, p.2))
          (fun _ => rfl) (fun _ => rfl)
      rw [h1, h2, h3, h4]; ring
    have hdp1_lhs : condMutInfo (Ω.map (fun xy =>
          ((linComb (M 0) (fun k => xy.1 (eIdx.symm k)), fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)),
           (fun j => linComb (M j) (fun k => xy.1 (eIdx.symm k))) +
             (fun j => linComb (M j) (fun k => xy.2 (eIdx.symm k)))))) =
        condMutInfo (Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))) := by
      unfold condMutInfo
      have hA_eq : ∀ xy : (Idx → G) × (Idx → G), linComb (M 0) (fun k => xy.1 (eIdx.symm k)) = tenA 0 xy :=
        fun xy => hlinX xy.1
      have hZ_eq : ∀ (xy : (Idx → G) × (Idx → G)) (j : Fin 1),
          ((fun j => linComb (M j) (fun k => xy.1 (eIdx.symm k))) +
            (fun j => linComb (M j) (fun k => xy.2 (eIdx.symm k)))) j = tenZ 0 xy := by
        intro xy j; rw [Subsingleton.elim j 0]
        change linComb (M 0) (fun k => xy.1 (eIdx.symm k)) + linComb (M 0) (fun k => xy.2 (eIdx.symm k)) = _
        rw [hlinX, hlinX]; rfl
      have h1 : shannonH ((Ω.map (fun xy =>
            ((linComb (M 0) (fun k => xy.1 (eIdx.symm k)), fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)),
             (fun j => linComb (M j) (fun k => xy.1 (eIdx.symm k))) +
               (fun j => linComb (M j) (fun k => xy.2 (eIdx.symm k)))))).map (fun p => (p.1.1, p.2))) =
          shannonH ((Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))).map
            (fun p => (p.1.1, p.2))) := by
        rw [FinLaw.map_comp, FinLaw.map_comp]
        exact shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, p.2 0)) (fun q => (q.1, fun _ => q.2))
          (fun xy => Prod.ext (hA_eq xy) (hZ_eq xy 0))
          (fun xy => Prod.ext (hA_eq xy).symm (funext fun j => (hZ_eq xy j).symm))
      have h2 : shannonH ((Ω.map (fun xy =>
            ((linComb (M 0) (fun k => xy.1 (eIdx.symm k)), fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)),
             (fun j => linComb (M j) (fun k => xy.1 (eIdx.symm k))) +
               (fun j => linComb (M j) (fun k => xy.2 (eIdx.symm k)))))).map (fun p => (p.1.2, p.2))) =
          shannonH ((Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))).map
            (fun p => (p.1.2, p.2))) := by
        rw [FinLaw.map_comp, FinLaw.map_comp]
        exact shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, p.2 0)) (fun q => (q.1, fun _ => q.2))
          (fun xy => Prod.ext rfl (hZ_eq xy 0))
          (fun xy => Prod.ext rfl (funext fun j => (hZ_eq xy j).symm))
      have h3 : shannonH (Ω.map (fun xy =>
            ((linComb (M 0) (fun k => xy.1 (eIdx.symm k)), fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)),
             (fun j => linComb (M j) (fun k => xy.1 (eIdx.symm k))) +
               (fun j => linComb (M j) (fun k => xy.2 (eIdx.symm k)))))) =
          shannonH (Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))) :=
        shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, p.2 0)) (fun q => (q.1, fun _ => q.2))
          (fun xy => Prod.ext (Prod.ext (hA_eq xy) rfl) (hZ_eq xy 0))
          (fun xy => Prod.ext (Prod.ext (hA_eq xy).symm rfl) (funext fun j => (hZ_eq xy j).symm))
      have h4 : shannonH ((Ω.map (fun xy =>
            ((linComb (M 0) (fun k => xy.1 (eIdx.symm k)), fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)),
             (fun j => linComb (M j) (fun k => xy.1 (eIdx.symm k))) +
               (fun j => linComb (M j) (fun k => xy.2 (eIdx.symm k)))))).map Prod.snd) =
          shannonH ((Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))).map Prod.snd) := by
        rw [FinLaw.map_comp, FinLaw.map_comp]
        exact shannonH_map_eq_of_bij Ω _ _ (fun f => f 0) (fun g _ => g)
          (fun xy => hZ_eq xy 0) (fun xy => funext fun j => (hZ_eq xy j).symm)
      rw [h1, h2, h3, h4]
    have hdp2_lhs : condMutInfo (Ω.map (fun xy =>
          (((fun j : Fin 10 => ∑ i : Idx, (i j).val • (xy.1 (eIdx.symm (eIdx i)) + xy.2 (eIdx.symm (eIdx i)))),
            tenA 0 xy), tenZ 0 xy))) = E9 := by
      have hZ10 : ∀ xy : (Idx → G) × (Idx → G),
          (fun j : Fin 10 => ∑ i : Idx, (i j).val • (xy.1 (eIdx.symm (eIdx i)) + xy.2 (eIdx.symm (eIdx i)))) =
          tenZpref 10 (le_refl 10) xy := by
        intro xy; funext j; dsimp only [tenZpref, tenZ, tenA, tenA']
        simp_rw [eIdx.symm_apply_apply, smul_add, Finset.sum_add_distrib, Fin.eta]
        rfl
      simp_rw [hZ10]
      unfold condMutInfo
      dsimp only [E9]
      rw [condH_eq_sub, condH_eq_sub]
      have h1 : shannonH ((Ω.map (fun xy => ((tenZpref 10 (le_refl 10) xy, tenA 0 xy), tenZ 0 xy))).map
            (fun p => (p.1.1, p.2))) = shannonH (Ω.map (tenZpref 10 (le_refl 10))) := by
        rw [FinLaw.map_comp]
        exact shannonH_map_eq_of_bij Ω _ _ Prod.fst (fun v => (v, v 0)) (fun _ => rfl) (fun _ => rfl)
      have h2 : shannonH ((Ω.map (fun xy => ((tenZpref 10 (le_refl 10) xy, tenA 0 xy), tenZ 0 xy))).map
            (fun p => (p.1.2, p.2))) = shannonH (Ω.map (fun xy => (tenA 0 xy, tenZpref 1 (by omega) xy))) := by
        rw [FinLaw.map_comp]
        exact shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1, fun _ => p.2)) (fun q => (q.1, q.2 0))
          (fun _ => Prod.ext rfl (funext fun j => by rw [Subsingleton.elim j 0]; rfl))
          (fun _ => rfl)
      have h3 : shannonH (Ω.map (fun xy => ((tenZpref 10 (le_refl 10) xy, tenA 0 xy), tenZ 0 xy))) =
          shannonH (Ω.map (fun xy => (tenA 0 xy, tenZpref 10 (le_refl 10) xy))) :=
        shannonH_map_eq_of_bij Ω _ _ (fun p => (p.1.2, p.1.1)) (fun q => ((q.2, q.1), q.2 0))
          (fun _ => rfl) (fun _ => rfl)
      have h4 : shannonH ((Ω.map (fun xy => ((tenZpref 10 (le_refl 10) xy, tenA 0 xy), tenZ 0 xy))).map Prod.snd) =
          shannonH (Ω.map (tenZpref 1 (by omega))) := by
        rw [FinLaw.map_comp]
        exact shannonH_map_eq_of_bij Ω _ _ (fun g _ => g) (fun v => v 0)
          (fun _ => funext fun j => by rw [Subsingleton.elim j 0]; rfl) (fun _ => rfl)
      have hs1 : (Ω.map (fun xy => (tenA 0 xy, tenZpref 1 (by omega) xy))).snd = Ω.map (tenZpref 1 (by omega)) := by
        unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      have hs10 : (Ω.map (fun xy => (tenA 0 xy, tenZpref 10 (le_refl 10) xy))).snd = Ω.map (tenZpref 10 (le_refl 10)) := by
        unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      rw [h1, h2, h3, h4, hs1, hs10]; ring
    have hdp1' : condMutInfo (Ω.map (fun xy => ((tenA 0 xy, fun k => xy.1 (eIdx.symm k) + xy.2 (eIdx.symm k)), tenZ 0 xy))) ≤
        condMutInfo (Ω.map ((fun xy =>
          (((fun j => linComb (M j) xy.1, fun j => linComb (M j) xy.2), fun k => xy.1 k + xy.2 k),
           (fun j => linComb (M j) xy.1) + fun j => linComb (M j) xy.2)) ∘
          fun xy => (fun k => xy.1 (eIdx.symm k), fun k => xy.2 (eIdx.symm k)))) := by
      rw [← hdp1_lhs]; exact hdp1
    rw [hdp2_lhs] at hdp2
    linarith
  have hcolX : (fun k : Fin (Fintype.card Idx) => if assign k then ctx.X else ctx.Y) = fun _ => ctx.X := rfl
  have hcolY : (fun k : Fin (Fintype.card Idx) => if assign k then ctx.Y else ctx.X) = fun _ => ctx.Y := rfl
  simp only [hcolX, hcolY, Nat.cast_one, one_mul] at hproj
  rw [hHP, hHP', hHPP'] at hproj
  dsimp only [d, t] at *
  linarith

/-- `k`-step fixed-sign endpoint comparison on `(Z_i, Z_i + A_0)` and `(Z_i, Z_i + A'_0)` given `Z_{<i}`
    for the ten-coordinate array (`i ≥ 1`). -/
lemma ten_coord_k_step_bound {G : Type} [AddCommGroup G] [Fintype G]
    {m : ℕ} {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    {a : ℝ} (hf_pos : 0 < 1 - a - (1 + a) * (1 / b))
    {i : Fin 10} (hi : 1 ≤ i.val) (k : ℕ)
    (ht_div_b : ((shannonH ((tenΩ (m := m) ctx.X ctx.Y).map (tenA 0)) +
      shannonH ((tenΩ (m := m) ctx.X ctx.Y).map (tenA' 0))) / 2 - ctx.h) / b ≤ a * ctx.D)
    (hdE_le : (shannonH ((tenΩ (m := m) ctx.X ctx.Y).map (tenZ 0)) - ctx.h -
      ((shannonH ((tenΩ (m := m) ctx.X ctx.Y).map (tenA 0)) +
        shannonH ((tenΩ (m := m) ctx.X ctx.Y).map (tenA' 0))) / 2 - ctx.h)) +
      tenEof (m := m) ctx.X ctx.Y 9 (le_refl 9) ≤ (1 + a) * ctx.D)
    (hEi_le : tenEof (m := m) ctx.X ctx.Y i.val (by omega) ≤ tenEof (m := m) ctx.X ctx.Y 9 (le_refl 9))
    (hsi : dropSeq a (1 / b) i.val * ctx.D ≤ tenS (m := m) ctx.X ctx.Y i)
    (hZ_shear_A : (tenΩ (m := m) ctx.X ctx.Y).map
        (fun xy => (tenZ i xy + tenA 0 xy, tenZpref i.val (le_of_lt i.isLt) xy)) =
      (tenΩ (m := m) ctx.X ctx.Y).map
        (fun xy => (tenZ i xy, tenZpref i.val (le_of_lt i.isLt) xy)))
    (hZ_shear_A' : (tenΩ (m := m) ctx.X ctx.Y).map
        (fun xy => (tenZ i xy + tenA' 0 xy, tenZpref i.val (le_of_lt i.isLt) xy)) =
      (tenΩ (m := m) ctx.X ctx.Y).map
        (fun xy => (tenZ i xy, tenZpref i.val (le_of_lt i.isLt) xy)))
    {WX WY : FinLaw G}
    (hWX : (tenΩ (m := m) ctx.X ctx.Y).map (tenA 0) = ctx.X.convAdd WX)
    (hWY : (tenΩ (m := m) ctx.X ctx.Y).map (tenA' 0) = ctx.Y.convAdd WY) :
    (((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / b)) * (1 - a - (1 + a) * (1 / b)) -
        2 * (1 + a) + dropSeq a (1 / b) i.val) * ctx.D +
      tenEof (m := m) ctx.X ctx.Y 9 (le_refl 9) ≤
      ((2 : ℝ) ^ (k + 1) - 2) * tenE (m := m) ctx.X ctx.Y i := by
  let Idx := Fin 10 → Fin m
  let Ω := tenΩ (m := m) ctx.X ctx.Y
  set t := (shannonH (Ω.map (tenA 0)) + shannonH (Ω.map (tenA' 0))) / 2 - ctx.h
  set d := shannonH (Ω.map (tenZ 0)) - ctx.h - t
  set f := 1 - a - (1 + a) * (1 / b)
  have ht_div_b' : t / b ≤ a * ctx.D := ht_div_b
  have hdE_le' : d + tenEof (m := m) ctx.X ctx.Y 9 (le_refl 9) ≤ (1 + a) * ctx.D := hdE_le
  have hbpos : 0 < b := ctx.b_pos
  have hDpos : 0 < ctx.D := ctx.D_pos
  have he_nn : 0 ≤ tenE (m := m) ctx.X ctx.Y i := condMutInfo_nonneg _
  let JA : FinLaw ((G × G) × (Fin i.val → G)) :=
    Ω.map (fun xy => ((tenZ i xy, tenZ i xy + tenA 0 xy), tenZpref i.val (le_of_lt i.isLt) xy))
  let JA' : FinLaw ((G × G) × (Fin i.val → G)) :=
    Ω.map (fun xy => ((tenZ i xy, tenZ i xy + tenA' 0 xy), tenZpref i.val (le_of_lt i.isLt) xy))
  have heqHA : condH (JA.map (fun p => (p.1.1, p.2))) = condH (JA.map (fun p => (p.1.2, p.2))) := by
    unfold JA; rw [FinLaw.map_comp, FinLaw.map_comp]
    exact (hZ_shear_A ▸ rfl)
  have heqHA' : condH (JA'.map (fun p => (p.1.1, p.2))) = condH (JA'.map (fun p => (p.1.2, p.2))) := by
    unfold JA'; rw [FinLaw.map_comp, FinLaw.map_comp]
    exact (hZ_shear_A' ▸ rfl)
  let eCurr : G × (Fin i.val → G) ≃ (Fin (i.val + 1) → G) := (prefixSuccEquiv i.val).symm
  have hH_A_given_Z0 : condH (Ω.map (fun xy => (tenA 0 xy, tenZpref 1 (by omega) xy))) =
      ctx.h + t - d := by
    rw [condH_eq_sub]
    have h1 : shannonH (Ω.map (fun xy => (tenA 0 xy, tenZpref 1 (by omega) xy))) =
        shannonH (Ω.map (tenA 0)) + shannonH (Ω.map (tenA' 0)) := by
      have hbij : shannonH (Ω.map (fun xy => (tenA 0 xy, tenZpref 1 (by omega) xy))) =
          shannonH (Ω.map (fun xy => (tenA 0 xy, tenA' 0 xy))) :=
        shannonH_map_eq_of_bij Ω _ _
          (fun p => (p.1, p.2 0 - p.1))
          (fun q => (q.1, fun _ => q.1 + q.2))
          (fun xy => Prod.ext rfl (by change tenA 0 xy + tenA' 0 xy - tenA 0 xy = tenA' 0 xy; abel))
          (fun xy => Prod.ext rfl (funext fun j => by rw [Subsingleton.elim j 0]; rfl))
      have hprod : Ω.map (fun xy => (tenA 0 xy, tenA' 0 xy)) =
          (Ω.map (tenA 0)).prod (Ω.map (tenA' 0)) := by
        have hA₀ : Ω.map (tenA 0) = (FinLaw.pi (fun _ : Idx => ctx.X)).map (fun x => ∑ l : Idx, (l 0).val • x l) := by
          have h := FinLaw.prod_fst (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
          unfold FinLaw.fst at h; rw [← h, FinLaw.map_comp]; rfl
        have hA'₀ : Ω.map (tenA' 0) = (FinLaw.pi (fun _ : Idx => ctx.Y)).map (fun y => ∑ l : Idx, (l 0).val • y l) := by
          have h := FinLaw.prod_snd (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
          unfold FinLaw.snd at h; rw [← h, FinLaw.map_comp]; rfl
        rw [hA₀, hA'₀]
        exact FinLaw.map_prod_map (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
          (fun x => ∑ l : Idx, (l 0).val • x l) (fun y => ∑ l : Idx, (l 0).val • y l)
      rw [hbij, hprod, shannonH_prod]
    have h2 : shannonH ((Ω.map (fun xy => (tenA 0 xy, tenZpref 1 (by omega) xy))).snd) =
        shannonH (Ω.map (tenZ 0)) := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]
      exact shannonH_map_eq_of_bij Ω _ _ (fun v => v 0) (fun g _ => g)
        (fun _ => rfl) (fun _ => funext fun j => by rw [Subsingleton.elim j 0]; rfl)
    rw [h1, h2]
    dsimp only [t, d]; ring
  have hH_A_eq_A'_pref : ∀ (m' : ℕ) (hm1 : 1 ≤ m') (hm10 : m' ≤ 10),
      condH (Ω.map (fun xy => (tenA' 0 xy, tenZpref m' hm10 xy))) =
      condH (Ω.map (fun xy => (tenA 0 xy, tenZpref m' hm10 xy))) := by
    intro m' hm1 hm10
    rw [condH_eq_sub, condH_eq_sub]
    have hsnd : (Ω.map (fun xy => (tenA' 0 xy, tenZpref m' hm10 xy))).snd =
        (Ω.map (fun xy => (tenA 0 xy, tenZpref m' hm10 xy))).snd := by
      unfold FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    rw [hsnd]; congr 1
    refine shannonH_map_eq_of_bij Ω _ _
      (fun p => (p.2 ⟨0, hm1⟩ - p.1, p.2))
      (fun q => (q.2 ⟨0, hm1⟩ - q.1, q.2))
      (fun xy => Prod.ext (by change tenA 0 xy + tenA' 0 xy - tenA' 0 xy = tenA 0 xy; abel) rfl)
      (fun xy => Prod.ext (by change tenA 0 xy + tenA' 0 xy - tenA 0 xy = tenA' 0 xy; abel) rfl)
  have hJA_D0 : (JA.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))).map (fun xc => (xc.1, eCurr xc.2)) =
      Ω.map (fun xy => (tenA 0 xy, tenZpref (i.val + 1) (by omega) xy)) := by
    unfold JA; rw [FinLaw.map_comp, FinLaw.map_comp]
    apply congrArg (Ω.map); funext xy
    refine Prod.ext (by dsimp only [Function.comp_apply]; abel) (funext fun l => ?_)
    dsimp only [Function.comp_apply, eCurr, prefixSuccEquiv, Equiv.coe_fn_symm_mk, tenZpref]
    by_cases hl : l.val < i.val
    · simp only [hl, ↓reduceDIte]
    · have hleq : l.val = i.val := by have := l.isLt; omega
      simp only [hl, ↓reduceDIte]
      congr 1; exact Fin.ext hleq.symm
  have hJA'_D0 : (JA'.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))).map (fun xc => (xc.1, eCurr xc.2)) =
      Ω.map (fun xy => (tenA' 0 xy, tenZpref (i.val + 1) (by omega) xy)) := by
    unfold JA'; rw [FinLaw.map_comp, FinLaw.map_comp]
    apply congrArg (Ω.map); funext xy
    refine Prod.ext (by dsimp only [Function.comp_apply]; abel) (funext fun l => ?_)
    dsimp only [Function.comp_apply, eCurr, prefixSuccEquiv, Equiv.coe_fn_symm_mk, tenZpref]
    by_cases hl : l.val < i.val
    · simp only [hl, ↓reduceDIte]
    · have hleq : l.val = i.val := by have := l.isLt; omega
      simp only [hl, ↓reduceDIte]
      congr 1; exact Fin.ext hleq.symm
  have hHstar_A : condH (JA.map (fun p => (p.1.2, p.2))) = shannonH (Ω.map (tenZ 0)) - tenS (m := m) ctx.X ctx.Y i := by
    rw [← heqHA]; unfold JA tenS; rw [FinLaw.map_comp]
    change condH (Ω.map (fun xy => (tenZ i xy, tenZpref i.val (le_of_lt i.isLt) xy))) =
      shannonH (Ω.map (tenZ 0)) -
        (shannonH (Ω.map (tenZ 0)) - condH (Ω.map (fun xy => (tenZ i xy, tenZpref i.val (le_of_lt i.isLt) xy))))
    ring
  have hHstar_A' : condH (JA'.map (fun p => (p.1.2, p.2))) = shannonH (Ω.map (tenZ 0)) - tenS (m := m) ctx.X ctx.Y i := by
    rw [← heqHA']; unfold JA' tenS; rw [FinLaw.map_comp]
    change condH (Ω.map (fun xy => (tenZ i xy, tenZpref i.val (le_of_lt i.isLt) xy))) =
      shannonH (Ω.map (tenZ 0)) -
        (shannonH (Ω.map (tenZ 0)) - condH (Ω.map (fun xy => (tenZ i xy, tenZpref i.val (le_of_lt i.isLt) xy))))
    ring
  have hh0_A : condH (JA.map (fun p => (p.1.2, (p.1.1, p.2)))) =
      ctx.h + t - d - tenEof (m := m) ctx.X ctx.Y i.val (by omega) := by
    have h1 : condH (JA.map (fun p => (p.1.2, (p.1.1, p.2)))) =
        condH (JA.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) := by
      rw [condH_eq_sub, condH_eq_sub]
      have hsnd : (JA.map (fun p => (p.1.2, (p.1.1, p.2)))).snd =
          (JA.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))).snd := by
        unfold FinLaw.snd
        conv_lhs => rw [FinLaw.map_comp]
        conv_rhs => rw [FinLaw.map_comp]
        rfl
      have hbij : shannonH (JA.map (fun p => (p.1.2, (p.1.1, p.2)))) =
          shannonH (JA.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) :=
        shannonH_map_eq_of_bij JA _ _ (fun q => (q.1 - q.2.1, q.2)) (fun q => (q.1 + q.2.1, q.2))
          (fun _ => rfl) (fun _ => Prod.ext (by dsimp only; abel) rfl)
      rw [hsnd, hbij]
    have h2 : condH (JA.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) =
        condH (Ω.map (fun xy => (tenA 0 xy, tenZpref (i.val + 1) (by omega) xy))) := by
      rw [← hJA_D0, uh_condH_map_snd_equiv]
    rw [h1, h2]
    unfold tenEof; linarith
  have hh0_A' : condH (JA'.map (fun p => (p.1.2, (p.1.1, p.2)))) =
      ctx.h + t - d - tenEof (m := m) ctx.X ctx.Y i.val (by omega) := by
    have h1 : condH (JA'.map (fun p => (p.1.2, (p.1.1, p.2)))) =
        condH (JA'.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) := by
      rw [condH_eq_sub, condH_eq_sub]
      have hsnd : (JA'.map (fun p => (p.1.2, (p.1.1, p.2)))).snd =
          (JA'.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))).snd := by
        unfold FinLaw.snd
        conv_lhs => rw [FinLaw.map_comp]
        conv_rhs => rw [FinLaw.map_comp]
        rfl
      have hbij : shannonH (JA'.map (fun p => (p.1.2, (p.1.1, p.2)))) =
          shannonH (JA'.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) :=
        shannonH_map_eq_of_bij JA' _ _ (fun q => (q.1 - q.2.1, q.2)) (fun q => (q.1 + q.2.1, q.2))
          (fun _ => rfl) (fun _ => Prod.ext (by dsimp only; abel) rfl)
      rw [hsnd, hbij]
    have h2 : condH (JA'.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) =
        condH (Ω.map (fun xy => (tenA' 0 xy, tenZpref (i.val + 1) (by omega) xy))) := by
      rw [← hJA'_D0, uh_condH_map_snd_equiv]
    rw [h1, h2, hH_A_eq_A'_pref (i.val + 1) (by omega) (by omega)]
    unfold tenEof; linarith
  have he_JA : condMutInfo (JA.map (fun p => ((p.1.2 - p.1.1, p.1.1), p.2))) = tenE (m := m) ctx.X ctx.Y i := by
    have heq : JA.map (fun p => ((p.1.2 - p.1.1, p.1.1), p.2)) =
        Ω.map (fun xy => ((tenA 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy)) := by
      unfold JA; rw [FinLaw.map_comp]; congr 1; funext xy
      exact Prod.ext (Prod.ext (by dsimp only [Function.comp_apply]; abel) rfl) rfl
    rw [heq]; rfl
  have he_JA' : condMutInfo (JA'.map (fun p => ((p.1.2 - p.1.1, p.1.1), p.2))) = tenE (m := m) ctx.X ctx.Y i := by
    have heq : JA'.map (fun p => ((p.1.2 - p.1.1, p.1.1), p.2)) =
        Ω.map (fun xy => ((tenA' 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy)) := by
      unfold JA'; rw [FinLaw.map_comp]; congr 1; funext xy
      exact Prod.ext (Prod.ext (by dsimp only [Function.comp_apply]; abel) rfl) rfl
    rw [heq]
    unfold tenE condMutInfo
    have h1 : shannonH ((Ω.map (fun xy => ((tenA' 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy))).map
          (fun p => (p.1.1, p.2))) =
        shannonH ((Ω.map (fun xy => ((tenA 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy))).map
          (fun p => (p.1.1, p.2))) := by
      rw [FinLaw.map_comp, FinLaw.map_comp]
      exact shannonH_map_eq_of_bij Ω _ _
        (fun p => (p.2 ⟨0, hi⟩ - p.1, p.2)) (fun q => (q.2 ⟨0, hi⟩ - q.1, q.2))
        (fun xy => Prod.ext (by change tenA 0 xy + tenA' 0 xy - tenA' 0 xy = tenA 0 xy; abel) rfl)
        (fun xy => Prod.ext (by change tenA 0 xy + tenA' 0 xy - tenA 0 xy = tenA' 0 xy; abel) rfl)
    have h2 : (Ω.map (fun xy => ((tenA' 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy))).map
          (fun p => (p.1.2, p.2)) =
        (Ω.map (fun xy => ((tenA 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy))).map
          (fun p => (p.1.2, p.2)) := by rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    have h3 : shannonH (Ω.map (fun xy => ((tenA' 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy))) =
        shannonH (Ω.map (fun xy => ((tenA 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy))) :=
      shannonH_map_eq_of_bij Ω _ _
        (fun p => ((p.2 ⟨0, hi⟩ - p.1.1, p.1.2), p.2))
        (fun q => ((q.2 ⟨0, hi⟩ - q.1.1, q.1.2), q.2))
        (fun xy => Prod.ext (Prod.ext (by change tenA 0 xy + tenA' 0 xy - tenA' 0 xy = tenA 0 xy; abel) rfl) rfl)
        (fun xy => Prod.ext (Prod.ext (by change tenA 0 xy + tenA' 0 xy - tenA 0 xy = tenA' 0 xy; abel) rfl) rfl)
    have h4 : (Ω.map (fun xy => ((tenA' 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy))).map Prod.snd =
        (Ω.map (fun xy => ((tenA 0 xy, tenZ i xy), tenZpref i.val (le_of_lt i.isLt) xy))).map Prod.snd := by
      rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
    rw [h1, h2, h3, h4]
  classical
  let epsX : Bool := decide (penMinSubgroup F - F.val ctx.X.neg ≤ penMinSubgroup F - F.val ctx.X)
  let epsY : Bool := decide (penMinSubgroup F - F.val ctx.Y.neg ≤ penMinSubgroup F - F.val ctx.Y)
  have hgx : gapSign F epsX ctx.X = gapSym F ctx.X := by
    unfold gapSign gapSym; dsimp only [epsX]
    by_cases h : penMinSubgroup F - F.val ctx.X.neg ≤ penMinSubgroup F - F.val ctx.X
    · simp [h]
    · push Not at h; simp [not_le.mpr h, max_eq_right (le_of_lt h)]
  have hgy : gapSign F epsY ctx.Y = gapSym F ctx.Y := by
    unfold gapSign gapSym; dsimp only [epsY]
    by_cases h : penMinSubgroup F - F.val ctx.Y.neg ≤ penMinSubgroup F - F.val ctx.Y
    · simp [h]
    · push Not at h; simp [not_le.mpr h, max_eq_right (le_of_lt h)]
  let qX := ctx.gStar - gapSym F ctx.X + (shannonH (Ω.map (tenA 0)) - shannonH ctx.X) +
    mutInfo (Ω.map (fun xy => (tenA 0 xy, tenZpref (i.val + 1) (by omega) xy)))
  let qY := ctx.gStar - gapSym F ctx.Y + (shannonH (Ω.map (tenA' 0)) - shannonH ctx.Y) +
    mutInfo (Ω.map (fun xy => (tenA' 0 xy, tenZpref (i.val + 1) (by omega) xy)))
  have hqX_bound : ctx.gStar - qX ≤
      condGapSign F (fun _ => epsX) (JA.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) := by
    have heq := condGapSign_map_snd_equiv F (fun _ : Fin (i.val + 1) → G => epsX)
      (JA.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) eCurr
    rw [hJA_D0] at heq
    change condGapSign F (fun _ => epsX) (Ω.map (fun xy => (tenA 0 xy, tenZpref (i.val + 1) (by omega) xy))) =
      condGapSign F (fun _ => epsX) (JA.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) at heq
    rw [← heq]
    have h1 := condGapSign_ge_gapSign_sub_mutInfo F epsX
      (Ω.map (fun xy => (tenA 0 xy, tenZpref (i.val + 1) (by omega) xy)))
    have hfst : (Ω.map (fun xy => (tenA 0 xy, tenZpref (i.val + 1) (by omega) xy))).fst = Ω.map (tenA 0) := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    rw [hfst] at h1
    have h2 : gapSign F epsX ctx.X - (shannonH (Ω.map (tenA 0)) - shannonH ctx.X) ≤
        gapSign F epsX (Ω.map (tenA 0)) := by
      rw [hWX]; exact gapSign_convAdd_ge F epsX ctx.X WX
    rw [hgx] at h2
    dsimp only [qX]; linarith
  have hqY_bound : ctx.gStar - qY ≤
      condGapSign F (fun _ => epsY) (JA'.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) := by
    have heq := condGapSign_map_snd_equiv F (fun _ : Fin (i.val + 1) → G => epsY)
      (JA'.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) eCurr
    rw [hJA'_D0] at heq
    change condGapSign F (fun _ => epsY) (Ω.map (fun xy => (tenA' 0 xy, tenZpref (i.val + 1) (by omega) xy))) =
      condGapSign F (fun _ => epsY) (JA'.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) at heq
    rw [← heq]
    have h1 := condGapSign_ge_gapSign_sub_mutInfo F epsY
      (Ω.map (fun xy => (tenA' 0 xy, tenZpref (i.val + 1) (by omega) xy)))
    have hfst : (Ω.map (fun xy => (tenA' 0 xy, tenZpref (i.val + 1) (by omega) xy))).fst = Ω.map (tenA' 0) := by
      unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
    rw [hfst] at h1
    have h2 : gapSign F epsY ctx.Y - (shannonH (Ω.map (tenA' 0)) - shannonH ctx.Y) ≤
        gapSign F epsY (Ω.map (tenA' 0)) := by
      rw [hWY]; exact gapSign_convAdd_ge F epsY ctx.Y WY
    rw [hgy] at h2
    dsimp only [qY]; linarith
  have hitA := endpoint_fixed_sign_iter ctx JA heqHA (fun _ => epsX) hqX_bound k
  have hitA' := endpoint_fixed_sign_iter ctx JA' heqHA' (fun _ => epsY) hqY_bound k
  dsimp only at hitA hitA'
  rw [hHstar_A, hh0_A, he_JA] at hitA
  rw [hHstar_A', hh0_A', he_JA'] at hitA'
  have hq_avg : (qX + qY) / 2 = t + d + tenEof (m := m) ctx.X ctx.Y i.val (by omega) := by
    have hIA : mutInfo (Ω.map (fun xy => (tenA 0 xy, tenZpref (i.val + 1) (by omega) xy))) =
        shannonH (Ω.map (tenA 0)) - (ctx.h + t - d - tenEof (m := m) ctx.X ctx.Y i.val (by omega)) := by
      rw [mutInfo_eq_sub_condH]
      have hfst : (Ω.map (fun xy => (tenA 0 xy, tenZpref (i.val + 1) (by omega) xy))).fst = Ω.map (tenA 0) := by
        unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
      rw [hfst]
      unfold tenEof; linarith
    have hIA' : mutInfo (Ω.map (fun xy => (tenA' 0 xy, tenZpref (i.val + 1) (by omega) xy))) =
        shannonH (Ω.map (tenA' 0)) - (ctx.h + t - d - tenEof (m := m) ctx.X ctx.Y i.val (by omega)) := by
      rw [mutInfo_eq_sub_condH]
      have hfst : (Ω.map (fun xy => (tenA' 0 xy, tenZpref (i.val + 1) (by omega) xy))).fst = Ω.map (tenA' 0) := by
        unfold FinLaw.fst; rw [FinLaw.map_comp]; rfl
      rw [hfst, hH_A_eq_A'_pref (i.val + 1) (by omega) (by omega)]
      unfold tenEof; linarith
    have hg : ctx.gStar = (gapSym F ctx.X + gapSym F ctx.Y) / 2 := rfl
    have hh : ctx.h = (shannonH ctx.X + shannonH ctx.Y) / 2 := rfl
    have ht_def : t = (shannonH (Ω.map (tenA 0)) + shannonH (Ω.map (tenA' 0))) / 2 - ctx.h := rfl
    dsimp only [qX, qY]
    linarith only [hIA, hIA', hg, hh, ht_def]
  have havg : A_coeff b k * (ctx.D - (t + d + tenEof (m := m) ctx.X ctx.Y i.val (by omega)) / b) -
        Z_coeff b k * tenE (m := m) ctx.X ctx.Y i ≤
      2 * d + tenEof (m := m) ctx.X ctx.Y i.val (by omega) - tenS (m := m) ctx.X ctx.Y i := by
    have hZ_eq : shannonH (Ω.map (tenZ 0)) - tenS (m := m) ctx.X ctx.Y i -
          (ctx.h + t - d - tenEof (m := m) ctx.X ctx.Y i.val (by omega)) =
        2 * d + tenEof (m := m) ctx.X ctx.Y i.val (by omega) - tenS (m := m) ctx.X ctx.Y i := by
      dsimp only [d]; ring
    rw [hZ_eq] at hitA hitA'
    have hq_div : ((ctx.D - qX / b) + (ctx.D - qY / b)) / 2 =
        ctx.D - (t + d + tenEof (m := m) ctx.X ctx.Y i.val (by omega)) / b := by
      rw [← hq_avg]; ring
    have hsum := add_le_add hitA hitA'
    have havg_eq : (A_coeff b k * (ctx.D - qX / b) - Z_coeff b k * tenE (m := m) ctx.X ctx.Y i +
          (A_coeff b k * (ctx.D - qY / b) - Z_coeff b k * tenE (m := m) ctx.X ctx.Y i)) / 2 =
        A_coeff b k * (ctx.D - (t + d + tenEof (m := m) ctx.X ctx.Y i.val (by omega)) / b) -
          Z_coeff b k * tenE (m := m) ctx.X ctx.Y i := by
      rw [← hq_div]; ring
    linarith only [hsum, havg_eq]
  have hD_sub : f * ctx.D ≤ ctx.D - (t + d + tenEof (m := m) ctx.X ctx.Y i.val (by omega)) / b := by
    have h1 : d + tenEof (m := m) ctx.X ctx.Y i.val (by omega) ≤ (1 + a) * ctx.D := by
      linarith only [hdE_le', hEi_le]
    have h2 : (d + tenEof (m := m) ctx.X ctx.Y i.val (by omega)) / b ≤ ((1 + a) * ctx.D) / b :=
      div_le_div_of_nonneg_right h1 (le_of_lt hbpos)
    have h3 : (t + d + tenEof (m := m) ctx.X ctx.Y i.val (by omega)) / b =
        t / b + (d + tenEof (m := m) ctx.X ctx.Y i.val (by omega)) / b := by ring
    have h4 : ((1 + a) * ctx.D) / b = (1 + a) * (1 / b) * ctx.D := by ring
    have hf_def : f = 1 - a - (1 + a) * (1 / b) := rfl
    have h5 : (1 - a - (1 + a) * (1 / b)) * ctx.D = ctx.D - a * ctx.D - (1 + a) * (1 / b) * ctx.D := by ring
    linarith only [ht_div_b', h2, h3, h4, hf_def, h5]
  have hA_low : ((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / b)) * (f * ctx.D) ≤
      A_coeff b k * (ctx.D - (t + d + tenEof (m := m) ctx.X ctx.Y i.val (by omega)) / b) := by
    have hAge := A_coeff_ge ctx.hb k
    have hrew : ((k * (k - 1) : ℕ) : ℝ) / (2 * b) = ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / b) := by ring
    rw [hrew] at hAge
    have hA_nn := A_coeff_nonneg ctx.hb k
    have hfD_nn : 0 ≤ f * ctx.D := mul_nonneg (le_of_lt hf_pos) (le_of_lt hDpos)
    calc ((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / b)) * (f * ctx.D)
        ≤ A_coeff b k * (f * ctx.D) := mul_le_mul_of_nonneg_right hAge hfD_nn
      _ ≤ A_coeff b k * (ctx.D - (t + d + tenEof (m := m) ctx.X ctx.Y i.val (by omega)) / b) :=
          mul_le_mul_of_nonneg_left hD_sub hA_nn
  have hZ_up : Z_coeff b k * tenE (m := m) ctx.X ctx.Y i ≤
      ((2 : ℝ) ^ (k + 1) - 2) * tenE (m := m) ctx.X ctx.Y i :=
    mul_le_mul_of_nonneg_right (Z_coeff_le ctx.hb k) he_nn
  have hr_up : 2 * d + tenEof (m := m) ctx.X ctx.Y i.val (by omega) - tenS (m := m) ctx.X ctx.Y i ≤
      2 * (1 + a) * ctx.D - tenEof (m := m) ctx.X ctx.Y 9 (le_refl 9) - dropSeq a (1 / b) i.val * ctx.D := by
    linarith only [hdE_le', hEi_le, hsi]
  have hmul_eq : (((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / b)) * f -
        2 * (1 + a) + dropSeq a (1 / b) i.val) * ctx.D =
      ((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / b)) * (f * ctx.D) -
        2 * (1 + a) * ctx.D + dropSeq a (1 / b) i.val * ctx.D := by ring
  linarith only [havg, hA_low, hZ_up, hr_up, hmul_eq]

/-- **Section 5.1 (Uniform `44L` bound)**: For every `m ≥ 2`, the universal pair cap holds
    with constant `44 * logCeil m` (proving `B(m), B_+(m), c_KL(m) ≤ 44 L`). -/
theorem uniform_44L_pairCap (m : ℕ) (hm : 2 ≤ m) :
    IsPairCap m (44 * (logCeil m : ℝ)) := by
  set L := logCeil m
  have hL : 1 ≤ L := logCeil_pos hm
  have hb1 : 1 < 44 * (L : ℝ) := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  refine isPairCap_of_no_extremalCtx hb1 (fun G _ _ hG F ctx => ?_)
  set b : ℝ := 44 * (L : ℝ)
  have hbpos : 0 < b := ctx.b_pos
  have hDpos : 0 < ctx.D := ctx.D_pos
  have hbDpos : 0 < b * ctx.D := mul_pos hbpos hDpos
  -- Ten-coordinate independent array
  let Idx := Fin 10 → Fin m
  let Ω : FinLaw ((Idx → G) × (Idx → G)) := tenΩ (m := m) ctx.X ctx.Y
  let Afn : Fin 10 → ((Idx → G) × (Idx → G)) → G := tenA (m := m)
  let A'fn : Fin 10 → ((Idx → G) × (Idx → G)) → G := tenA' (m := m)
  let Zfn : Fin 10 → ((Idx → G) × (Idx → G)) → G := tenZ (m := m)
  let Zpref : (k : ℕ) → k ≤ 10 → ((Idx → G) × (Idx → G)) → (Fin k → G) := tenZpref (m := m)
  -- Core parameters
  set t := (shannonH (Ω.map (Afn 0)) + shannonH (Ω.map (A'fn 0))) / 2 - ctx.h
  set d := shannonH (Ω.map (Zfn 0)) - ctx.h - t
  set a : ℝ := (1 + 1 / b) ^ (10 * L + 1) * (1 + (4 * (L : ℝ) - 3) / b) - 1
  set f : ℝ := 1 - a - (1 + a) * (1 / b)
  have hf_pos : 0 < f := (growthGap_pos_for_all_L hL).1
  have ht_le_a : t / (b * ctx.D) ≤ a := ten_coord_t_bound hm hG ctx
  have ht_div_b : t / b ≤ a * ctx.D := by
    have := mul_le_mul_of_nonneg_right ht_le_a (le_of_lt hDpos)
    have hsimp : t / (b * ctx.D) * ctx.D = t / b := by
      field_simp [ne_of_gt hbpos, ne_of_gt hDpos]
    linarith
  -- Prefix drops s_i and mutual informations e_i
  let s : Fin 10 → ℝ := tenS (m := m) ctx.X ctx.Y
  let e : Fin 10 → ℝ := tenE (m := m) ctx.X ctx.Y
  let E_of : (k : ℕ) → k ≤ 9 → ℝ := tenEof (m := m) ctx.X ctx.Y
  -- Step 1: Symmetry lemmas for Ω under reindexing x, y, or both
  have hΩ_reindex_both : ∀ σ : Idx ≃ Idx,
      Ω.map (fun xy => (fun i => xy.1 (σ i), fun i => xy.2 (σ i))) = Ω := by
    intro σ
    have hX := pi_map_reindex σ.symm (fun _ : Idx => ctx.X)
    have hY := pi_map_reindex σ.symm (fun _ : Idx => ctx.Y)
    simp only [Equiv.symm_symm] at hX hY
    unfold Ω tenΩ
    have hp := FinLaw.map_prod_map (FinLaw.pi (fun _ : Idx => ctx.X))
      (FinLaw.pi (fun _ : Idx => ctx.Y)) (fun x i => x (σ i)) (fun y i => y (σ i))
    rw [hX, hY] at hp
    exact hp
  have hΩ_reindex_fst : ∀ σ : Idx ≃ Idx,
      Ω.map (fun xy => (fun i => xy.1 (σ i), xy.2)) = Ω := by
    intro σ
    have hX := pi_map_reindex σ.symm (fun _ : Idx => ctx.X)
    simp only [Equiv.symm_symm] at hX
    unfold Ω tenΩ
    have hp := FinLaw.map_prod_map (FinLaw.pi (fun _ : Idx => ctx.X))
      (FinLaw.pi (fun _ : Idx => ctx.Y)) (fun x i => x (σ i)) id
    rw [hX, FinLaw.map_id] at hp
    exact hp
  have hΩ_reindex_snd : ∀ σ : Idx ≃ Idx,
      Ω.map (fun xy => (xy.1, fun i => xy.2 (σ i))) = Ω := by
    intro σ
    have hY := pi_map_reindex σ.symm (fun _ : Idx => ctx.Y)
    simp only [Equiv.symm_symm] at hY
    unfold Ω tenΩ
    have hp := FinLaw.map_prod_map (FinLaw.pi (fun _ : Idx => ctx.X))
      (FinLaw.pi (fun _ : Idx => ctx.Y)) id (fun y i => y (σ i))
    rw [FinLaw.map_id, hY] at hp
    exact hp
  -- All Z_j have the same marginal law as Z_0
  have hZ_same_law : ∀ j : Fin 10, Ω.map (Zfn j) = Ω.map (Zfn 0) := by
    intro j
    conv_lhs => rw [← hΩ_reindex_both (swapIdx10 j 0), FinLaw.map_comp]
    apply congrArg (Ω.map); funext xy
    dsimp only [Function.comp_apply, Zfn, Afn, A'fn, tenZ, tenA, tenA']
    rw [sum_swapIdx10, sum_swapIdx10, Equiv.swap_apply_left]
  -- (Z_i, Z_{<i-1}) has the same law as (Z_{i-1}, Z_{<i-1})
  have hZ_swap_prev : ∀ (i : Fin 10) (hi : 1 ≤ i.val),
      Ω.map (fun xy => (Zfn i xy, Zpref (i.val - 1) (by omega) xy)) =
      Ω.map (fun xy => (Zfn ⟨i.val - 1, by omega⟩ xy, Zpref (i.val - 1) (by omega) xy)) := by
    intro i hi
    let iPrev : Fin 10 := ⟨i.val - 1, by omega⟩
    conv_lhs => rw [← hΩ_reindex_both (swapIdx10 i iPrev), FinLaw.map_comp]
    apply congrArg (Ω.map); funext xy
    refine Prod.ext ?_ (funext fun l => ?_)
    · dsimp only [Function.comp_apply, Zfn, Afn, A'fn, tenZ, tenA, tenA']
      rw [sum_swapIdx10, sum_swapIdx10, Equiv.swap_apply_left]
    · dsimp only [Function.comp_apply, Zpref, Zfn, Afn, A'fn, tenZpref, tenZ, tenA, tenA']
      have hne1 : (⟨l.val, by omega⟩ : Fin 10) ≠ i := by
        intro h; have hv : l.val = i.val := congrArg Fin.val h; have := l.isLt; omega
      have hne2 : (⟨l.val, by omega⟩ : Fin 10) ≠ iPrev := by
        intro h; have hv : l.val = iPrev.val := congrArg Fin.val h; dsimp only [iPrev] at hv; have := l.isLt; omega
      rw [sum_swapIdx10, sum_swapIdx10, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  -- (Z_{i-1} + Z_i, Z_{<i-1}) has the same law as (Z_{i-1}, Z_{<i-1})
  have hZ_shear_both : ∀ (i : Fin 10) (hi : 1 ≤ i.val),
      Ω.map (fun xy => (Zfn ⟨i.val - 1, by omega⟩ xy + Zfn i xy, Zpref (i.val - 1) (by omega) xy)) =
      Ω.map (fun xy => (Zfn ⟨i.val - 1, by omega⟩ xy, Zpref (i.val - 1) (by omega) xy)) := by
    intro i hi
    let iPrev : Fin 10 := ⟨i.val - 1, by omega⟩
    have hne : i ≠ iPrev := by intro h; have := congrArg Fin.val h; dsimp only [iPrev] at this; omega
    symm
    conv_lhs => rw [← hΩ_reindex_both (shearIdx10 hm i iPrev hne), FinLaw.map_comp]
    apply congrArg (Ω.map); funext xy
    refine Prod.ext ?_ (funext fun l => ?_)
    · dsimp only [Function.comp_apply, Zfn, Afn, A'fn, tenZ, tenA, tenA']
      rw [sum_shearIdx10_eq hm hG i iPrev hne, sum_shearIdx10_eq hm hG i iPrev hne]
      abel
    · dsimp only [Function.comp_apply, Zpref, Zfn, Afn, A'fn, tenZpref, tenZ, tenA, tenA']
      have hne' : (⟨l.val, by omega⟩ : Fin 10) ≠ iPrev := by
        intro h; have hv : l.val = iPrev.val := congrArg Fin.val h; dsimp only [iPrev] at hv; have := l.isLt; omega
      rw [sum_shearIdx10_ne hm i iPrev _ hne hne', sum_shearIdx10_ne hm i iPrev _ hne hne']
  -- Shearing x alone: (Z_i + A_0, Z_{<i}) has the same law as (Z_i, Z_{<i}) for i ≥ 1
  have hZ_shear_A : ∀ (i : Fin 10) (hi : 1 ≤ i.val),
      Ω.map (fun xy => (Zfn i xy + Afn 0 xy, Zpref i.val (le_of_lt i.isLt) xy)) =
      Ω.map (fun xy => (Zfn i xy, Zpref i.val (le_of_lt i.isLt) xy)) := by
    intro i hi
    have h0i : (0 : Fin 10) ≠ i := by intro h; have := congrArg Fin.val h; simp at this; omega
    symm
    conv_lhs => rw [← hΩ_reindex_fst (shearIdx10 hm 0 i h0i), FinLaw.map_comp]
    apply congrArg (Ω.map); funext xy
    refine Prod.ext ?_ (funext fun l => ?_)
    · dsimp only [Function.comp_apply, Zfn, Afn, A'fn, tenZ, tenA, tenA']
      rw [sum_shearIdx10_eq hm hG 0 i h0i]; abel
    · dsimp only [Function.comp_apply, Zpref, Zfn, Afn, A'fn, tenZpref, tenZ, tenA, tenA']
      have hne' : (⟨l.val, by omega⟩ : Fin 10) ≠ i := by
        intro h; have hv : l.val = i.val := congrArg Fin.val h; have := l.isLt; omega
      rw [sum_shearIdx10_ne hm 0 i _ h0i hne']
  -- Shearing y alone: (Z_i + A'_0, Z_{<i}) has the same law as (Z_i, Z_{<i}) for i ≥ 1
  have hZ_shear_A' : ∀ (i : Fin 10) (hi : 1 ≤ i.val),
      Ω.map (fun xy => (Zfn i xy + A'fn 0 xy, Zpref i.val (le_of_lt i.isLt) xy)) =
      Ω.map (fun xy => (Zfn i xy, Zpref i.val (le_of_lt i.isLt) xy)) := by
    intro i hi
    have h0i : (0 : Fin 10) ≠ i := by intro h; have := congrArg Fin.val h; simp at this; omega
    symm
    conv_lhs => rw [← hΩ_reindex_snd (shearIdx10 hm 0 i h0i), FinLaw.map_comp]
    apply congrArg (Ω.map); funext xy
    refine Prod.ext ?_ (funext fun l => ?_)
    · dsimp only [Function.comp_apply, Zfn, Afn, A'fn, tenZ, tenA, tenA']
      rw [sum_shearIdx10_eq hm hG 0 i h0i]; abel
    · dsimp only [Function.comp_apply, Zpref, Zfn, Afn, A'fn, tenZpref, tenZ, tenA, tenA']
      have hne' : (⟨l.val, by omega⟩ : Fin 10) ≠ i := by
        intro h; have hv : l.val = i.val := congrArg Fin.val h; have := l.isLt; omega
      rw [sum_shearIdx10_ne hm 0 i _ h0i hne']
  -- Step 2: Chain rule identities for E_of and e_i
  have hE_step : ∀ (k : ℕ) (hk8 : k ≤ 8),
      E_of (k + 1) (by omega) = E_of k (by omega) + e ⟨k + 1, by omega⟩ := by
    intro k hk8
    dsimp only [E_of, e, tenEof, tenE, condMutInfo]
    rw [condH_eq_sub, condH_eq_sub, condH_eq_sub]
    have hbij_all : shannonH (Ω.map (fun xy => ((Afn 0 xy, Zfn ⟨k + 1, by omega⟩ xy),
          Zpref (k + 1) (by omega) xy))) =
        shannonH (Ω.map (fun xy => (Afn 0 xy, Zpref (k + 1 + 1) (by omega) xy))) := by
      refine shannonH_map_eq_of_bij Ω _ _
        (fun p => (p.1.1, (prefixSuccEquiv (k + 1)).symm (p.1.2, p.2)))
        (fun q => ((q.1, (prefixSuccEquiv (k + 1) q.2).1), (prefixSuccEquiv (k + 1) q.2).2))
        (fun xy => Prod.ext rfl (funext fun j => by
          dsimp only [prefixSuccEquiv, Equiv.coe_fn_symm_mk, Zpref, tenZpref]
          by_cases hjk : j.val < k + 1
          · simp only [hjk, ↓reduceDIte]
          · have hjeq : j.val = k + 1 := by omega
            simp only [hjk, ↓reduceDIte]
            congr 1; exact Fin.ext hjeq.symm))
        (fun xy => Prod.ext (Prod.ext rfl rfl) (funext fun j => rfl))
    have hbij_snd : shannonH (Ω.map (fun xy => (Zfn ⟨k + 1, by omega⟩ xy, Zpref (k + 1) (by omega) xy))) =
        shannonH (Ω.map (Zpref (k + 1 + 1) (by omega))) := by
      refine shannonH_map_eq_of_bij Ω _ _
        (fun p => (prefixSuccEquiv (k + 1)).symm p)
        (fun q => prefixSuccEquiv (k + 1) q)
        (fun xy => funext fun j => by
          dsimp only [prefixSuccEquiv, Equiv.coe_fn_symm_mk, Zpref, tenZpref]
          by_cases hjk : j.val < k + 1
          · simp only [hjk, ↓reduceDIte]
          · have hjeq : j.val = k + 1 := by omega
            simp only [hjk, ↓reduceDIte]
            congr 1; exact Fin.ext hjeq.symm)
        (fun xy => Prod.ext rfl (funext fun j => rfl))
    have h1 : (Ω.map (fun xy => ((Afn 0 xy, Zfn ⟨k + 1, by omega⟩ xy), Zpref (k + 1) (by omega) xy))).map
          (fun p => (p.1.1, p.2)) =
        Ω.map (fun xy => (Afn 0 xy, Zpref (k + 1) (by omega) xy)) := by rw [FinLaw.map_comp]; rfl
    have h2 : (Ω.map (fun xy => ((Afn 0 xy, Zfn ⟨k + 1, by omega⟩ xy), Zpref (k + 1) (by omega) xy))).map
          (fun p => (p.1.2, p.2)) =
        Ω.map (fun xy => (Zfn ⟨k + 1, by omega⟩ xy, Zpref (k + 1) (by omega) xy)) := by rw [FinLaw.map_comp]; rfl
    have h3 : (Ω.map (fun xy => ((Afn 0 xy, Zfn ⟨k + 1, by omega⟩ xy), Zpref (k + 1) (by omega) xy))).map Prod.snd =
        Ω.map (Zpref (k + 1) (by omega)) := by rw [FinLaw.map_comp]; rfl
    have hs1 : (Ω.map (fun xy => (Afn 0 xy, Zpref (k + 1 + 1) (by omega) xy))).snd =
        Ω.map (Zpref (k + 1 + 1) (by omega)) := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    have hs2 : (Ω.map (fun xy => (Afn 0 xy, Zpref (k + 1) (by omega) xy))).snd =
        Ω.map (Zpref (k + 1) (by omega)) := by unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
    rw [h1, h2, h3, hbij_all, hbij_snd, hs1, hs2]
    ring
  have hE0 : E_of 0 (by omega) = 0 := by simp [E_of, tenEof]
  have he_nn : ∀ i : Fin 10, 0 ≤ e i := fun i => condMutInfo_nonneg _
  have hE_mono : ∀ (k : ℕ) (hk : k ≤ 9), E_of k hk ≤ E_of 9 (le_refl 9) := by
    have hdiff : ∀ (n : ℕ) (hn : n ≤ 9) (j : ℕ) (hj : j ≤ 9), j ≤ n → E_of j hj ≤ E_of n hn := by
      intro n
      induction n with
      | zero =>
        intro hn j hj hjn
        have : j = 0 := by omega
        subst this; exact le_rfl
      | succ n ih =>
        intro hn j hj hjn
        by_cases hjeq : j = n + 1
        · subst hjeq; exact le_rfl
        · have h1 := ih (by omega) j hj (by omega)
          have h2 := hE_step n (by omega)
          have h3 := he_nn ⟨n + 1, by omega⟩
          linarith
    intro k hk
    exact hdiff 9 (le_refl 9) k hk hk
  have hE9_nn : 0 ≤ E_of 9 (le_refl 9) := by
    have h0 := hE_mono 0 (by omega); rwa [hE0] at h0
  -- Step 3: Projection estimate gives d + E_9 ≤ D + t/b ≤ (1 + a) D
  have hdE_le : d + E_of 9 (le_refl 9) ≤ (1 + a) * ctx.D := by
    have hproj : d + E_of 9 (le_refl 9) ≤ ctx.D + t / b := ten_coord_proj_bound hm ctx
    linarith only [hproj, ht_div_b]
  -- Step 4: Gap lower bounds for A_0, A'_0, and Z_0
  have hA0_split : ∃ W : FinLaw G, Ω.map (Afn 0) = ctx.X.convAdd W := by
    have hfst : Ω.map (Afn 0) = (FinLaw.pi (fun _ : Idx => ctx.X)).map (fun x => ∑ i : Idx, (i 0).val • x i) := by
      have h := FinLaw.prod_fst (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
      unfold FinLaw.fst at h; rw [← h, FinLaw.map_comp]; rfl
    rw [hfst]; exact ten_coord_A0_split hm ctx.X
  have hA'0_split : ∃ W' : FinLaw G, Ω.map (A'fn 0) = ctx.Y.convAdd W' := by
    have hsnd : Ω.map (A'fn 0) = (FinLaw.pi (fun _ : Idx => ctx.Y)).map (fun y => ∑ i : Idx, (i 0).val • y i) := by
      have h := FinLaw.prod_snd (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
      unfold FinLaw.snd at h; rw [← h, FinLaw.map_comp]; rfl
    rw [hsnd]; exact ten_coord_A0_split hm ctx.Y
  have hZ0_conv : Ω.map (Zfn 0) = (Ω.map (Afn 0)).convAdd (Ω.map (A'fn 0)) := by
    have hA₀ : Ω.map (Afn 0) = (FinLaw.pi (fun _ : Idx => ctx.X)).map (fun x => ∑ i : Idx, (i 0).val • x i) := by
      have h := FinLaw.prod_fst (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
      unfold FinLaw.fst at h; rw [← h, FinLaw.map_comp]; rfl
    have hA'₀ : Ω.map (A'fn 0) = (FinLaw.pi (fun _ : Idx => ctx.Y)).map (fun y => ∑ i : Idx, (i 0).val • y i) := by
      have h := FinLaw.prod_snd (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
      unfold FinLaw.snd at h; rw [← h, FinLaw.map_comp]; rfl
    rw [hA₀, hA'₀]
    exact prod_map_add (FinLaw.pi (fun _ : Idx => ctx.X)) (FinLaw.pi (fun _ : Idx => ctx.Y))
      (fun x => ∑ i : Idx, (i 0).val • x i) (fun y => ∑ i : Idx, (i 0).val • y i)
  obtain ⟨WX, hWX⟩ := hA0_split
  obtain ⟨WY, hWY⟩ := hA'0_split
  have hgapZ0 : ctx.gStar - (t + d) ≤ gapSym F (Ω.map (Zfn 0)) := by
    have h1 : gapSym F ctx.X - (shannonH (Ω.map (Zfn 0)) - shannonH ctx.X) ≤ gapSym F (Ω.map (Zfn 0)) := by
      have hdec : Ω.map (Zfn 0) = ctx.X.convAdd (WX.convAdd (Ω.map (A'fn 0))) := by
        rw [hZ0_conv, hWX, convAdd_assoc]
      rw [hdec]; exact gapSym_convAdd_ge F ctx.X _
    have h2 : gapSym F ctx.Y - (shannonH (Ω.map (Zfn 0)) - shannonH ctx.Y) ≤ gapSym F (Ω.map (Zfn 0)) := by
      have hdec : Ω.map (Zfn 0) = ctx.Y.convAdd (WY.convAdd (Ω.map (Afn 0))) := by
        rw [hZ0_conv, FinLaw.convAdd_comm, hWY, convAdd_assoc]
      rw [hdec]; exact gapSym_convAdd_ge F ctx.Y _
    have hg : ctx.gStar = (gapSym F ctx.X + gapSym F ctx.Y) / 2 := rfl
    have hh : ctx.h = (shannonH ctx.X + shannonH ctx.Y) / 2 := rfl
    dsimp only [t, d] at *
    linarith
  -- Step 5: Inductive lower bound s_i ≥ dropSeq a (1/b) i * D for all i : Fin 10
  have hs0 : s 0 = 0 := by
    change shannonH (Ω.map (Zfn 0)) - condH (Ω.map (fun xy => (Zfn 0 xy, Zpref 0 (by omega) xy))) = 0
    rw [condH_eq_sub]
    have h1 : shannonH (Ω.map (fun xy => (Zfn 0 xy, Zpref 0 (by omega) xy))) = shannonH (Ω.map (Zfn 0)) :=
      shannonH_map_eq_of_bij Ω _ _ Prod.fst (fun g => (g, Fin.elim0)) (fun _ => rfl)
        (fun _ => Prod.ext rfl (funext fun j => Fin.elim0 j))
    have h2 : shannonH ((Ω.map (fun xy => (Zfn 0 xy, Zpref 0 (by omega) xy))).snd) = 0 := by
      unfold FinLaw.snd; rw [FinLaw.map_comp]
      have hdir : Ω.map (Zpref 0 (by omega)) = FinLaw.dirac Fin.elim0 := by
        classical
        ext f; rw [FinLaw.map_p]
        have hf : f = Fin.elim0 := funext fun j => Fin.elim0 j
        subst hf
        have hall : Finset.univ.filter (fun xy : (Idx → G) × (Idx → G) => Zpref 0 (by omega) xy = Fin.elim0) =
            Finset.univ := by
          ext xy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact funext fun j => Fin.elim0 j
        rw [hall, Ω.sum_eq_one]; simp [FinLaw.dirac]
      change shannonH (Ω.map (Zpref 0 (by omega))) = 0
      rw [hdir, shannonH_dirac]
    rw [h1, h2]; ring
  have hs_step : ∀ (i : Fin 10) (hi : 1 ≤ i.val),
      (3 + 1 / b) * (s i - s ⟨i.val - 1, by omega⟩) ≥ f * ctx.D - s ⟨i.val - 1, by omega⟩ / b := by
    intro i hi
    let iPrev : Fin 10 := ⟨i.val - 1, by omega⟩
    let J : FinLaw ((G × G) × (Fin (i.val - 1) → G)) :=
      Ω.map (fun xy => ((Zfn iPrev xy, Zfn iPrev xy + Zfn i xy), Zpref (i.val - 1) (by omega) xy))
    have heqH : condH (J.map (fun t => (t.1.1, t.2))) = condH (J.map (fun t => (t.1.2, t.2))) := by
      unfold J; rw [FinLaw.map_comp, FinLaw.map_comp]
      change condH (Ω.map (fun xy => (Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy))) =
        condH (Ω.map (fun xy => (Zfn iPrev xy + Zfn i xy, Zpref (i.val - 1) (by omega) xy)))
      rw [hZ_shear_both i hi]
    -- Gap lower bound on (D_0 | U, C) = (Z_i | Z_{i-1}, Z_{<i-1}) ~ (Z_i | Z_{<i})
    let ePrev : G × (Fin (i.val - 1) → G) ≃ (Fin i.val → G) :=
      { toFun := fun pg l => if h : l.val < i.val - 1 then pg.2 ⟨l.val, h⟩ else pg.1
        invFun := fun f => (f ⟨i.val - 1, by omega⟩, fun l => f ⟨l.val, by omega⟩)
        left_inv := fun ⟨a, g⟩ => Prod.ext (by simp) (funext fun l => by simp [l.isLt])
        right_inv := fun f => funext fun l => by
          by_cases h : l.val < i.val - 1
          · simp [h]
          · have heq : l = ⟨i.val - 1, by omega⟩ := Fin.ext (by change l.val = i.val - 1; have := l.isLt; omega)
            simp [heq] }
    have hD0_law : (J.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))).map (fun xc => (xc.1, ePrev xc.2)) =
        Ω.map (fun xy => (Zfn i xy, Zpref i.val (le_of_lt i.isLt) xy)) := by
      unfold J; rw [FinLaw.map_comp, FinLaw.map_comp]
      apply congrArg (Ω.map); funext xy
      refine Prod.ext (by dsimp only [Function.comp_apply]; abel) (funext fun l => ?_)
      dsimp only [Function.comp_apply, ePrev, Equiv.coe_fn_mk, Zpref, tenZpref]
      by_cases hl : l.val < i.val - 1
      · simp only [hl, ↓reduceDIte]
      · have hleq : l.val = i.val - 1 := by have := l.isLt; omega
        simp only [hl, ↓reduceDIte]
        congr 1; exact Fin.ext hleq.symm
    have hq_bound : ctx.gStar - (t + d + s i) ≤
        condGapSym F (J.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) := by
      rw [← condGapSym_map_snd_equiv F _ ePrev, hD0_law]
      have hmi := condGapSym_ge_gapSym_sub_mutInfo F
        (Ω.map (fun xy => (Zfn i xy, Zpref i.val (le_of_lt i.isLt) xy)))
      have hfst : (Ω.map (fun xy => (Zfn i xy, Zpref i.val (le_of_lt i.isLt) xy))).fst = Ω.map (Zfn 0) := by
        unfold FinLaw.fst; rw [FinLaw.map_comp]; exact hZ_same_law i
      have hI_eq : mutInfo (Ω.map (fun xy => (Zfn i xy, Zpref i.val (le_of_lt i.isLt) xy))) = s i := by
        rw [mutInfo_eq_sub_condH, hfst]; rfl
      rw [hfst, hI_eq] at hmi
      linarith
    have hP_triv : ctx.gStar - (ctx.gStar - condGapSym F (J.map (fun p => (p.1.2, p.2)))) ≤
        condGapSym F (J.map (fun p => (p.1.2, p.2))) := by linarith
    have hep := endpoint_two_step ctx J heqH hq_bound hP_triv (Or.inl rfl)
    dsimp only at hep
    simp only [zero_mul, mul_zero, add_zero, one_mul] at hep
    -- Evaluate Hstar, h₀, e on J
    have hHstar : condH (J.map (fun p => (p.1.2, p.2))) = shannonH (Ω.map (Zfn 0)) - s iPrev := by
      rw [← heqH]; unfold J; rw [FinLaw.map_comp]
      change condH (Ω.map (fun xy => (Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy))) =
        shannonH (Ω.map (Zfn 0)) -
          (shannonH (Ω.map (Zfn 0)) - condH (Ω.map (fun xy => (Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy))))
      ring
    have hh0 : condH (J.map (fun p => (p.1.2, (p.1.1, p.2)))) = shannonH (Ω.map (Zfn 0)) - s i := by
      have h1 : condH (J.map (fun p => (p.1.2, (p.1.1, p.2)))) =
          condH (J.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) := by
        rw [condH_eq_sub, condH_eq_sub]
        have hsnd : (J.map (fun p => (p.1.2, (p.1.1, p.2)))).snd =
            (J.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))).snd := by
          unfold FinLaw.snd
          conv_lhs => rw [FinLaw.map_comp]
          conv_rhs => rw [FinLaw.map_comp]
          rfl
        have hbij : shannonH (J.map (fun p => (p.1.2, (p.1.1, p.2)))) =
            shannonH (J.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) :=
          shannonH_map_eq_of_bij J _ _
            (fun q => (q.1 - q.2.1, q.2)) (fun q => (q.1 + q.2.1, q.2))
            (fun _ => rfl) (fun _ => Prod.ext (by dsimp only; abel) rfl)
        rw [hsnd, hbij]
      have hbij2 : condH (J.map (fun p => (p.1.2 - p.1.1, (p.1.1, p.2)))) =
          condH (Ω.map (fun xy => (Zfn i xy, Zpref i.val (le_of_lt i.isLt) xy))) := by
        rw [← hD0_law, uh_condH_map_snd_equiv]
      rw [h1, hbij2]; dsimp only [s, tenS]; ring
    have heJ : condMutInfo (J.map (fun p => ((p.1.2 - p.1.1, p.1.1), p.2))) = s i - s iPrev := by
      unfold condMutInfo
      have hA : (J.map (fun p => ((p.1.2 - p.1.1, p.1.1), p.2))).map (fun q => (q.1.1, q.2)) =
          Ω.map (fun xy => (Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy)) := by
        unfold J; rw [FinLaw.map_comp, FinLaw.map_comp]
        have hsub : Ω.map (fun xy => (Zfn iPrev xy + Zfn i xy - Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy)) =
            Ω.map (fun xy => (Zfn i xy, Zpref (i.val - 1) (by omega) xy)) := by
          apply congrArg (Ω.map); funext xy; exact Prod.ext (by abel_nf) rfl
        exact hsub.trans (hZ_swap_prev i hi)
      have hB : (J.map (fun p => ((p.1.2 - p.1.1, p.1.1), p.2))).map (fun q => (q.1.2, q.2)) =
          Ω.map (fun xy => (Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy)) := by
        unfold J; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      have hC : (J.map (fun p => ((p.1.2 - p.1.1, p.1.1), p.2))).map Prod.snd =
          (Ω.map (fun xy => (Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy))).snd := by
        unfold J FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp, FinLaw.map_comp]; rfl
      have hD : shannonH (J.map (fun p => ((p.1.2 - p.1.1, p.1.1), p.2))) =
          shannonH (J.map (fun p => (p.1.2, (p.1.1, p.2)))) :=
        shannonH_map_eq_of_bij J _ _
          (fun q => (q.1.1 + q.1.2, (q.1.2, q.2))) (fun q => ((q.1 - q.2.1, q.2.1), q.2.2))
          (fun _ => Prod.ext (by dsimp only; abel) rfl)
          (fun _ => rfl)
      rw [hA, hB, hC, hD, chain_rule (Ω.map (fun xy => (Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy))),
        chain_rule (J.map (fun p => (p.1.2, (p.1.1, p.2))))]
      have hsndJ : (J.map (fun p => (p.1.2, (p.1.1, p.2)))).snd =
          Ω.map (fun xy => (Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy)) := by
        unfold J FinLaw.snd; rw [FinLaw.map_comp, FinLaw.map_comp]; rfl
      rw [hsndJ, chain_rule (Ω.map (fun xy => (Zfn iPrev xy, Zpref (i.val - 1) (by omega) xy))), hh0]
      dsimp only [s, tenS]; ring
    rw [hHstar, hh0, heJ] at hep
    have hd_le : d ≤ (1 + a) * ctx.D := by linarith
    have hdiv_td : (t + d) / b ≤ (a + (1 + a) * (1 / b)) * ctx.D := by
      have h1 : d / b ≤ ((1 + a) * ctx.D) / b := div_le_div_of_nonneg_right hd_le (le_of_lt hbpos)
      have h2 : (t + d) / b = t / b + d / b := add_div t d b
      have h3 : ((1 + a) * ctx.D) / b = (1 + a) * (1 / b) * ctx.D := by ring
      linarith
    have hdiv_si : (t + d + s i) / b = (t + d) / b + s iPrev / b + (s i - s iPrev) / b := by ring
    have hmul3 : (3 + 1 / b) * (s i - s iPrev) = 3 * (s i - s iPrev) + (s i - s iPrev) / b := by ring
    dsimp only [f]
    linarith
  have hs_ge_drop : ∀ i : Fin 10, dropSeq a (1 / b) i.val * ctx.D ≤ s i := by
    intro ⟨k, hk⟩
    induction k with
    | zero => simp [dropSeq, hs0]
    | succ k ih =>
      have hk10 : k < 10 := by omega
      have hprev := ih hk10
      have hst := hs_step ⟨k + 1, hk⟩ (Nat.succ_pos k)
      simp only [Nat.add_sub_cancel] at hst
      simp only [dropSeq]
      have hden : 0 < 3 + 1 / b := by positivity
      have hlhs : (3 + 1 / b) * s ⟨k + 1, hk⟩ ≥ 3 * s ⟨k, hk10⟩ + f * ctx.D := by
        have : (3 + 1 / b) * (s ⟨k + 1, hk⟩ - s ⟨k, hk10⟩) + s ⟨k, hk10⟩ / b =
            (3 + 1 / b) * s ⟨k + 1, hk⟩ - 3 * s ⟨k, hk10⟩ := by ring
        linarith
      have hmul : (3 * dropSeq a (1 / b) k + f) * ctx.D ≤ (3 + 1 / b) * s ⟨k + 1, hk⟩ := by
        dsimp only [f] at hlhs ⊢; linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      linarith
  -- Step 6: k-step fixed-sign endpoint inequality on (Z_i, Z_i + A) and (Z_i, Z_i + A') given Z_{<i}
  have he_step_bound : ∀ (i : Fin 10) (hi : 1 ≤ i.val) (k : ℕ),
      (((k : ℝ) - ((k * (k - 1) : ℕ) : ℝ) / 2 * (1 / b)) * f - 2 * (1 + a) + dropSeq a (1 / b) i.val) *
          ctx.D + E_of 9 (le_refl 9) ≤
        ((2 : ℝ) ^ (k + 1) - 2) * e i := fun i hi k =>
    ten_coord_k_step_bound ctx hf_pos hi k ht_div_b hdE_le (hE_mono i.val (by omega))
      (hs_ge_drop i) (hZ_shear_A i hi) (hZ_shear_A' i hi) hWX hWY
  -- Step 7: Weighted sum over i = 2..9 contradicts D > 0!
  have hE9_sum : E_of 9 (le_refl 9) =
      e 1 + e 2 + e 3 + e 4 + e 5 + e 6 + e 7 + e 8 + e 9 := by
    have s1 : E_of 1 (by omega) = E_of 0 (by omega) + e 1 := hE_step 0 (by omega)
    have s2 : E_of 2 (by omega) = E_of 1 (by omega) + e 2 := hE_step 1 (by omega)
    have s3 : E_of 3 (by omega) = E_of 2 (by omega) + e 3 := hE_step 2 (by omega)
    have s4 : E_of 4 (by omega) = E_of 3 (by omega) + e 4 := hE_step 3 (by omega)
    have s5 : E_of 5 (by omega) = E_of 4 (by omega) + e 5 := hE_step 4 (by omega)
    have s6 : E_of 6 (by omega) = E_of 5 (by omega) + e 6 := hE_step 5 (by omega)
    have s7 : E_of 7 (by omega) = E_of 6 (by omega) + e 7 := hE_step 6 (by omega)
    have s8 : E_of 8 (by omega) = E_of 7 (by omega) + e 8 := hE_step 7 (by omega)
    have s9 : E_of 9 (le_refl 9) = E_of 8 (by omega) + e 9 := hE_step 8 (by omega)
    rw [hE0] at s1
    linarith only [s1, s2, s3, s4, s5, s6, s7, s8, s9]
  have hgap_gt : 1 / 100 < growthGap a (1 / b) := (growthGap_pos_for_all_L hL).2
  exact growthGap_contradiction hDpos (by linarith only [hgap_gt]) (he_nn 1) hE9_sum he_step_bound

end Uniform44L

/-! ## Section 5: Asymptotic `(27/5)L` Bound via Walsh-Hadamard Matrix Telescoping -/

section WalshHadamard

/-- Walsh-Hadamard matrix entry `H_{x, y} = (-1)^{⟨x, y⟩}` on `Fin k → Bool`. -/
def whSign (k : ℕ) (x y : Fin k → Bool) : ℤ :=
  if (Finset.univ.filter (fun i : Fin k => x i && y i)).card % 2 = 0 then 1 else -1

/-- Apply the integer Walsh-Hadamard matrix `H_k` to a `G`-valued vector on `Fin k → Bool`. -/
def whApply {G : Type*} [AddCommGroup G] (k : ℕ) (w : (Fin k → Bool) → G) : (Fin k → Bool) → G :=
  fun x => ∑ y : Fin k → Bool, whSign k x y • w y

lemma whSign_eq_one_or_neg_one (k : ℕ) (x y : Fin k → Bool) :
    whSign k x y = 1 ∨ whSign k x y = -1 := by
  unfold whSign; split_ifs <;> simp

lemma whSign_eq_prod (k : ℕ) (x y : Fin k → Bool) :
    whSign k x y = ∏ i : Fin k, (if x i && y i then (-1 : ℤ) else 1) := by
  unfold whSign
  set s := Finset.univ.filter (fun i : Fin k => x i && y i)
  have hprod : ∏ i : Fin k, (if x i && y i then (-1 : ℤ) else 1) = (-1 : ℤ) ^ s.card := by
    have hsplit : ∏ i : Fin k, (if x i && y i then (-1 : ℤ) else 1) = ∏ _i ∈ s, (-1 : ℤ) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => (x i && y i) = true)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => (x i && y i) = true),
            (if x i && y i then (-1 : ℤ) else 1) = ∏ _i ∈ s, (-1 : ℤ) :=
        Finset.prod_congr rfl (fun i hi => by
          have : (x i && y i) = true := (Finset.mem_filter.mp hi).2
          simp [this])
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k => ¬ ((x i && y i) = true)),
            (if x i && y i then (-1 : ℤ) else 1) = 1 :=
        Finset.prod_eq_one (fun i hi => by
          have : ¬ ((x i && y i) = true) := (Finset.mem_filter.mp hi).2
          simp [this])
      rw [h1, h2, mul_one]
    rw [hsplit, Finset.prod_const]
  rw [hprod]
  rcases Nat.even_or_odd s.card with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hmod : s.card % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    rw [hr, ← two_mul, pow_mul]
    norm_num
  · have hmod : ¬ (s.card % 2 = 0) := by omega
    simp only [hmod, ↓reduceIte]
    rw [hr, pow_succ, pow_mul]
    norm_num

/-- Exact integer orthogonality `H_k^2 = 2^k I` for every `k : ℕ`. -/
theorem whSign_mul_sum (k : ℕ) (x y : Fin k → Bool) :
    ∑ z : Fin k → Bool, whSign k x z * whSign k z y = if x = y then (2 ^ k : ℤ) else 0 := by
  simp_rw [whSign_eq_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i : Fin k => fun b : Bool =>
    (if x i && b then (-1 : ℤ) else 1) * (if b && y i then (-1 : ℤ) else 1))]
  have hcoord : ∀ i : Fin k,
      ∑ b : Bool, (if x i && b then (-1 : ℤ) else 1) * (if b && y i then (-1 : ℤ) else 1) =
        if x i = y i then (2 : ℤ) else 0 := by
    intro i; cases x i <;> cases y i <;> decide
  simp_rw [hcoord]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.prod_const, Fintype.card_fin]
  · have hex : ∃ i : Fin k, x i ≠ y i := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    simp only [hxy, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

lemma whApply_add {G : Type*} [AddCommGroup G] (k : ℕ) (u v : (Fin k → Bool) → G) :
    whApply k (u + v) = whApply k u + whApply k v := by
  funext x; simp only [whApply, Pi.add_apply, smul_add, Finset.sum_add_distrib]

lemma whApply_sub {G : Type*} [AddCommGroup G] (k : ℕ) (u v : (Fin k → Bool) → G) :
    whApply k (u - v) = whApply k u - whApply k v := by
  funext x; simp only [whApply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

lemma whApply_zero {G : Type*} [AddCommGroup G] (k : ℕ) :
    whApply k (0 : (Fin k → Bool) → G) = 0 := by
  funext x; simp [whApply]

lemma whApply_nsmul {G : Type*} [AddCommGroup G] (k : ℕ) (c : ℕ) (w : (Fin k → Bool) → G) :
    whApply k (fun x => c • w x) = fun x => c • whApply k w x := by
  funext x
  simp only [whApply, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, mul_comm]

/-- Symbolic Walsh-Hadamard square identity `H_k^2 w = 2^k • w` in any `AddCommGroup G`,
    even when `2^k` is singular in `G`. -/
theorem whApply_whApply {G : Type*} [AddCommGroup G] (k : ℕ) (w : (Fin k → Bool) → G) :
    whApply k (whApply k w) = fun x => (2 ^ k : ℕ) • w x := by
  funext x
  dsimp only [whApply]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hrew : ∀ y : Fin k → Bool,
      ∑ z : Fin k → Bool, (whSign k x z * whSign k z y) • w y =
        (∑ z : Fin k → Bool, whSign k x z * whSign k z y) • w y := fun y =>
    (Finset.sum_smul ..).symm
  simp_rw [hrew, whSign_mul_sum]
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [show (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) by push_cast; rfl, natCast_zsmul]

lemma whApply_iterate_add {G : Type*} [AddCommGroup G] (k n : ℕ) (u v : (Fin k → Bool) → G) :
    (whApply k)^[n] (u + v) = (whApply k)^[n] u + (whApply k)^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, whApply_add]
    exact ih (whApply k u) (whApply k v)

lemma whApply_iterate_sub {G : Type*} [AddCommGroup G] (k n : ℕ) (u v : (Fin k → Bool) → G) :
    (whApply k)^[n] (u - v) = (whApply k)^[n] u - (whApply k)^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, whApply_sub]
    exact ih (whApply k u) (whApply k v)

lemma whApply_iterate_zero {G : Type*} [AddCommGroup G] (k n : ℕ) :
    (whApply k)^[n] (0 : (Fin k → Bool) → G) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, whApply_zero]
    exact ih

lemma whApply_iterate_two_mul {G : Type*} [AddCommGroup G] (k i : ℕ) (w : (Fin k → Bool) → G) :
    (whApply k)^[2 * i] w = fun x => (2 ^ (k * i) : ℕ) • w x := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    have h2 : 2 * (i + 1) = 2 * i + 2 := by omega
    rw [h2, Function.iterate_add_apply]
    change (whApply k)^[2 * i] (whApply k (whApply k w)) = _
    rw [whApply_whApply, ih]
    funext x
    rw [← mul_nsmul', ← pow_add, Nat.mul_succ, Nat.add_comm]

/-- Signal rows `W_j` (supported on even `j = 2i`) for Walsh-Hadamard telescoping. -/
def whW {G : Type*} [AddCommGroup G] (k u : ℕ)
    (w : Fin u → (Fin k → Bool) → G) (j : Fin (2 * u - 1)) : (Fin k → Bool) → G :=
  if _ : j.val % 2 = 0 then w ⟨j.val / 2, by omega⟩ else 0

/-- Noise rows `B_j` (`B_0 = B_v = 0`, `B_j` for `1 ≤ j < v`) for Walsh-Hadamard telescoping. -/
def whB {G : Type*} [AddCommGroup G] (k u : ℕ)
    (b : Fin (2 * u - 1 - 1) → (Fin k → Bool) → G) (j : ℕ) : (Fin k → Bool) → G :=
  if h : 1 ≤ j ∧ j < 2 * u - 1 then b ⟨j - 1, by omega⟩ else 0

/-- Telescoped rows `D_j = W_j + B_j - H_k B_{j+1}` for Walsh-Hadamard telescoping. -/
def whD {G : Type*} [AddCommGroup G] (k u : ℕ)
    (wb : (Fin u → (Fin k → Bool) → G) × (Fin (2 * u - 1 - 1) → (Fin k → Bool) → G))
    (j : Fin (2 * u - 1)) : (Fin k → Bool) → G :=
  whW k u wb.1 j + whB k u wb.2 j.val - whApply k (whB k u wb.2 (j.val + 1))

/-- Backward substitution recovering the noise vectors `B_{v - r}` from `(W, D)` without division. -/
def whRecoverB {G : Type*} [AddCommGroup G] (k u : ℕ)
    (w : Fin u → (Fin k → Bool) → G) (d : Fin (2 * u - 1) → (Fin k → Bool) → G) :
    ℕ → (Fin k → Bool) → G
  | 0 => 0
  | r + 1 =>
    if h : r < 2 * u - 1 then
      let j : Fin (2 * u - 1) := ⟨2 * u - 1 - 1 - r, by omega⟩
      d j - whW k u w j + whApply k (whRecoverB k u w d r)
    else 0

/-- Backward substitution recovers `B_{v - r}` from `(W, D)` for every `r ≤ v - 1`. -/
lemma whRecoverB_whD {G : Type*} [AddCommGroup G] (k u : ℕ)
    (wb : (Fin u → (Fin k → Bool) → G) × (Fin (2 * u - 1 - 1) → (Fin k → Bool) → G))
    (r : ℕ) (hr : r ≤ 2 * u - 1 - 1) :
    whRecoverB k u wb.1 (whD k u wb) r = whB k u wb.2 (2 * u - 1 - r) := by
  induction r with
  | zero =>
    dsimp only [whRecoverB, whB]
    have hnot : ¬ (1 ≤ 2 * u - 1 - 0 ∧ 2 * u - 1 - 0 < 2 * u - 1) := by omega
    simp only [hnot, ↓reduceDIte]
  | succ r ih =>
    have hrlt : r < 2 * u - 1 := by omega
    have hih := ih (by omega)
    unfold whRecoverB
    simp only [hrlt, ↓reduceDIte, hih]
    dsimp only [whD]
    have hv1 : 2 * u - 1 - 1 - r = 2 * u - 1 - (r + 1) := by omega
    have hv2 : 2 * u - 1 - 1 - r + 1 = 2 * u - 1 - r := by omega
    rw [show whB k u wb.2 (2 * u - 1 - 1 - r + 1) = whB k u wb.2 (2 * u - 1 - r) from
        congrArg (whB k u wb.2) hv2,
      show whB k u wb.2 (2 * u - 1 - 1 - r) = whB k u wb.2 (2 * u - 1 - (r + 1)) from
        congrArg (whB k u wb.2) hv1]
    abel

/-- Subadditivity bound for the telescoped table `D`:
    `H(D) ≤ (2u - 1) * 2^k * H(convPow M₀ (2^(k+1)))`. -/
lemma walsh_hadamard_D_subadd {G : Type*} [AddCommGroup G] [Fintype G]
    {k u : ℕ} (hk : 1 ≤ k) (M₀ : FinLaw G) (hneg : M₀.neg = M₀) :
    let Idx := Fin k → Bool
    let v : ℕ := 2 * u - 1
    let Ω : FinLaw ((Fin u → Idx → G) × (Fin (v - 1) → Idx → G)) :=
      (FinLaw.pi (fun _ : Fin u => FinLaw.pi (fun _ : Idx => M₀))).prod
        (FinLaw.pi (fun _ : Fin (v - 1) => FinLaw.pi (fun _ : Idx => M₀)))
    shannonH (Ω.map (whD k u)) ≤
      (v : ℝ) * ((2 ^ k : ℕ) : ℝ) * shannonH (convPow M₀ (2 ^ (k + 1))) := by
  intro Idx v Ω
  have hcard_idx : Fintype.card Idx = 2 ^ k := by
    dsimp only [Idx]
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
  let AllIdx := (Fin u × Idx) ⊕ (Fin (v - 1) × Idx)
  let eAll : ((Fin u → Idx → G) × (Fin (v - 1) → Idx → G)) ≃ (AllIdx → G) :=
    { toFun := fun wb t => match t with
        | Sum.inl p => wb.1 p.1 p.2
        | Sum.inr p => wb.2 p.1 p.2
      invFun := fun z => (fun i x => z (Sum.inl (i, x)), fun r x => z (Sum.inr (r, x)))
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun z => funext fun t => by cases t <;> rfl }
  have hΩ_all : Ω.map eAll = FinLaw.pi (fun _ : AllIdx => M₀) := by
    ext z
    rw [FinLaw.map_p_of_equiv]
    simp only [Ω, FinLaw.pi, FinLaw.prod, eAll, Equiv.coe_fn_symm_mk]
    change _ = ∏ t : (Fin u × Idx) ⊕ (Fin (v - 1) × Idx), M₀.p (z t)
    rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  have hentry : ∀ (j : Fin v) (x : Idx),
      shannonH (Ω.map (fun wb => whD k u wb j x)) ≤ shannonH (convPow M₀ (2 ^ (k + 1))) := by
    intro j x
    classical
    let sgn : AllIdx → ℤ := fun t => match t with
      | Sum.inl p => if j.val % 2 = 0 ∧ p.1.val = j.val / 2 ∧ p.2 = x then 1 else 0
      | Sum.inr p =>
          (if p.1.val + 1 = j.val ∧ p.2 = x then (1 : ℤ) else 0) +
            (if p.1.val = j.val then -whSign k x p.2 else 0)
    have hsgn_val : ∀ t : AllIdx, sgn t = 1 ∨ sgn t = -1 ∨ sgn t = 0 := by
      intro t
      cases t with
      | inl p => dsimp only [sgn]; split_ifs <;> simp
      | inr p =>
        dsimp only [sgn]
        by_cases h1 : p.1.val + 1 = j.val ∧ p.2 = x
        · have h2 : ¬ (p.1.val = j.val) := by omega
          simp [h1, h2]
        · simp only [h1, ↓reduceIte, zero_add]
          by_cases h2 : p.1.val = j.val
          · simp only [h2, ↓reduceIte]
            rcases whSign_eq_one_or_neg_one k x p.2 with hw | hw <;> simp [hw]
          · simp [h2]
    have hD_eq : ∀ wb, whD k u wb j x = ∑ t : AllIdx, sgn t • eAll wb t := by
      intro wb
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hWpart : ∑ i : Fin u, ∑ y : Idx, sgn (Sum.inl (i, y)) • wb.1 i y = whW k u wb.1 j x := by
        dsimp only [sgn, whW]
        by_cases he : j.val % 2 = 0
        · simp only [he, true_and, ↓reduceDIte]
          let i₀ : Fin u := ⟨j.val / 2, by omega⟩
          rw [Finset.sum_eq_single i₀]
          · rw [Finset.sum_eq_single x]
            · simp [i₀]
            · intro y _ hy; simp [hy]
            · intro hx; exact False.elim (hx (Finset.mem_univ x))
          · intro i _ hi
            refine Finset.sum_eq_zero (fun y _ => ?_)
            have hne : i.val ≠ j.val / 2 := fun h => hi (Fin.ext h)
            simp [hne]
          · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
        · simp only [he, false_and, ↓reduceIte, zero_zsmul, Finset.sum_const_zero, ↓reduceDIte]
          rfl
      have hBpart : ∑ r : Fin (v - 1), ∑ y : Idx, sgn (Sum.inr (r, y)) • wb.2 r y =
          whB k u wb.2 j.val x - whApply k (whB k u wb.2 (j.val + 1)) x := by
        have hsplitB : ∑ r : Fin (v - 1), ∑ y : Idx, sgn (Sum.inr (r, y)) • wb.2 r y =
            (∑ r : Fin (v - 1), ∑ y : Idx,
              (if r.val + 1 = j.val ∧ y = x then (1 : ℤ) else 0) • wb.2 r y) +
            (∑ r : Fin (v - 1), ∑ y : Idx,
              (if r.val = j.val then -whSign k x y else 0) • wb.2 r y) := by
          simp_rw [sgn, add_zsmul, Finset.sum_add_distrib]
        rw [hsplitB]
        have hB1 : ∑ r : Fin (v - 1), ∑ y : Idx,
              (if r.val + 1 = j.val ∧ y = x then (1 : ℤ) else 0) • wb.2 r y =
            whB k u wb.2 j.val x := by
          dsimp only [whB]
          by_cases hj1 : 1 ≤ j.val
          · have hcond : 1 ≤ j.val ∧ j.val < 2 * u - 1 := ⟨hj1, j.isLt⟩
            simp only [hcond, and_self, ↓reduceDIte]
            let r₀ : Fin (v - 1) := ⟨j.val - 1, by omega⟩
            rw [Finset.sum_eq_single r₀]
            · rw [Finset.sum_eq_single x]
              · have hreq : r₀.val + 1 = j.val := by dsimp only [r₀]; omega
                simp [hreq, r₀]
              · intro y _ hy; simp [hy]
              · intro hx; exact False.elim (hx (Finset.mem_univ x))
            · intro r _ hr
              refine Finset.sum_eq_zero (fun y _ => ?_)
              have hne : r.val + 1 ≠ j.val := fun h => hr (Fin.ext (by dsimp only [r₀]; omega))
              simp [hne]
            · intro hr₀; exact False.elim (hr₀ (Finset.mem_univ r₀))
          · have hcond : ¬ (1 ≤ j.val ∧ j.val < 2 * u - 1) := by omega
            simp only [hcond, ↓reduceDIte]
            refine Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun y _ => ?_))
            have hne : r.val + 1 ≠ j.val := by omega
            simp [hne]
        have hB2 : ∑ r : Fin (v - 1), ∑ y : Idx,
              (if r.val = j.val then -whSign k x y else 0) • wb.2 r y =
            -(whApply k (whB k u wb.2 (j.val + 1)) x) := by
          dsimp only [whB, whApply]
          by_cases hjv : j.val + 1 < 2 * u - 1
          · have hcond : 1 ≤ j.val + 1 ∧ j.val + 1 < 2 * u - 1 := ⟨by omega, hjv⟩
            simp only [hcond, and_self, ↓reduceDIte, Nat.add_sub_cancel]
            let r₁ : Fin (v - 1) := ⟨j.val, by omega⟩
            rw [Finset.sum_eq_single r₁]
            · simp only [r₁, ↓reduceIte, neg_smul, Finset.sum_neg_distrib]; rfl
            · intro r _ hr
              refine Finset.sum_eq_zero (fun y _ => ?_)
              have hne : r.val ≠ j.val := fun h => hr (Fin.ext h)
              simp [hne]
            · intro hr₁; exact False.elim (hr₁ (Finset.mem_univ r₁))
          · have hcond : ¬ (1 ≤ j.val + 1 ∧ j.val + 1 < 2 * u - 1) := by omega
            simp only [hcond, ↓reduceDIte, Pi.zero_apply, smul_zero, Finset.sum_const_zero, neg_zero]
            refine Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero (fun y _ => ?_))
            have hne : r.val ≠ j.val := by omega
            simp [hne]
        rw [hB1, hB2, sub_eq_add_neg]
      dsimp only [whD, Pi.sub_apply, Pi.add_apply, eAll, Equiv.coe_fn_mk]
      change whW k u wb.1 j x + whB k u wb.2 j.val x - whApply k (whB k u wb.2 (j.val + 1)) x = _
      rw [hWpart, hBpart]
      abel
    have hlaw : Ω.map (fun wb => whD k u wb j x) =
        convPow M₀ ((Finset.univ.filter (fun t : AllIdx => sgn t = 1)).card +
          (Finset.univ.filter (fun t : AllIdx => sgn t = -1)).card) := by
      have hcomp : (fun wb => whD k u wb j x) = (fun z : AllIdx → G => ∑ t : AllIdx, sgn t • z t) ∘ eAll := by
        funext wb; exact hD_eq wb
      rw [hcomp, ← FinLaw.map_comp, hΩ_all, pi_signed_sum_eq_convPow M₀ sgn hsgn_val,
        hneg, ← convPow_add]
    rw [hlaw]
    refine shannonH_convPow_mono M₀ ?_
    let S₁ : Finset AllIdx := {Sum.inl (⟨j.val / 2, by omega⟩, x)}
    let S₂ : Finset AllIdx := if h : 1 ≤ j.val then {Sum.inr (⟨j.val - 1, by omega⟩, x)} else ∅
    let S₃ : Finset AllIdx :=
      if h : j.val < v - 1 then Finset.univ.image (fun y : Idx => Sum.inr (⟨j.val, h⟩, y)) else ∅
    have hdisj : Disjoint (Finset.univ.filter (fun t : AllIdx => sgn t = 1))
        (Finset.univ.filter (fun t : AllIdx => sgn t = -1)) := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hsub : (Finset.univ.filter (fun t : AllIdx => sgn t = 1)) ∪
          (Finset.univ.filter (fun t : AllIdx => sgn t = -1)) ⊆ S₁ ∪ S₂ ∪ S₃ := by
      intro t ht
      have hne0 : sgn t ≠ 0 := by
        rcases Finset.mem_union.mp ht with h | h <;>
          (simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h; omega)
      cases t with
      | inl p =>
        have hp : j.val % 2 = 0 ∧ p.1.val = j.val / 2 ∧ p.2 = x := by
          by_contra hnot; exact hne0 (by simp [sgn, hnot])
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        simp only [S₁, Finset.mem_singleton]
        exact congrArg Sum.inl (Prod.ext (Fin.ext hp.2.1) hp.2.2)
      | inr p =>
        by_cases h1 : p.1.val + 1 = j.val ∧ p.2 = x
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          have hj1 : 1 ≤ j.val := by omega
          simp only [S₂, hj1, ↓reduceDIte, Finset.mem_singleton]
          exact congrArg Sum.inr (Prod.ext (Fin.ext (by dsimp only; omega)) h1.2)
        · have h2 : p.1.val = j.val := by
            by_contra hnot; exact hne0 (by simp [sgn, h1, hnot])
          have hjlt : j.val < v - 1 := by omega
          refine Finset.mem_union_right _ ?_
          simp only [S₃, hjlt, ↓reduceDIte, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨p.2, congrArg Sum.inr (Prod.ext (Fin.ext h2.symm) rfl)⟩
    have hcard_le : (Finset.univ.filter (fun t : AllIdx => sgn t = 1)).card +
          (Finset.univ.filter (fun t : AllIdx => sgn t = -1)).card ≤
        S₁.card + S₂.card + S₃.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc ((Finset.univ.filter (fun t : AllIdx => sgn t = 1)) ∪
              (Finset.univ.filter (fun t : AllIdx => sgn t = -1))).card
          ≤ (S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card hsub
        _ ≤ (S₁ ∪ S₂).card + S₃.card := Finset.card_union_le _ _
        _ ≤ S₁.card + S₂.card + S₃.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hS1 : S₁.card ≤ 1 := by simp [S₁]
    have hS2 : S₂.card ≤ 1 := by dsimp only [S₂]; split_ifs <;> simp
    have hS3 : S₃.card ≤ 2 ^ k := by
      dsimp only [S₃]
      split_ifs
      · calc (Finset.univ.image _).card ≤ (Finset.univ : Finset Idx).card := Finset.card_image_le
          _ = 2 ^ k := by rw [Finset.card_univ, hcard_idx]
      · simp
    have h2k : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hpow_succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    omega
  calc shannonH (Ω.map (whD k u))
      ≤ ∑ j : Fin v, shannonH (Ω.map (fun wb => whD k u wb j)) := uh_shannonH_pi_le_sum Ω (whD k u)
    _ ≤ ∑ j : Fin v, ∑ x : Idx, shannonH (Ω.map (fun wb => whD k u wb j x)) :=
        Finset.sum_le_sum (fun j _ => uh_shannonH_pi_le_sum Ω (fun wb => whD k u wb j))
    _ ≤ ∑ _j : Fin v, ∑ _x : Idx, shannonH (convPow M₀ (2 ^ (k + 1))) :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun x _ => hentry j x))
    _ = (v : ℝ) * ((2 ^ k : ℕ) : ℝ) * shannonH (convPow M₀ (2 ^ (k + 1))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hcard_idx, nsmul_eq_mul]
        ring

/-- **Parametric Walsh-Hadamard telescoping entropy inequality** (eq. (5.1)-(5.2)):
    for any `k ≥ 1`, `u ≥ 1`, and symmetric law `M₀` (`M₀.neg = M₀`), with `v = 2u - 1`,
    `H(∑_{i < u} 2^{k i} M_i) ≤ H(M₀) + v * (H(M₀^{* 2^{k+1}}) - H(M₀))`. -/
theorem walsh_hadamard_telescoping {G : Type*} [AddCommGroup G] [Fintype G]
    {k u : ℕ} (hk : 1 ≤ k) (hu : 1 ≤ u) (M₀ : FinLaw G) (hneg : M₀.neg = M₀) :
    shannonH ((FinLaw.pi (fun _ : Fin u => M₀)).map
        (fun m => ∑ i : Fin u, (2 ^ (k * i.val)) • m i)) ≤
      shannonH M₀ + ((2 * u - 1 : ℕ) : ℝ) * (shannonH (convPow M₀ (2 ^ (k + 1))) - shannonH M₀) := by
  let Idx := Fin k → Bool
  let v : ℕ := 2 * u - 1
  have hv : 1 ≤ v := by omega
  have hcard_idx : Fintype.card Idx = 2 ^ k := by
    dsimp only [Idx]
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
  let Ω : FinLaw ((Fin u → Idx → G) × (Fin (v - 1) → Idx → G)) :=
    (FinLaw.pi (fun _ : Fin u => FinLaw.pi (fun _ : Idx => M₀))).prod
      (FinLaw.pi (fun _ : Fin (v - 1) => FinLaw.pi (fun _ : Idx => M₀)))
  let Yof : (Fin u → Idx → G) → Idx → G := fun w x =>
    ∑ i : Fin u, (2 ^ (k * i.val)) • w i x
  let Yfn : ((Fin u → Idx → G) × (Fin (v - 1) → Idx → G)) → Idx → G := fun wb => Yof wb.1
  -- Step 1: Exact telescoping ∑_{j < v} H_k^j D_j = Y
  have htele : ∀ wb, ∑ j : Fin v, (whApply k)^[j.val] (whD k u wb j) = Yfn wb := by
    intro wb
    have hsplit : ∑ j : Fin v, (whApply k)^[j.val] (whD k u wb j) =
        (∑ j : Fin v, (whApply k)^[j.val] (whW k u wb.1 j)) +
          ∑ j : Fin v, ((whApply k)^[j.val] (whB k u wb.2 j.val) -
            (whApply k)^[j.val + 1] (whB k u wb.2 (j.val + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [whD]
      rw [whApply_iterate_sub, whApply_iterate_add, Function.iterate_succ_apply]
      abel
    have hBzero : ∑ j : Fin v, ((whApply k)^[j.val] (whB k u wb.2 j.val) -
          (whApply k)^[j.val + 1] (whB k u wb.2 (j.val + 1))) = 0 := by
      let f : ℕ → Idx → G := fun n => (whApply k)^[n] (whB k u wb.2 n)
      have h1 : ∑ j : Fin v, (f j.val - f (j.val + 1)) =
          ∑ n ∈ Finset.range v, (f n - f (n + 1)) :=
        Fin.sum_univ_eq_sum_range (fun n => f n - f (n + 1)) v
      have h2 : ∑ n ∈ Finset.range v, (f n - f (n + 1)) =
          -(∑ n ∈ Finset.range v, (f (n + 1) - f n)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun n _ => by abel)
      rw [h1, h2, Finset.sum_range_sub]
      have hf0 : f 0 = 0 := by
        dsimp only [f, whB]
        have hnot : ¬ (1 ≤ 0 ∧ 0 < 2 * u - 1) := by omega
        simp only [hnot, ↓reduceDIte, Function.iterate_zero, id_eq]
      have hfv : f v = 0 := by
        dsimp only [f, whB]
        have hnot : ¬ (1 ≤ v ∧ v < 2 * u - 1) := by dsimp only [v]; omega
        simp only [hnot, ↓reduceDIte, whApply_iterate_zero]
      rw [hf0, hfv]; abel
    have hWeven : ∑ j : Fin v, (whApply k)^[j.val] (whW k u wb.1 j) = Yfn wb := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin v => j.val % 2 = 0)]
      have hodd : ∑ j ∈ Finset.univ.filter (fun j : Fin v => ¬ (j.val % 2 = 0)),
            (whApply k)^[j.val] (whW k u wb.1 j) = 0 := by
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hnot : ¬ (j.val % 2 = 0) := (Finset.mem_filter.mp hj).2
        dsimp only [whW]; simp only [hnot, ↓reduceDIte, whApply_iterate_zero]
      rw [hodd, add_zero]
      have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin v => j.val % 2 = 0),
            (whApply k)^[j.val] (whW k u wb.1 j) =
          ∑ i : Fin u, (fun x : Idx => (2 ^ (k * i.val)) • wb.1 i x) := by
        refine Finset.sum_bij (fun j _ => (⟨j.val / 2, by omega⟩ : Fin u)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ h
          have he1 : j₁.val % 2 = 0 := (Finset.mem_filter.mp hj₁).2
          have he2 : j₂.val % 2 = 0 := (Finset.mem_filter.mp hj₂).2
          have hv_eq : j₁.val / 2 = j₂.val / 2 := congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨2 * i.val, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (2 * i.val) % 2 = 0; omega⟩, ?_⟩
          exact Fin.ext (by change (2 * i.val) / 2 = i.val; omega)
        · intro j hj
          have he : j.val % 2 = 0 := (Finset.mem_filter.mp hj).2
          dsimp only [whW]; simp only [he, ↓reduceDIte]
          have h2 : j.val = 2 * (j.val / 2) := by omega
          rw [show (whApply k)^[j.val] = (whApply k)^[2 * (j.val / 2)] from
            congrArg (Nat.iterate (whApply k)) h2]
          exact whApply_iterate_two_mul k (j.val / 2) (wb.1 ⟨j.val / 2, by omega⟩)
      rw [hbij]
      funext x
      rw [Finset.sum_apply]
    rw [hsplit, hBzero, add_zero, hWeven]
  -- Step 2: Entropy of Y equals 2^k * H(Y_single)
  let Y_single : FinLaw G :=
    (FinLaw.pi (fun _ : Fin u => M₀)).map (fun m => ∑ i : Fin u, (2 ^ (k * i.val)) • m i)
  have hHY : shannonH (Ω.map Yfn) = ((2 ^ k : ℕ) : ℝ) * shannonH Y_single := by
    have hfst : Ω.map Prod.fst = FinLaw.pi (fun _ : Fin u => FinLaw.pi (fun _ : Idx => M₀)) :=
      FinLaw.prod_fst _ _
    have hYlaw : Ω.map Yfn = FinLaw.pi (fun _ : Idx => Y_single) := by
      have h1 : Ω.map Yfn = (FinLaw.pi (fun _ : Fin u => FinLaw.pi (fun _ : Idx => M₀))).map Yof := by
        rw [← hfst, FinLaw.map_comp]; rfl
      rw [h1]
      have hcomp : Yof = (fun g (x : Idx) => ∑ i : Fin u, (2 ^ (k * i.val)) • g x i) ∘
          (fun w (x : Idx) (i : Fin u) => w i x) := rfl
      rw [hcomp, ← FinLaw.map_comp, pi_pi_swap]
      exact pi_map_coordwise (fun _ : Idx => FinLaw.pi (fun _ : Fin u => M₀))
        (fun _ (m : Fin u → G) => ∑ i : Fin u, (2 ^ (k * i.val)) • m i)
    rw [hYlaw, shannonH_pi, Finset.sum_const, Finset.card_univ, hcard_idx, nsmul_eq_mul]
  -- Step 3: Backward recovery of B from (W, D) gives H(D | Y) ≥ (v - 1) * 2^k * H(M₀)
  have hH_D_given_Y : ((v - 1 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * shannonH M₀ ≤
      condH (Ω.map (fun wb => (whD k u wb, Yfn wb))) := by
    have hdet := condH_le_of_det_cond Ω (whD k u) Prod.fst Yof
    have hcondW : condH (Ω.map (fun wb => (whD k u wb, wb.1))) =
        ((v - 1 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * shannonH M₀ := by
      rw [condH_eq_sub]
      have hbij : shannonH (Ω.map (fun wb => (whD k u wb, wb.1))) = shannonH Ω :=
        shannonH_map_eq_self_of_bij Ω (fun wb => (whD k u wb, wb.1))
          (fun dw => (dw.2, fun i : Fin (v - 1) => whRecoverB k u dw.2 dw.1 (v - 1 - i.val)))
          (fun wb => Prod.ext rfl (funext fun i => by
            have hi : i.val < 2 * u - 1 - 1 := i.isLt
            have hle : 2 * u - 1 - 1 - i.val ≤ 2 * u - 1 - 1 := Nat.sub_le _ _
            change whRecoverB k u wb.1 (whD k u wb) (2 * u - 1 - 1 - i.val) = wb.2 i
            rw [whRecoverB_whD k u wb (2 * u - 1 - 1 - i.val) hle]
            dsimp only [whB]
            have h1 : 1 ≤ 2 * u - 1 - (2 * u - 1 - 1 - i.val) ∧
                2 * u - 1 - (2 * u - 1 - 1 - i.val) < 2 * u - 1 := by omega
            simp only [h1, and_self, ↓reduceDIte]
            exact congrArg wb.2 (Fin.ext (by change 2 * u - 1 - (2 * u - 1 - 1 - i.val) - 1 = i.val; omega))))
      have hsnd : (Ω.map (fun wb => (whD k u wb, wb.1))).snd = Ω.map Prod.fst := by
        unfold FinLaw.snd; rw [FinLaw.map_comp]; rfl
      have hΩprod : shannonH Ω = shannonH (Ω.map Prod.fst) + shannonH (Ω.map Prod.snd) := by
        have h1 : Ω.map Prod.fst = FinLaw.pi (fun _ : Fin u => FinLaw.pi (fun _ : Idx => M₀)) :=
          FinLaw.prod_fst _ _
        have h2 : Ω.map Prod.snd = FinLaw.pi (fun _ : Fin (v - 1) => FinLaw.pi (fun _ : Idx => M₀)) :=
          FinLaw.prod_snd _ _
        rw [h1, h2]
        exact shannonH_prod _ _
      have hHB : shannonH (Ω.map Prod.snd) =
          ((v - 1 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * shannonH M₀ := by
        have h2 : Ω.map Prod.snd = FinLaw.pi (fun _ : Fin (v - 1) => FinLaw.pi (fun _ : Idx => M₀)) :=
          FinLaw.prod_snd _ _
        rw [h2, shannonH_pi]
        simp_rw [shannonH_pi, Finset.sum_const, Finset.card_univ, hcard_idx, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      rw [hbij, hsnd, hΩprod, hHB]; ring
    linarith only [hdet, hcondW]
  -- Step 4: Subadditivity on D
  have hHD_le : shannonH (Ω.map (whD k u)) ≤
      (v : ℝ) * ((2 ^ k : ℕ) : ℝ) * shannonH (convPow M₀ (2 ^ (k + 1))) :=
    walsh_hadamard_D_subadd hk M₀ hneg
  -- Step 5: Combine H(D) = H(Y) + H(D | Y) and divide by 2^k > 0
  have hdet_D : shannonH (Ω.map (whD k u)) =
      shannonH (Ω.map Yfn) + condH (Ω.map (fun wb => (whD k u wb, Yfn wb))) := by
    have h := shannonH_eq_add_condH_of_det Ω (whD k u)
      (fun d => ∑ j : Fin v, (whApply k)^[j.val] (d j))
    have h1 : (fun wb => ∑ j : Fin v, (whApply k)^[j.val] (whD k u wb j)) = Yfn := funext htele
    have h2 : (fun wb => (whD k u wb, ∑ j : Fin v, (whApply k)^[j.val] (whD k u wb j))) =
        fun wb => (whD k u wb, Yfn wb) := funext (fun wb => Prod.ext rfl (htele wb))
    rwa [h1, h2] at h
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hv_cast : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hv
  rw [hv_cast] at hH_D_given_Y
  have hineq : ((2 ^ k : ℕ) : ℝ) * shannonH Y_single ≤
      ((2 ^ k : ℕ) : ℝ) * (shannonH M₀ + (v : ℝ) * (shannonH (convPow M₀ (2 ^ (k + 1))) - shannonH M₀)) := by
    linarith only [hdet_D, hHY, hH_D_given_Y, hHD_le]
  exact le_of_mul_le_mul_left hineq h2k_pos

/-- Block regrouping of dyadic sums: `uhDyadicSum N (u * k)` equals a `2^k`-radix sum of `u`
    independent copies of `uhDyadicSum N k`. -/
lemma uhDyadicSum_mul {G : Type*} [AddCommGroup G] [Fintype G] (N : FinLaw G) (k u : ℕ) :
    uhDyadicSum N (u * k) =
      (FinLaw.pi (fun _ : Fin u => uhDyadicSum N k)).map
        (fun m => ∑ i : Fin u, (2 ^ (k * i.val)) • m i) := by
  unfold uhDyadicSum
  have hre : (FinLaw.pi (fun _ : Fin (u * k) => N)).map
        (fun v (p : Fin u × Fin k) => v (finProdFinEquiv p)) =
      FinLaw.pi (fun _ : Fin u × Fin k => N) :=
    pi_map_reindex finProdFinEquiv.symm (fun _ => N)
  let eCur : (Fin u × Fin k → G) ≃ (Fin u → Fin k → G) := Equiv.curry (Fin u) (Fin k) G
  have hcur : (FinLaw.pi (fun _ : Fin u × Fin k => N)).map eCur =
      FinLaw.pi (fun _ : Fin u => FinLaw.pi (fun _ : Fin k => N)) := by
    ext g
    rw [FinLaw.map_p_of_equiv]
    simp only [FinLaw.pi, eCur, Fintype.prod_prod_type]
    rfl
  have hfn : (fun v : Fin (u * k) → G => ∑ t : Fin (u * k), (2 ^ t.val) • v t) =
      (fun m : Fin u → G => ∑ i : Fin u, (2 ^ (k * i.val)) • m i) ∘
        ((fun g (i : Fin u) => ∑ r : Fin k, (2 ^ r.val) • g i r) ∘
          (eCur ∘ fun v (p : Fin u × Fin k) => v (finProdFinEquiv p))) := by
    funext v
    dsimp only [Function.comp_apply, eCur]
    rw [← Fintype.sum_equiv finProdFinEquiv
      (fun p : Fin u × Fin k => (2 ^ (finProdFinEquiv p).val) • v (finProdFinEquiv p))
      (fun t : Fin (u * k) => (2 ^ t.val) • v t)
      (fun p => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    change (2 ^ (r.val + k * i.val)) • v (finProdFinEquiv (i, r)) = _
    rw [pow_add, mul_nsmul]
    rfl
  rw [hfn, ← FinLaw.map_comp, ← FinLaw.map_comp, ← FinLaw.map_comp, hre, hcur,
    pi_map_coordwise (fun _ : Fin u => FinLaw.pi (fun _ : Fin k => N))
      (fun _ (v : Fin k → G) => ∑ r : Fin k, (2 ^ r.val) • v r)]

/-- Express `symMask Q s` (`s ≥ 2`) as a `{-1, 1}`-linear combination of `2^(s-1)` copies of `Q`. -/
lemma symMask_eq_Q_linComb {G : Type*} [AddCommGroup G] [Fintype G]
    (Q : FinLaw G) {s : ℕ} (hs : 2 ≤ s) :
    (FinLaw.pi (fun _ : Fin (2 ^ (s - 1)) => Q)).map
      (fun q => ∑ i : Fin (2 ^ (s - 1)), (if i.val < 2 ^ (s - 2) then (1 : ℤ) else -1) • q i) =
    symMask Q s := by
  let cs : Fin (2 ^ (s - 1)) → ℤ := fun i => if i.val < 2 ^ (s - 2) then 1 else -1
  have h := pi_signed_sum_eq_convPow Q cs (fun i => by dsimp only [cs]; split_ifs <;> simp)
  have hhalf : 2 ^ (s - 1) = 2 ^ (s - 2) + 2 ^ (s - 2) := by
    have : s - 1 = (s - 2) + 1 := by omega
    rw [this, pow_succ, mul_two]
  have hcp : (Finset.univ.filter (fun i : Fin (2 ^ (s - 1)) => cs i = 1)).card = 2 ^ (s - 2) := by
    have hfilt : Finset.univ.filter (fun i : Fin (2 ^ (s - 1)) => cs i = 1) =
        Finset.univ.image (fun j : Fin (2 ^ (s - 2)) => (⟨j.val, by omega⟩ : Fin (2 ^ (s - 1)))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cs]
      constructor
      · intro hi
        have hlt : i.val < 2 ^ (s - 2) := by by_contra hge; simp [hge] at hi
        exact ⟨⟨i.val, hlt⟩, Fin.ext rfl⟩
      · rintro ⟨j, rfl⟩; simp [j.isLt]
    have hinj : Function.Injective (fun j : Fin (2 ^ (s - 2)) =>
        (⟨j.val, by omega⟩ : Fin (2 ^ (s - 1)))) := fun _ _ hab =>
      Fin.ext (by simpa using congrArg Fin.val hab)
    rw [hfilt, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  have hcn : (Finset.univ.filter (fun i : Fin (2 ^ (s - 1)) => cs i = -1)).card = 2 ^ (s - 2) := by
    have hfilt : Finset.univ.filter (fun i : Fin (2 ^ (s - 1)) => cs i = -1) =
        Finset.univ.image (fun j : Fin (2 ^ (s - 2)) =>
          (⟨2 ^ (s - 2) + j.val, by omega⟩ : Fin (2 ^ (s - 1)))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, cs]
      constructor
      · intro hi
        have hge : ¬ i.val < 2 ^ (s - 2) := by intro hlt; simp [hlt] at hi
        exact ⟨⟨i.val - 2 ^ (s - 2), by omega⟩, Fin.ext (by dsimp only; omega)⟩
      · rintro ⟨j, rfl⟩
        have hnot : ¬ (2 ^ (s - 2) + j.val < 2 ^ (s - 2)) := by omega
        simp [hnot]
    have hinj : Function.Injective (fun j : Fin (2 ^ (s - 2)) =>
        (⟨2 ^ (s - 2) + j.val, by omega⟩ : Fin (2 ^ (s - 1)))) := fun _ _ hab =>
      Fin.ext (by have := congrArg Fin.val hab; dsimp only at this; omega)
    rw [hfilt, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
  rw [hcp, hcn, ← symMask_eq_convAdd_pow] at h
  exact h

/-- Express `uhDyadicSum (symMask Q s) K` (`s ≥ 2`, `K ≥ 1`) as a `ℤ`-linear combination of
    `K * 2^(s-1)` copies of `Q` having a coefficient equal to `1`. -/
lemma uhDyadicSum_symMask_eq_Q_linComb {G : Type*} [AddCommGroup G] [Fintype G]
    (Q : FinLaw G) {s K : ℕ} (hs : 2 ≤ s) (hK : 1 ≤ K) :
    ∃ (c : Fin (K * 2 ^ (s - 1)) → ℤ) (j₀ : Fin (K * 2 ^ (s - 1))),
      c j₀ = 1 ∧
      (FinLaw.pi (fun _ : Fin (K * 2 ^ (s - 1)) => Q)).map
          (fun q => ∑ t : Fin (K * 2 ^ (s - 1)), c t • q t) =
        uhDyadicSum (symMask Q s) K := by
  let cs : Fin (2 ^ (s - 1)) → ℤ := fun i => if i.val < 2 ^ (s - 2) then 1 else -1
  let c : Fin (K * 2 ^ (s - 1)) → ℤ := fun t =>
    (2 ^ (finProdFinEquiv.symm t).1.val : ℤ) * cs (finProdFinEquiv.symm t).2
  have hpos_i : 0 < 2 ^ (s - 1) := by positivity
  have hpos_half : 0 < 2 ^ (s - 2) := by positivity
  let j₀ : Fin (K * 2 ^ (s - 1)) := finProdFinEquiv (⟨0, by omega⟩, ⟨0, hpos_i⟩)
  refine ⟨c, j₀, ?_, ?_⟩
  · change (2 ^ (finProdFinEquiv.symm (finProdFinEquiv (⟨0, by omega⟩, ⟨0, hpos_i⟩))).1.val : ℤ) *
      cs (finProdFinEquiv.symm (finProdFinEquiv (⟨0, by omega⟩, ⟨0, hpos_i⟩))).2 = 1
    rw [finProdFinEquiv.symm_apply_apply]
    simp [cs, hpos_half]
  · have hre : (FinLaw.pi (fun _ : Fin (K * 2 ^ (s - 1)) => Q)).map
          (fun q (p : Fin K × Fin (2 ^ (s - 1))) => q (finProdFinEquiv p)) =
        FinLaw.pi (fun _ : Fin K × Fin (2 ^ (s - 1)) => Q) :=
      pi_map_reindex finProdFinEquiv.symm (fun _ => Q)
    let eCur : (Fin K × Fin (2 ^ (s - 1)) → G) ≃ (Fin K → Fin (2 ^ (s - 1)) → G) :=
      Equiv.curry (Fin K) (Fin (2 ^ (s - 1))) G
    have hcur : (FinLaw.pi (fun _ : Fin K × Fin (2 ^ (s - 1)) => Q)).map eCur =
        FinLaw.pi (fun _ : Fin K => FinLaw.pi (fun _ : Fin (2 ^ (s - 1)) => Q)) := by
      ext g
      rw [FinLaw.map_p_of_equiv]
      simp only [FinLaw.pi, eCur, Fintype.prod_prod_type]
      rfl
    have hfn : (fun q : Fin (K * 2 ^ (s - 1)) → G => ∑ t : Fin (K * 2 ^ (s - 1)), c t • q t) =
        (fun m : Fin K → G => ∑ j : Fin K, (2 ^ j.val : ℕ) • m j) ∘
          ((fun g (j : Fin K) => ∑ i : Fin (2 ^ (s - 1)), cs i • g j i) ∘
            (eCur ∘ fun q (p : Fin K × Fin (2 ^ (s - 1))) => q (finProdFinEquiv p))) := by
      funext q
      dsimp only [Function.comp_apply, c, eCur]
      rw [← Fintype.sum_equiv finProdFinEquiv
        (fun p : Fin K × Fin (2 ^ (s - 1)) => ((2 ^ p.1.val : ℤ) * cs p.2) • q (finProdFinEquiv p))
        (fun t : Fin (K * 2 ^ (s - 1)) =>
          ((2 ^ (finProdFinEquiv.symm t).1.val : ℤ) * cs (finProdFinEquiv.symm t).2) • q t)
        (fun p => by rw [finProdFinEquiv.symm_apply_apply])]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_smul, ← natCast_zsmul]
      rfl
    rw [hfn, ← FinLaw.map_comp, ← FinLaw.map_comp, ← FinLaw.map_comp, hre, hcur,
      pi_map_coordwise (fun _ : Fin K => FinLaw.pi (fun _ : Fin (2 ^ (s - 1)) => Q))
        (fun _ (v : Fin (2 ^ (s - 1)) → G) => ∑ i : Fin (2 ^ (s - 1)), cs i • v i)]
    have hmask : (fun _ : Fin K =>
          (FinLaw.pi (fun _ : Fin (2 ^ (s - 1)) => Q)).map (fun v => ∑ i : Fin (2 ^ (s - 1)), cs i • v i)) =
        fun _ : Fin K => symMask Q s := by
      funext _; exact symMask_eq_Q_linComb Q hs
    rw [hmask]
    rfl

/-- Pure real-analytic numerical verification for `walsh_hadamard_initial_bound`:
    combines the Walsh-Hadamard master inequality at `b = (27/5) L ≥ 2^2060`
    to yield `(H - h) / (b * D) ≤ 99 / 100`. -/
lemma walsh_hadamard_numeric_bound {L v : ℕ} {b a_s a_M normH : ℝ}
    (hL : 1 ≤ L) (hb : b = (27 : ℝ) / 5 * (L : ℝ)) (hlarge : (2 : ℝ) ^ 2060 ≤ b)
    (hv_le : (v : ℝ) ≤ 2 * (L : ℝ) / 128 + 1)
    (ha_s_ge1 : 1 ≤ a_s) (ha_s_le : a_s ≤ (1 + 1 / b) ^ (2 * L + 17))
    (ha_M_nn : 0 ≤ a_M) (ha_M_le : a_M ≤ a_s * (1 + 3 * 127 / b))
    (hmaster : normH ≤ a_M * (1 + (v : ℝ) * ((1 + 1 / b) ^ 129 - 1)) +
      ((L : ℝ) / b) * a_s / (2 ^ 13 : ℝ) - 1) :
    normH ≤ (99 : ℝ) / 100 := by
  have hb_1e7 : (10 : ℝ) ^ 7 ≤ b := by
    have h1 : (10 : ℝ) ^ 7 ≤ (2 : ℝ) ^ 24 := by norm_num
    have h2 : (2 : ℝ) ^ 24 ≤ (2 : ℝ) ^ 2060 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact h1.trans (h2.trans hlarge)
  have hbpos : 0 < b := lt_of_lt_of_le (by positivity) hb_1e7
  have hinv_le : 1 / b ≤ 1 / (10 : ℝ) ^ 7 :=
    one_div_le_one_div_of_le (by positivity) hb_1e7
  have hL_div_b : (L : ℝ) / b = 5 / 27 := by
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
    rw [hb]; field_simp [ne_of_gt hLpos]
  -- Bound a_s ≤ exp(10/27 + 17/10^7) ≤ 14483/10000
  have ha_s_num : a_s ≤ 14483 / 10000 := by
    have hstep : 1 + 1 / b ≤ Real.exp (1 / b) := by
      have hexp := Real.add_one_le_exp (1 / b)
      linarith only [hexp]
    have hpow_exp : (1 + 1 / b) ^ (2 * L + 17) ≤ Real.exp (((2 * L + 17 : ℕ) : ℝ) / b) := by
      calc (1 + 1 / b) ^ (2 * L + 17)
          ≤ (Real.exp (1 / b)) ^ (2 * L + 17) := pow_le_pow_left₀ (by positivity) hstep _
        _ = Real.exp (((2 * L + 17 : ℕ) : ℝ) * (1 / b)) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp (((2 * L + 17 : ℕ) : ℝ) / b) := by ring_nf
    set z₂ : ℝ := 10 / 27 + 17 / (10 : ℝ) ^ 7
    have harg : ((2 * L + 17 : ℕ) : ℝ) / b ≤ z₂ := by
      have hs_cast : ((2 * L + 17 : ℕ) : ℝ) = 2 * (L : ℝ) + 17 := by push_cast; ring
      rw [hs_cast, add_div, mul_div_assoc, hL_div_b]
      have h17 : 17 / b ≤ 17 / (10 : ℝ) ^ 7 := by
        simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 17)
      have hz₂_def : z₂ = 10 / 27 + 17 / (10 : ℝ) ^ 7 := rfl
      linarith only [h17, hz₂_def]
    have hexp_le : Real.exp z₂ ≤ 14483 / 10000 := by
      have hz0 : 0 ≤ z₂ := by norm_num [z₂]
      have hz1 : z₂ ≤ 1 := by norm_num [z₂]
      have htay := exp_le_taylor5 hz0 hz1
      have hnum : (1 : ℝ) + z₂ + z₂ ^ 2 / 2 + z₂ ^ 3 / 6 + z₂ ^ 4 / 24 + z₂ ^ 5 / 100 ≤ 14483 / 10000 := by
        norm_num [z₂]
      linarith only [htay, hnum]
    exact ha_s_le.trans (hpow_exp.trans ((Real.exp_le_exp.mpr harg).trans hexp_le))
  -- Bound a_M ≤ (14483/10000) * (1 + 381 / 10^7)
  have ha_M_num : a_M ≤ (14483 / 10000 : ℝ) * (1 + 381 / (10 : ℝ) ^ 7) := by
    have h381 : 381 / b ≤ 381 / (10 : ℝ) ^ 7 := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 381)
    have hfac : 1 + 3 * 127 / b ≤ 1 + 381 / (10 : ℝ) ^ 7 := by linarith only [h381]
    have hfac_nn : 0 ≤ 1 + 3 * 127 / b := by positivity
    calc a_M ≤ a_s * (1 + 3 * 127 / b) := ha_M_le
      _ ≤ (14483 / 10000 : ℝ) * (1 + 381 / (10 : ℝ) ^ 7) :=
          mul_le_mul ha_s_num hfac hfac_nn (by norm_num)
  -- Bound v * ((1 + 1/b)^129 - 1)
  have hstages_num : (v : ℝ) * ((1 + 1 / b) ^ 129 - 1) ≤
      (2 / 128 * (5 / 27) + 1 / (10 : ℝ) ^ 7) * 129 / (1 - 129 / (10 : ℝ) ^ 7) := by
    have hstep : 1 + 1 / b ≤ Real.exp (1 / b) := by
      have hexp := Real.add_one_le_exp (1 / b)
      linarith only [hexp]
    have h129_le : 129 / b ≤ 129 / (10 : ℝ) ^ 7 := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 129)
    have h129_lt1 : 129 / b < 1 := by
      have hlt : (129 : ℝ) / (10 : ℝ) ^ 7 < 1 := by norm_num
      linarith only [h129_le, hlt]
    have h129_exp : (1 + 1 / b) ^ 129 ≤ 1 / (1 - 129 / b) := by
      calc (1 + 1 / b) ^ 129
          ≤ (Real.exp (1 / b)) ^ 129 := pow_le_pow_left₀ (by positivity) hstep _
        _ = Real.exp ((129 : ℝ) * (1 / b)) := by
            simpa using (Real.exp_natCast_mul 129 (1 / b)).symm
        _ = Real.exp (129 / b) := by ring_nf
        _ ≤ 1 / (1 - 129 / b) := Real.exp_bound_div_one_sub_of_interval (by positivity) h129_lt1
    have hden_b : 0 < 1 - 129 / b := by linarith only [h129_lt1]
    have hden_c : 0 < 1 - 129 / (10 : ℝ) ^ 7 := by norm_num
    have hden_ge : 1 - 129 / (10 : ℝ) ^ 7 ≤ 1 - 129 / b := by linarith only [h129_le]
    have hpow_sub : (1 + 1 / b) ^ 129 - 1 ≤ (129 / b) / (1 - 129 / (10 : ℝ) ^ 7) := by
      have h1 : 1 / (1 - 129 / b) - 1 = (129 / b) / (1 - 129 / b) := by
        rw [div_sub_one (ne_of_gt hden_b)]; ring
      have h2 : (129 / b) / (1 - 129 / b) ≤ (129 / b) / (1 - 129 / (10 : ℝ) ^ 7) :=
        div_le_div_of_nonneg_left (by positivity) hden_c hden_ge
      linarith only [h129_exp, h1, h2]
    have hv_div_b : (v : ℝ) * (129 / b) ≤ (2 / 128 * (5 / 27) + 1 / (10 : ℝ) ^ 7) * 129 := by
      have h1 : (v : ℝ) / b ≤ 2 / 128 * (5 / 27) + 1 / (10 : ℝ) ^ 7 := by
        have h2 := div_le_div_of_nonneg_right hv_le (le_of_lt hbpos)
        have h3 : (2 * (L : ℝ) / 128 + 1) / b = 2 / 128 * ((L : ℝ) / b) + 1 / b := by ring
        rw [h3, hL_div_b] at h2
        linarith only [h2, hinv_le]
      have h4 : (v : ℝ) * (129 / b) = ((v : ℝ) / b) * 129 := by ring
      linarith only [h1, h4]
    have hv_nn : (0 : ℝ) ≤ (v : ℝ) := by positivity
    calc (v : ℝ) * ((1 + 1 / b) ^ 129 - 1)
        ≤ (v : ℝ) * ((129 / b) / (1 - 129 / (10 : ℝ) ^ 7)) := mul_le_mul_of_nonneg_left hpow_sub hv_nn
      _ = ((v : ℝ) * (129 / b)) / (1 - 129 / (10 : ℝ) ^ 7) := by ring
      _ ≤ (2 / 128 * (5 / 27) + 1 / (10 : ℝ) ^ 7) * 129 / (1 - 129 / (10 : ℝ) ^ 7) :=
          div_le_div_of_nonneg_right hv_div_b (le_of_lt hden_c)
  -- Final rational check (< 0.99 = 99/100)
  have h1_plus_st : 0 ≤ 1 + (v : ℝ) * ((1 + 1 / b) ^ 129 - 1) := by
    have hinv_pos : 0 < 1 / b := by positivity
    have hpow1 : (1 : ℝ) ≤ (1 + 1 / b) ^ 129 := one_le_pow₀ (by linarith only [hinv_pos])
    have hmul_nn : 0 ≤ (v : ℝ) * ((1 + 1 / b) ^ 129 - 1) :=
      mul_nonneg (by positivity) (by linarith only [hpow1])
    linarith only [hmul_nn]
  have hprod_le : a_M * (1 + (v : ℝ) * ((1 + 1 / b) ^ 129 - 1)) ≤
      (14483 / 10000 : ℝ) * (1 + 381 / (10 : ℝ) ^ 7) *
        (1 + (2 / 128 * (5 / 27) + 1 / (10 : ℝ) ^ 7) * 129 / (1 - 129 / (10 : ℝ) ^ 7)) :=
    mul_le_mul ha_M_num (by linarith only [hstages_num]) h1_plus_st (by positivity)
  have htail_le : ((L : ℝ) / b) * a_s / (2 ^ 13 : ℝ) ≤
      (5 / 27 : ℝ) * (14483 / 10000) / (2 ^ 13 : ℝ) := by
    rw [hL_div_b]
    have h1 := mul_le_mul_of_nonneg_left ha_s_num (by norm_num : (0 : ℝ) ≤ 5 / 27)
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hrat : (14483 / 10000 : ℝ) * (1 + 381 / (10 : ℝ) ^ 7) *
        (1 + (2 / 128 * (5 / 27) + 1 / (10 : ℝ) ^ 7) * 129 / (1 - 129 / (10 : ℝ) ^ 7)) +
      (5 / 27 : ℝ) * (14483 / 10000) / (2 ^ 13 : ℝ) - 1 ≤ (99 : ℝ) / 100 := by
    norm_num
  have _ := ha_s_ge1
  have _ := ha_M_nn
  linarith only [hmaster, hprod_le, htail_le, hrat]

/-- **Section 5.2 (Walsh-Hadamard initial shear-law entropy bound)**:
    At `b = (27/5) L ≥ 2^2060`, the canonical `r = 2` shear sum `Z_0 = ∑_{(i,j)} i • Q_{i,j}`
    satisfies `H(Z_0) - h ≤ (99/100) b D`. -/
theorem walsh_hadamard_initial_bound {G : Type} [AddCommGroup G] [Fintype G]
    {m : ℕ} (hm : 2 ≤ m) (hG : IsTorsion m G)
    {F : AdmissiblePenalty G} {b : ℝ} (ctx : ExtremalCtx F b)
    (hb : b = (27 : ℝ) / 5 * (logCeil m : ℝ))
    (hlarge : (2 : ℝ) ^ 2060 ≤ b) :
    shannonH ((FinLaw.pi (fun _ : Fin m × Fin m => ctx.X.convAdd ctx.Y)).map
      (fun q => ∑ p : Fin m × Fin m, p.1.val • q p)) - ctx.h ≤
    (99 : ℝ) / 100 * b * ctx.D := by
  have _ := hG
  set Q := ctx.X.convAdd ctx.Y
  set L := logCeil m
  have hL : 1 ≤ L := logCeil_pos hm
  have hmL : m ≤ 2 ^ L := le_two_pow_logCeil
  have hbpos : 0 < b := ctx.b_pos
  have hDpos : 0 < ctx.D := ctx.D_pos
  have hbDpos : 0 < b * ctx.D := mul_pos hbpos hDpos
  -- Parameters: k = 128, u = ⌈L / 128⌉, v = 2u - 1, s = 2L + 16
  set u := (L + 127) / 128
  have hu : 1 ≤ u := by omega
  have hLu : L ≤ u * 128 := by omega
  set v := 2 * u - 1
  have hv_le : (v : ℝ) ≤ 2 * (L : ℝ) / 128 + 1 := by
    have hnat : 128 * v ≤ 2 * L + 128 := by omega
    have hreal : (128 : ℝ) * (v : ℝ) ≤ 2 * (L : ℝ) + 128 := by exact_mod_cast hnat
    linarith only [hreal]
  set s := 2 * L + 16
  have hs3 : 3 ≤ s := by omega
  have hs2 : 2 ≤ s := by omega
  set N := symMask Q s
  set M₀ := uhDyadicSum N 128
  set a_s := 1 + (shannonH N - ctx.h) / (b * ctx.D)
  set a_M := 1 + (shannonH M₀ - ctx.h) / (b * ctx.D)
  have hNs_bds := symMask_entropy_bound ctx hs2
  dsimp only at hNs_bds
  have ha_s_ge1 : 1 ≤ a_s := hNs_bds.1
  have ha_s_le : a_s ≤ (1 + 1 / b) ^ (2 * L + 17) := hNs_bds.2.1
  have hNs_step : shannonH (symMask Q (s + 1)) - shannonH N ≤ a_s * ctx.D := hNs_bds.2.2
  have hNs_neg : N.neg = N := symMask_neg Q s
  have hM₀_neg : M₀.neg = M₀ := uhDyadicSum_neg N hNs_neg 128
  -- Step 1: Unsigned binary digit masking on Z₀ = ∑ p, p.1 • Q_p
  let ΩQ : FinLaw (Fin m × Fin m → G) := FinLaw.pi (fun _ : Fin m × Fin m => Q)
  let ZQ : (Fin m × Fin m → G) → G := fun q => ∑ p : Fin m × Fin m, p.1.val • q p
  let V : (Fin m × Fin m → G) → (Fin (u * 128) → G) := fun q j =>
    if j.val < L then ∑ p : Fin m × Fin m, (if p.1.val.testBit j.val then (1 : ℤ) else 0) • q p else 0
  have hZQ : ∀ q, ZQ q = ∑ j : Fin (u * 128), (2 ^ j.val) • V q j := by
    intro q
    have hsplit : ∀ p : Fin m × Fin m,
        p.1.val • q p = ∑ j : Fin (u * 128),
          (2 ^ j.val) • (if j.val < L then (if p.1.val.testBit j.val then (1 : ℤ) else 0) • q p else 0) := by
      intro p
      have hplt : p.1.val < 2 ^ L := lt_of_lt_of_le p.1.isLt hmL
      have hbits := nat_eq_sum_testBit L p.1.val hplt
      conv_lhs => rw [← hbits, Finset.sum_smul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (u * 128) => j.val < L)]
      have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin (u * 128) => ¬ (j.val < L)),
            (2 ^ j.val) • (if j.val < L then (if p.1.val.testBit j.val then (1 : ℤ) else 0) • q p else 0) = 0 :=
        Finset.sum_eq_zero (fun j hj => by
          have hnot : ¬ (j.val < L) := (Finset.mem_filter.mp hj).2
          simp [hnot])
      rw [hhi, add_zero]
      symm
      refine Finset.sum_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin L)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ c _ h; exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) h)
      · intro j _
        exact ⟨⟨j.val, lt_of_lt_of_le j.isLt hLu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro j hj
        have hlt : j.val < L := (Finset.mem_filter.mp hj).2
        simp only [hlt, ↓reduceIte]
        cases p.1.val.testBit j.val <;> simp
    dsimp only [ZQ, V]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : j.val < L
    · simp only [hj, ↓reduceIte, Finset.smul_sum]
    · simp only [hj, ↓reduceIte, smul_zero, Finset.sum_const_zero]
  have hmask := shannonH_dyadic_mask_le ΩQ V ZQ hZQ N
  -- Step 2: Diminishing returns on each bit slice j < L (cost ≤ 2^(-13) * a_s * D)
  have hbit_cost : ∑ j : Fin (u * 128), (shannonH ((ΩQ.map (fun q => V q j)).convAdd N) - shannonH N) ≤
      (L : ℝ) * (a_s * ctx.D / (2 ^ 13 : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (u * 128) => j.val < L)]
    have hhi : ∑ j ∈ Finset.univ.filter (fun j : Fin (u * 128) => ¬ (j.val < L)),
          (shannonH ((ΩQ.map (fun q => V q j)).convAdd N) - shannonH N) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hnot : ¬ (j.val < L) := (Finset.mem_filter.mp hj).2
      have h0 : ΩQ.map (fun q => V q j) = FinLaw.dirac 0 := by
        classical
        ext g
        rw [FinLaw.map_p]
        have hval : ∀ q, V q j = 0 := fun q => by simp [V, hnot]
        simp_rw [hval]
        by_cases hg : g = 0
        · subst hg; simp [FinLaw.dirac, ΩQ.sum_eq_one]
        · have hne : (0 : G) ≠ g := Ne.symm hg
          simp [FinLaw.dirac, hg, hne]
      rw [h0, dirac_zero_convAdd, sub_self]
    rw [hhi, add_zero]
    have hlow : ∀ j ∈ Finset.univ.filter (fun j : Fin (u * 128) => j.val < L),
        shannonH ((ΩQ.map (fun q => V q j)).convAdd N) - shannonH N ≤
          a_s * ctx.D / (2 ^ 13 : ℝ) := by
      intro j hj
      have hlt : j.val < L := (Finset.mem_filter.mp hj).2
      let sgn : Fin m × Fin m → ℤ := fun p => if p.1.val.testBit j.val then 1 else 0
      have hVlaw : ΩQ.map (fun q => V q j) =
          (convPow Q (Finset.univ.filter (fun p : Fin m × Fin m => sgn p = 1)).card).convAdd
            (convPow Q.neg 0) := by
        have h1 : (fun q => V q j) = fun q => ∑ p : Fin m × Fin m, sgn p • q p := by
          funext q; simp [V, hlt, sgn]
        rw [h1]
        have h2 := pi_signed_sum_eq_convPow Q sgn (fun p => by dsimp only [sgn]; split_ifs <;> simp)
        have hneg0 : (Finset.univ.filter (fun p : Fin m × Fin m => sgn p = -1)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro p _; dsimp only [sgn]; split_ifs <;> norm_num
        rwa [hneg0] at h2
      rw [hVlaw]
      have hcard_le : 2 ^ 13 * (Finset.univ.filter (fun p : Fin m × Fin m => sgn p = 1)).card ≤
          2 ^ (s - 3) := by
        have hfilt : (Finset.univ.filter (fun p : Fin m × Fin m => sgn p = 1)).card ≤ 2 ^ (2 * L) := by
          calc (Finset.univ.filter (fun p : Fin m × Fin m => sgn p = 1)).card
              ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_filter_le _ _
            _ = m * m := by rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
            _ ≤ 2 ^ L * 2 ^ L := Nat.mul_le_mul hmL hmL
            _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
        calc 2 ^ 13 * (Finset.univ.filter (fun p : Fin m × Fin m => sgn p = 1)).card
            ≤ 2 ^ 13 * 2 ^ (2 * L) := Nat.mul_le_mul_left _ hfilt
          _ = 2 ^ (s - 3) := by rw [← pow_add]; congr 1; omega
      have hdim := symMask_diminishing_returns Q (s := s) (C := 2 ^ 13)
        (p := (Finset.univ.filter (fun p : Fin m × Fin m => sgn p = 1)).card) (q := 0)
        hs3 hcard_le (by omega)
      dsimp only at hdim
      have hprev_bds := symMask_entropy_bound ctx (s := s - 1) (by omega)
      dsimp only at hprev_bds
      have hsub_add : s - 1 + 1 = s := by omega
      have hstep_prev : shannonH N - shannonH (symMask Q (s - 1)) ≤ a_s * ctx.D := by
        have h1 := hprev_bds.2.2
        rw [hsub_add] at h1
        have hmono : shannonH (symMask Q (s - 1)) ≤ shannonH N := symMask_mono Q (by omega)
        have hdiv : (shannonH (symMask Q (s - 1)) - ctx.h) / (b * ctx.D) ≤
            (shannonH N - ctx.h) / (b * ctx.D) :=
          div_le_div_of_nonneg_right (by linarith only [hmono]) (le_of_lt hbDpos)
        have ha_mono : 1 + (shannonH (symMask Q (s - 1)) - ctx.h) / (b * ctx.D) ≤ a_s := by
          dsimp only [a_s]; linarith only [hdiv]
        have hmul := mul_le_mul_of_nonneg_right ha_mono (le_of_lt hDpos)
        linarith only [h1, hmul]
      have h213_pos : (0 : ℝ) < (2 ^ 13 : ℝ) := by positivity
      rw [le_div_iff₀ h213_pos]
      have hcast213 : ((2 ^ 13 : ℕ) : ℝ) = (2 ^ 13 : ℝ) := by norm_num
      rw [hcast213] at hdim
      linarith only [hdim, hstep_prev]
    have hcard_flt : (Finset.univ.filter (fun j : Fin (u * 128) => j.val < L)).card = L := by
      have himg : Finset.univ.filter (fun j : Fin (u * 128) => j.val < L) =
          Finset.univ.image (fun j : Fin L => (⟨j.val, lt_of_lt_of_le j.isLt hLu⟩ : Fin (u * 128))) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hlt; exact ⟨⟨j.val, hlt⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; exact i.isLt
      have hinj : Function.Injective (fun j : Fin L =>
          (⟨j.val, lt_of_lt_of_le j.isLt hLu⟩ : Fin (u * 128))) := fun _ _ h =>
        Fin.ext (by simpa using congrArg Fin.val h)
      rw [himg, Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ, Fintype.card_fin]
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin (u * 128) => j.val < L),
          (shannonH ((ΩQ.map (fun q => V q j)).convAdd N) - shannonH N)
        ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin (u * 128) => j.val < L),
          (a_s * ctx.D / (2 ^ 13 : ℝ)) := Finset.sum_le_sum hlow
      _ = (L : ℝ) * (a_s * ctx.D / (2 ^ 13 : ℝ)) := by
          rw [Finset.sum_const, hcard_flt, nsmul_eq_mul]
  -- Step 3: Block regrouping + Walsh-Hadamard telescoping on uhDyadicSum N (u * 128)
  have htele_bd : shannonH (uhDyadicSum N (u * 128)) ≤
      shannonH M₀ + (v : ℝ) * (shannonH (convPow M₀ (2 ^ 129)) - shannonH M₀) := by
    rw [uhDyadicSum_mul N 128 u]
    exact walsh_hadamard_telescoping (k := 128) (u := u) (by omega) hu M₀ hM₀_neg
  -- Step 4: Doubling bound on convPow M₀ (2^129) and dyadic-sum bound on a_M
  have hM₀_dbl : (shannonH (convPow M₀ (2 ^ 129)) - shannonH M₀) / (b * ctx.D) ≤
      ((1 + 1 / b) ^ 129 - 1) * a_M := by
    obtain ⟨c, j₀, hj₀, hM₀_lin⟩ := uhDyadicSum_symMask_eq_Q_linComb Q hs2 (by omega : 1 ≤ 128)
    have hpow := doubling_pow_of_Q_linComb ctx c j₀ hj₀ 129
    dsimp only at hpow
    rw [hM₀_lin] at hpow
    have hdiff : (shannonH (convPow M₀ (2 ^ 129)) - shannonH M₀) / (b * ctx.D) =
        (1 + (shannonH (convPow M₀ (2 ^ 129)) - ctx.h) / (b * ctx.D)) - a_M := by
      dsimp only [a_M]; ring
    linarith only [hpow, hdiff]
  have ha_M_le : a_M ≤ a_s * (1 + 3 * 127 / b) := by
    have hstep_conv : shannonH (N.convAdd N) - shannonH N ≤ a_s * ctx.D := by
      rwa [← symMask_succ Q hs2]
    have hdy := shannonH_uhDyadicSum_le N hNs_neg hstep_conv (K := 128) (by omega)
    have hsub : shannonH M₀ - ctx.h ≤ (shannonH N - ctx.h) + 3 * 127 * (a_s * ctx.D) := by
      have hcast127 : ((128 - 1 : ℕ) : ℝ) = 127 := by norm_num
      rw [hcast127] at hdy
      linarith only [hdy]
    have hdiv := div_le_div_of_nonneg_right hsub (le_of_lt hbDpos)
    have heq : 1 + ((shannonH N - ctx.h) + 3 * 127 * (a_s * ctx.D)) / (b * ctx.D) =
        a_s * (1 + 3 * 127 / b) := by
      dsimp only [a_s]; field_simp [ne_of_gt hbpos, ne_of_gt hDpos]; ring
    have ha_M_def : a_M = 1 + (shannonH M₀ - ctx.h) / (b * ctx.D) := rfl
    linarith only [hdiv, heq, ha_M_def]
  have ha_M_nn : 0 ≤ a_M := by
    have h1 : shannonH N ≤ shannonH M₀ := by
      have hsucc : M₀ = N.convAdd ((uhDyadicSum N 127).map (fun x => (2 : ℕ) • x)) :=
        uhDyadicSum_succ N 127
      rw [hsucc]; exact shannonH_le_convAdd_left _ _
    have hdiv : (shannonH N - ctx.h) / (b * ctx.D) ≤ (shannonH M₀ - ctx.h) / (b * ctx.D) :=
      div_le_div_of_nonneg_right (by linarith only [h1]) (le_of_lt hbDpos)
    have ha_s_def : a_s = 1 + (shannonH N - ctx.h) / (b * ctx.D) := rfl
    have ha_M_def : a_M = 1 + (shannonH M₀ - ctx.h) / (b * ctx.D) := rfl
    linarith only [ha_s_ge1, hdiv, ha_s_def, ha_M_def]
  -- Step 5: Master inequality in normalized form
  have hmaster : (shannonH (ΩQ.map ZQ) - ctx.h) / (b * ctx.D) ≤
      a_M * (1 + (v : ℝ) * ((1 + 1 / b) ^ 129 - 1)) +
        ((L : ℝ) / b) * a_s / (2 ^ 13 : ℝ) - 1 := by
    have hZ_raw : shannonH (ΩQ.map ZQ) - ctx.h ≤
        (shannonH M₀ - ctx.h) +
          (v : ℝ) * (shannonH (convPow M₀ (2 ^ 129)) - shannonH M₀) +
          (L : ℝ) * (a_s * ctx.D / (2 ^ 13 : ℝ)) := by
      have h1 : shannonH (ΩQ.map ZQ) ≤
          shannonH (uhDyadicSum N (u * 128)) + (L : ℝ) * (a_s * ctx.D / (2 ^ 13 : ℝ)) :=
        hmask.trans (add_le_add le_rfl hbit_cost)
      have h2 : shannonH (ΩQ.map ZQ) ≤
          shannonH M₀ + (v : ℝ) * (shannonH (convPow M₀ (2 ^ 129)) - shannonH M₀) +
            (L : ℝ) * (a_s * ctx.D / (2 ^ 13 : ℝ)) :=
        h1.trans (add_le_add htele_bd le_rfl)
      linarith only [h2]
    have hdiv := div_le_div_of_nonneg_right hZ_raw (le_of_lt hbDpos)
    have hrew1 : ((shannonH M₀ - ctx.h) +
          (v : ℝ) * (shannonH (convPow M₀ (2 ^ 129)) - shannonH M₀) +
          (L : ℝ) * (a_s * ctx.D / (2 ^ 13 : ℝ))) / (b * ctx.D) =
        (a_M - 1) + (v : ℝ) * ((shannonH (convPow M₀ (2 ^ 129)) - shannonH M₀) / (b * ctx.D)) +
          ((L : ℝ) / b) * a_s / (2 ^ 13 : ℝ) := by
      dsimp only [a_M]; field_simp [ne_of_gt hbpos, ne_of_gt hDpos]; ring
    have hv_nn : (0 : ℝ) ≤ (v : ℝ) := by positivity
    have hterm := mul_le_mul_of_nonneg_left hM₀_dbl hv_nn
    linarith only [hdiv, hrew1, hterm]
  -- Step 6: Pure numerical bound
  have hfinal_div : (shannonH (ΩQ.map ZQ) - ctx.h) / (b * ctx.D) ≤ (99 : ℝ) / 100 :=
    walsh_hadamard_numeric_bound hL hb hlarge hv_le ha_s_ge1 ha_s_le ha_M_nn ha_M_le hmaster
  have hmul := mul_le_mul_of_nonneg_right hfinal_div (le_of_lt hbDpos)
  rw [div_mul_cancel₀ _ (ne_of_gt hbDpos)] at hmul
  have hrhs : (99 : ℝ) / 100 * (b * ctx.D) = (99 : ℝ) / 100 * b * ctx.D := by ring
  linarith only [hmul, hrhs]

/-- Pure arithmetic contradiction hypothesis for `shear_polarization_large_step_contradiction`
    at `k = 2048`, `a = 99/100`, and `b ≥ 2^2060`. -/
theorem walsh_hadamard_polar_arith {b : ℝ} (hb : (2 : ℝ) ^ 2060 ≤ b) :
    A_coeff b 2048 * (1 - (99 : ℝ) / 100 - 4 * (((2 ^ 2048 : ℕ) : ℝ) + 1) / b) >
      4 + ((2 ^ (2048 + 1) - 1 : ℕ) : ℝ) * (4 / ((2 ^ 2048 : ℕ) : ℝ)) := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 2048 := by positivity
  have hP_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 2048 := one_le_pow₀ (by norm_num)
  have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hb1 : 1 < b := lt_of_lt_of_le (by
    calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ 2060 := pow_le_pow_right₀ (by norm_num) (by omega)) hb
  have hcastP : ((2 ^ 2048 : ℕ) : ℝ) = (2 : ℝ) ^ 2048 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have hcastSub : ((2 ^ (2048 + 1) - 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ 2048 - 1 := by
    have hgen : ∀ n : ℕ, ((2 ^ (n + 1) - 1 : ℕ) : ℝ) = 2 * (2 : ℝ) ^ n - 1 := fun n => by
      rw [Nat.cast_sub (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)),
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pow_succ']
    exact hgen 2048
  have hb_4096P : 4096 * (2 : ℝ) ^ 2048 ≤ b := by
    have h2 : (2 : ℝ) ^ 2060 = 4096 * (2 : ℝ) ^ 2048 := by
      have hadd : (2 : ℝ) ^ 2060 = (2 : ℝ) ^ 12 * (2 : ℝ) ^ 2048 := by rw [← pow_add]
      have h12 : (2 : ℝ) ^ 12 = 4096 := by norm_num
      rw [hadd, h12]
    exact h2 ▸ hb
  have hA_ge : (2047 : ℝ) ≤ A_coeff b 2048 := by
    have hAge := A_coeff_ge hb1 2048
    have hb_big : (2048 * 2047 : ℝ) ≤ 2 * b := by
      have h1 : (2048 * 2047 : ℝ) ≤ (2 : ℝ) ^ 22 := by norm_num
      have h2 : (2 : ℝ) ^ 22 ≤ (2 : ℝ) ^ 2060 := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (2048 * 2047 : ℝ) ≤ b := h1.trans (h2.trans hb)
      linarith only [h3, hb_pos]
    have hdiv : ((2048 * (2048 - 1) : ℕ) : ℝ) / (2 * b) ≤ 1 := by
      have hcast : ((2048 * (2048 - 1) : ℕ) : ℝ) = (2048 * 2047 : ℝ) := by norm_num
      rw [hcast, div_le_one (by positivity)]
      exact hb_big
    have hcast2 : ((2048 : ℕ) : ℝ) = 2048 := by norm_num
    rw [hcast2] at hAge
    linarith only [hAge, hdiv]
  rw [hcastP, hcastSub]
  generalize (2 : ℝ) ^ 2048 = P at hP_pos hP_ge1 hb_4096P ⊢
  -- RHS = 12 - 4/P < 12
  have hRHS : 4 + (2 * P - 1) * (4 / P) < 12 := by
    have heq : 4 + (2 * P - 1) * (4 / P) = 12 - 4 / P := by
      field_simp [ne_of_gt hP_pos]; ring
    have h4P : 0 < 4 / P := div_pos (by norm_num) hP_pos
    linarith only [heq, h4P]
  -- 4 * (P + 1) / b ≤ 8 * P / (4096 * P) = 1 / 512 < 2 / 1000
  have herr_le : 4 * (P + 1) / b ≤ 2 / 1000 := by
    have hnum : 4 * (P + 1) ≤ 8 * P := by linarith only [hP_ge1]
    have h1 : 4 * (P + 1) / b ≤ 8 * P / (4096 * P) := by
      calc 4 * (P + 1) / b ≤ 8 * P / b := div_le_div_of_nonneg_right hnum (le_of_lt hb_pos)
        _ ≤ 8 * P / (4096 * P) := div_le_div_of_nonneg_left (by positivity) (by positivity) hb_4096P
    have h2 : 8 * P / (4096 * P) = 1 / 512 := by
      field_simp [ne_of_gt hP_pos]; norm_num
    linarith only [h1, h2]
  have hmargin : (8 : ℝ) / 1000 ≤ 1 - (99 : ℝ) / 100 - 4 * (P + 1) / b := by
    linarith only [herr_le]
  have hLHS : 2047 * ((8 : ℝ) / 1000) ≤ A_coeff b 2048 * (1 - (99 : ℝ) / 100 - 4 * (P + 1) / b) :=
    mul_le_mul hA_ge hmargin (by norm_num) (by linarith only [hA_ge])
  linarith only [hLHS, hRHS]

end WalshHadamard

end PFRShear
