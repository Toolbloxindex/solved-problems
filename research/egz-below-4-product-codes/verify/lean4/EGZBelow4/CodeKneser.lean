module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Mirandola-Zemor Code Kneser Inequality (`eq:kneser`, Theorem 3 ingredient)

This file develops the theory of linear codes over a field `F` on a finite coordinate set `T`,
coordinatewise (Schur / star) products `codeProd V W`, iterated star powers `codePowPos V m`,
coordinate masking `maskVec B`, valid splittings `IsSplitting V P`, and splitting number
`splitNum V`, and gives a completely self-contained tensor-free proof of:

1. **Systematic basis lemma (`finrank_le_finrank_codePowPos`)**:
   `finrank F V <= finrank F (codePowPos V m)` for all `m >= 0`.
2. **Splitting persistence (`splitNum_le_splitNum_codeProd`)**:
   `splitNum V <= splitNum (codeProd V W)`.
3. **Mirandola-Zemor Code Kneser Inequality (`code_kneser`)**:
   For full-support linear codes `V, W <= (T -> F)`,
   `finrank F V + finrank F W <= finrank F (codeProd V W) + splitNum (codeProd V W)`.
4. **Iterated Code Kneser Inequality (`iterated_code_kneser`)**:
   For full-support `V <= (T -> F)` and every `m >= 0`,
   `(m + 1) * finrank F V <= finrank F (codePowPos V m) + m * splitNum (codePowPos V m)`.
-/

@[expose] public section

namespace EGZBelow4

section CodeBasics

variable {F T : Type*} [Field F]

/-- A linear code `V <= (T -> F)` has full support if no coordinate is identically zero on `V`. -/
def HasFullSupport (V : Submodule F (T → F)) : Prop :=
  ∀ i : T, ∃ v ∈ V, v i ≠ 0

/-- Coordinatewise (Schur / star) product `VW` of two linear codes `V, W <= (T -> F)`. -/
def codeProd (V W : Submodule F (T → F)) : Submodule F (T → F) :=
  Submodule.span F {f : T → F | ∃ v ∈ V, ∃ w ∈ W, f = v * w}

/-- Positive iterated star powers: `codePowPos V 0 = V`, `codePowPos V (m + 1) = codeProd (codePowPos V m) V`
(so `codePowPos V m = V^{*(m + 1)}`). -/
def codePowPos (V : Submodule F (T → F)) : ℕ → Submodule F (T → F)
  | 0 => V
  | m + 1 => codeProd (codePowPos V m) V

lemma mul_mem_codeProd {V W : Submodule F (T → F)} {v w : T → F} (hv : v ∈ V) (hw : w ∈ W) :
    v * w ∈ codeProd V W :=
  Submodule.subset_span ⟨v, hv, w, hw, rfl⟩

lemma codeProd_mono {V₁ V₂ W₁ W₂ : Submodule F (T → F)} (hV : V₁ ≤ V₂) (hW : W₁ ≤ W₂) :
    codeProd V₁ W₁ ≤ codeProd V₂ W₂ := by
  unfold codeProd
  refine Submodule.span_mono ?_
  rintro f ⟨v, hv, w, hw, rfl⟩
  exact ⟨v, hV hv, w, hW hw, rfl⟩

lemma hasFullSupport_codeProd {V W : Submodule F (T → F)}
    (hV : HasFullSupport V) (hW : HasFullSupport W) :
    HasFullSupport (codeProd V W) := by
  intro i
  rcases hV i with ⟨v, hv, hvi⟩
  rcases hW i with ⟨w, hw, hwi⟩
  exact ⟨v * w, mul_mem_codeProd hv hw, mul_ne_zero hvi hwi⟩

lemma hasFullSupport_codePowPos {V : Submodule F (T → F)} (hV : HasFullSupport V) (m : ℕ) :
    HasFullSupport (codePowPos V m) := by
  induction m with
  | zero => exact hV
  | succ m ih => exact hasFullSupport_codeProd ih hV

lemma pow_succ_mem_codePowPos {V : Submodule F (T → F)} {v : T → F} (hv : v ∈ V) (m : ℕ) :
    v ^ (m + 1) ∈ codePowPos V m := by
  induction m with
  | zero => simpa [codePowPos] using hv
  | succ m ih =>
    rw [pow_succ]
    exact mul_mem_codeProd ih hv

/-- Coordinate masking of a vector `v : T -> F` onto a subset `B : Finset T`. -/
def maskVec [DecidableEq T] (B : Finset T) (v : T → F) : T → F :=
  fun i => if i ∈ B then v i else 0

lemma maskVec_apply [DecidableEq T] (B : Finset T) (v : T → F) (i : T) :
    maskVec B v i = if i ∈ B then v i else 0 := rfl

lemma maskVec_add [DecidableEq T] (B : Finset T) (u v : T → F) :
    maskVec B (u + v) = maskVec B u + maskVec B v := by
  ext i
  simp only [maskVec, Pi.add_apply]
  split_ifs <;> simp

lemma maskVec_smul [DecidableEq T] (B : Finset T) (c : F) (v : T → F) :
    maskVec B (c • v) = c • maskVec B v := by
  ext i
  simp only [maskVec, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

lemma maskVec_zero [DecidableEq T] (B : Finset T) : maskVec B (0 : T → F) = 0 := by
  ext i; simp [maskVec]

lemma maskVec_mul_left [DecidableEq T] (B : Finset T) (u v : T → F) :
    maskVec B (u * v) = maskVec B u * v := by
  ext i
  simp only [maskVec, Pi.mul_apply]
  split_ifs <;> simp

variable [Fintype T] [DecidableEq T]

lemma maskVec_univ (v : T → F) : maskVec (Finset.univ : Finset T) v = v := by
  ext i; simp [maskVec]

/-- A partition `P : Finset (Finset T)` of `T` into nonempty pairwise-disjoint parts is a
valid splitting of `V` if masking onto every part `B ∈ P` preserves `V`. -/
def IsSplitting (V : Submodule F (T → F)) (P : Finset (Finset T)) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (P : Set (Finset T)).PairwiseDisjoint id ∧
  P.biUnion id = Finset.univ ∧
  (∀ B ∈ P, ∀ v ∈ V, maskVec B v ∈ V)

/-- The splitting number `h(V)` of a code `V <= (T -> F)`: the maximum number of parts
in any valid splitting of `V`. -/
noncomputable def splitNum (V : Submodule F (T → F)) : ℕ := by
  classical
  exact (Finset.univ.filter (IsSplitting V)).sup Finset.card

lemma card_le_splitNum {V : Submodule F (T → F)} {P : Finset (Finset T)} (hP : IsSplitting V P) :
    P.card ≤ splitNum V := by
  classical
  unfold splitNum
  exact Finset.le_sup (f := Finset.card) (by simp [hP])

lemma isSplitting_singleton (V : Submodule F (T → F)) [Nonempty T] :
    IsSplitting V ({Finset.univ} : Finset (Finset T)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    rw [Finset.mem_singleton.mp hB]
    exact Finset.univ_nonempty
  · simp
  · simp
  · intro B hB v hv
    rw [Finset.mem_singleton.mp hB, maskVec_univ]
    exact hv

lemma exists_splitting_eq_splitNum (V : Submodule F (T → F)) [Nonempty T] :
    ∃ P : Finset (Finset T), IsSplitting V P ∧ P.card = splitNum V := by
  classical
  have hne : (Finset.univ.filter (IsSplitting V)).Nonempty :=
    ⟨{Finset.univ}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isSplitting_singleton V⟩⟩
  rcases Finset.exists_mem_eq_sup _ hne Finset.card with ⟨P, hPmem, hPsup⟩
  exact ⟨P, (Finset.mem_filter.mp hPmem).2, hPsup.symm⟩

/-- Splitting persistence: any valid splitting of `V` is also a valid splitting of `codeProd V W`. -/
lemma isSplitting_codeProd_of_left {V W : Submodule F (T → F)} {P : Finset (Finset T)}
    (hP : IsSplitting V P) : IsSplitting (codeProd V W) P := by
  refine ⟨hP.1, hP.2.1, hP.2.2.1, ?_⟩
  intro B hB x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨v, hv, w, hw, rfl⟩
    rw [maskVec_mul_left]
    exact mul_mem_codeProd (hP.2.2.2 B hB v hv) hw
  · rw [maskVec_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [maskVec_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [maskVec_smul]; exact Submodule.smul_mem _ c ha

lemma splitNum_le_splitNum_codeProd (V W : Submodule F (T → F)) :
    splitNum V ≤ splitNum (codeProd V W) := by
  classical
  unfold splitNum
  refine Finset.sup_mono ?_
  intro P hP
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
  exact isSplitting_codeProd_of_left hP

lemma splitNum_codePowPos_mono (V : Submodule F (T → F)) {i j : ℕ} (hij : i ≤ j) :
    splitNum (codePowPos V i) ≤ splitNum (codePowPos V j) := by
  induction hij with
  | refl => exact le_rfl
  | @step k _ ih => exact ih.trans (splitNum_le_splitNum_codeProd _ V)

/-- For a full-support code `V`, any splitting has at most `finrank F V` parts. -/
lemma card_le_finrank_of_isSplitting {V : Submodule F (T → F)} (hV : HasFullSupport V)
    {P : Finset (Finset T)} (hP : IsSplitting V P) :
    P.card ≤ Module.finrank F V := by
  have hex : ∀ B : P, ∃ i ∈ B.1, ∃ v ∈ V, v i ≠ 0 := fun B => by
    rcases hP.1 B.1 B.2 with ⟨i, hi⟩
    rcases hV i with ⟨v, hv, hvi⟩
    exact ⟨i, hi, v, hv, hvi⟩
  let pt : P → T := fun B => Classical.choose (hex B)
  have hpt_mem : ∀ B : P, pt B ∈ B.1 := fun B => (Classical.choose_spec (hex B)).1
  let raw : P → (T → F) := fun B => Classical.choose (Classical.choose_spec (hex B)).2
  have hraw_mem : ∀ B : P, raw B ∈ V := fun B => (Classical.choose_spec (Classical.choose_spec (hex B)).2).1
  have hraw_ne : ∀ B : P, raw B (pt B) ≠ 0 := fun B => (Classical.choose_spec (Classical.choose_spec (hex B)).2).2
  let vec : P → V := fun B => ⟨maskVec B.1 (raw B), hP.2.2.2 B.1 B.2 (raw B) (hraw_mem B)⟩
  have hli : LinearIndependent F vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc B₀
    have heval : (∑ B : P, c B • (vec B).1) (pt B₀) = 0 := by
      have h0 : (∑ B : P, c B • vec B).1 = 0 := congrArg Subtype.val hc
      have hsum : (∑ B : P, c B • vec B).1 = ∑ B : P, c B • (vec B).1 := by
        simp
      rw [hsum] at h0
      exact congrFun h0 (pt B₀)
    rw [Finset.sum_apply, Finset.sum_eq_single B₀] at heval
    · simp only [Pi.smul_apply, smul_eq_mul, vec, maskVec, ite_eq_left (hpt_mem B₀)] at heval
      exact (mul_eq_zero.mp heval).resolve_right (hraw_ne B₀)
    · intro B _ hBne
      have hdisj : Disjoint B.1 B₀.1 := hP.2.1 B.2 B₀.2 (fun h => hBne (Subtype.ext h))
      have hnot : pt B₀ ∉ B.1 := Finset.disjoint_right.mp hdisj (hpt_mem B₀)
      simp [vec, maskVec, hnot]
    · intro h; exact (h (Finset.mem_univ B₀)).elim
  have hle := LinearIndependent.fintype_card_le_finrank hli
  simpa using hle

lemma splitNum_le_finrank {V : Submodule F (T → F)} (hV : HasFullSupport V) :
    splitNum V ≤ Module.finrank F V := by
  classical
  unfold splitNum
  refine Finset.sup_le fun P hP => ?_
  exact card_le_finrank_of_isSplitting hV (Finset.mem_filter.mp hP).2

/-- Helper: every finite family `f : ι -> E` in a vector space over a field `F` contains a
basis subset `I : Finset ι` whose images are linearly independent and span `Set.range f`. -/
lemma exists_basis_finset {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module F E] (f : ι → E) :
    ∃ I : Finset ι,
      LinearIndependent F (fun i : I => f i.1) ∧
      ∀ x : ι, f x ∈ Submodule.span F (Set.range fun i : I => f i.1) := by
  suffices h : ∀ s : Finset ι,
      ∃ I : Finset ι, I ⊆ s ∧
        LinearIndependent F (fun i : I => f i.1) ∧
        ∀ x ∈ s, f x ∈ Submodule.span F (Set.range fun i : I => f i.1) by
    rcases h Finset.univ with ⟨I, _, hli, hsp⟩
    exact ⟨I, hli, fun x => hsp x (Finset.mem_univ x)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨∅, Finset.Subset.refl _, ?_, fun x hx => (Finset.notMem_empty x hx).elim⟩
    rw [Fintype.linearIndependent_iff]
    intro g _ i; exact (Finset.notMem_empty i.1 i.2).elim
  | insert a s ha ih =>
    rcases ih with ⟨I, hIs, hli, hsp⟩
    by_cases hmem : f a ∈ Submodule.span F (Set.range fun i : I => f i.1)
    · refine ⟨I, hIs.trans (Finset.subset_insert a s), hli, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact hmem
      · exact hsp x hxs
    · have ha_notI : a ∉ I := fun h => ha (hIs h)
      let Ia : Finset ι := insert a I
      refine ⟨Ia, Finset.insert_subset_insert a hIs, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsplit : ∑ i : Ia, g i • f i.1 =
            g ⟨a, Finset.mem_insert_self a I⟩ • f a +
              ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • f i.1 := by
          let gExt : ι → F := fun x => if hx : x ∈ Ia then g ⟨x, hx⟩ else 0
          have hL : ∑ i : Ia, g i • f i.1 = ∑ i ∈ Ia, gExt i • f i := by
            rw [← Finset.sum_coe_sort Ia (fun x => gExt x • f x)]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [gExt, i.2]
          have hR : ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • f i.1 = ∑ i ∈ I, gExt i • f i := by
            rw [← Finset.sum_coe_sort I (fun x => gExt x • f x)]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hiIa : i.1 ∈ Ia := Finset.mem_insert_of_mem i.2
            simp [gExt, hiIa]
          have ha_val : gExt a = g ⟨a, Finset.mem_insert_self a I⟩ := by
            have haIa : a ∈ Ia := Finset.mem_insert_self a I
            simp [gExt, haIa]
          rw [hL, hR, ← ha_val, show Ia = insert a I from rfl, Finset.sum_insert ha_notI]
        rw [hsplit] at hg
        have hga : g ⟨a, Finset.mem_insert_self a I⟩ = 0 := by
          by_contra hne
          have hfa : f a = -(g ⟨a, Finset.mem_insert_self a I⟩)⁻¹ •
              ∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • f i.1 := by
            have h1 : g ⟨a, Finset.mem_insert_self a I⟩ • f a =
                -(∑ i : I, g ⟨i.1, Finset.mem_insert_of_mem i.2⟩ • f i.1) :=
              eq_neg_of_add_eq_zero_left hg
            rw [← inv_smul_smul₀ hne (f a), h1, smul_neg, neg_smul]
          apply hmem
          rw [hfa]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        rw [hga, zero_smul, zero_add] at hg
        have hrest := Fintype.linearIndependent_iff.mp hli
          (fun i : I => g ⟨i.1, Finset.mem_insert_of_mem i.2⟩) hg
        intro i
        rcases Finset.mem_insert.mp i.2 with hia | hiI
        · have : i = ⟨a, Finset.mem_insert_self a I⟩ := Subtype.ext hia
          rw [this]; exact hga
        · exact hrest ⟨i.1, hiI⟩
      · intro x hx
        have hmono : Submodule.span F (Set.range fun i : I => f i.1) ≤
            Submodule.span F (Set.range fun i : Ia => f i.1) := by
          refine Submodule.span_mono ?_
          rintro _ ⟨i, rfl⟩
          exact ⟨⟨i.1, Finset.mem_insert_of_mem i.2⟩, rfl⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact Submodule.subset_span ⟨⟨x, Finset.mem_insert_self x I⟩, rfl⟩
        · exact hmono (hsp x hxs)

/-- Coordinate evaluation functional `v |-> v i` in `Dual F V`. -/
def evalDual (V : Submodule F (T → F)) (i : T) : Module.Dual F V where
  toFun v := v.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma span_evalDual_eq_top (V : Submodule F (T → F)) :
    Submodule.span F (Set.range (evalDual V)) = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  rcases Submodule.exists_isCompl V with ⟨V', hV'⟩
  let r : (T → F) →ₗ[F] V := V.projectionOnto V' hV'
  have hr_id : ∀ v : V, r v.1 = v := fun v => Submodule.projectionOnto_apply_left hV' v
  let ψ : Module.Dual F (T → F) := φ.comp r
  have hφ_eq : φ = ∑ i : T, ψ (Pi.single i 1) • evalDual V i := by
    ext v
    have hv_decomp : v.1 = ∑ i : T, v.1 i • (Pi.single i (1 : F) : T → F) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have h1 : φ v = ψ v.1 := by simp [ψ, hr_id]
    rw [h1, hv_decomp, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [evalDual, mul_comm]
  rw [hφ_eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- **Systematic basis lemma**: For any linear code `V <= (T -> F)`, there exists a subset
`J : Finset T` of size `finrank F V` and vectors `v : J -> V` such that `v j j' = delta_{j, j'}`. -/
lemma exists_systematic_basis (V : Submodule F (T → F)) :
    ∃ (J : Finset T) (v : J → V),
      J.card = Module.finrank F V ∧
      ∀ j j' : J, (v j).1 j'.1 = if j' = j then 1 else 0 := by
  rcases exists_basis_finset (F := F) (evalDual V) with ⟨J, hli, hsp⟩
  have hspan_top : Submodule.span F (Set.range fun j : J => evalDual V j.1) = ⊤ := by
    rw [eq_top_iff, ← span_evalDual_eq_top V, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hsp i
  let bJ : Module.Basis J F (Module.Dual F V) := Module.Basis.mk hli hspan_top.ge
  have hJcard : J.card = Module.finrank F V := by
    have h1 : Fintype.card J = Module.finrank F (Module.Dual F V) :=
      (Module.finrank_eq_card_basis bJ).symm
    rw [Fintype.card_coe, Subspace.dual_finrank_eq] at h1
    exact h1
  let e := Module.evalEquiv F V
  let v : J → V := fun j => e.symm (bJ.coord j)
  refine ⟨J, v, hJcard, fun j j' => ?_⟩
  have h1 : (v j).1 j'.1 = (e (v j)) (evalDual V j'.1) := rfl
  rw [h1, LinearEquiv.apply_symm_apply]
  have hb : evalDual V j'.1 = bJ j' := by simp [bJ]
  rw [hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

/-- Dimension monotonicity for star powers: `finrank F V <= finrank F (codePowPos V m)`. -/
theorem finrank_le_finrank_codePowPos (V : Submodule F (T → F)) (m : ℕ) :
    Module.finrank F V ≤ Module.finrank F (codePowPos V m) := by
  rcases exists_systematic_basis V with ⟨J, v, hJcard, hv⟩
  let u : J → codePowPos V m := fun j => ⟨(v j).1 ^ (m + 1), pow_succ_mem_codePowPos (v j).2 m⟩
  have hli : LinearIndependent F u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    have heval : (∑ j : J, c j • (u j).1) j₀.1 = 0 := by
      have h0 : (∑ j : J, c j • u j).1 = 0 := congrArg Subtype.val hc
      have hsum : (∑ j : J, c j • u j).1 = ∑ j : J, c j • (u j).1 := by
        simp
      rw [hsum] at h0
      exact congrFun h0 j₀.1
    rw [Finset.sum_apply, Finset.sum_eq_single j₀] at heval
    · simp only [Pi.smul_apply, smul_eq_mul, u, Pi.pow_apply, hv j₀ j₀, ↓reduceIte,
        one_pow, mul_one] at heval
      exact heval
    · intro j _ hjne
      simp only [Pi.smul_apply, smul_eq_mul, u, Pi.pow_apply, hv j j₀,
        ite_eq_right (Ne.symm hjne), zero_pow (Nat.succ_ne_zero m), mul_zero]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  have hle := LinearIndependent.fintype_card_le_finrank hli
  rw [Fintype.card_coe, hJcard] at hle
  exact hle

end CodeBasics

section CodeKneser

variable {F T : Type*} [Field F] [Fintype T] [DecidableEq T]

/-- Helper linear-algebra inequality 1:
`finrank (range L) <= finrank (M.map L) + (finrank D - finrank M)`. -/
lemma finrank_range_le_map_add_codim {D E : Type*}
    [AddCommGroup D] [Module F D] [Module.Finite F D]
    [AddCommGroup E] [Module F E] [Module.Finite F E]
    (L : D →ₗ[F] E) (M : Submodule F D) :
    Module.finrank F (LinearMap.range L) ≤
      Module.finrank F (M.map L) + (Module.finrank F D - Module.finrank F M) := by
  rcases Submodule.exists_isCompl M with ⟨M', hMM'⟩
  have hcodim : Module.finrank F M' = Module.finrank F D - Module.finrank F M := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq M M'
    rw [hMM'.sup_eq_top, hMM'.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hadd
    omega
  have hrange : LinearMap.range L = M.map L ⊔ M'.map L := by
    rw [← Submodule.map_sup, hMM'.sup_eq_top, Submodule.map_top]
  have hsup : Module.finrank F ↥(M.map L ⊔ M'.map L) ≤
      Module.finrank F (M.map L) + Module.finrank F (M'.map L) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq (M.map L) (M'.map L)
    omega
  have hM' : Module.finrank F (M'.map L) ≤ Module.finrank F M' := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (L.domRestrict M')
    have h2 : LinearMap.range (L.domRestrict M') = M'.map L := by
      ext y
      simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists]
      exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
    rw [h2] at h1
    omega
  rw [hrange]
  omega

/-- Helper linear-algebra inequality 2:
`finrank N <= finrank (N.map phi) + finrank (ker phi)`. -/
lemma finrank_le_map_add_ker {E G : Type*}
    [AddCommGroup E] [Module F E] [Module.Finite F E]
    [AddCommGroup G] [Module F G] [Module.Finite F G]
    (φ : E →ₗ[F] G) (N : Submodule F E) :
    Module.finrank F N ≤ Module.finrank F (N.map φ) + Module.finrank F (LinearMap.ker φ) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict N)
  have hrange : LinearMap.range (φ.domRestrict N) = N.map φ := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, Subtype.exists]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h⟩⟩
  have hker : Module.finrank F (LinearMap.ker (φ.domRestrict N)) ≤ Module.finrank F (LinearMap.ker φ) := by
    let f : LinearMap.ker (φ.domRestrict N) →ₗ[F] LinearMap.ker φ :=
      { toFun := fun x => ⟨x.1.1, LinearMap.mem_ker.mp x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hfinj : Function.Injective f := fun a b h =>
      Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    exact LinearMap.finrank_le_finrank_of_injective hfinj
  rw [hrange] at h1
  omega

/-- Helper: `finrank (⨆ B ∈ s, f B) ≤ ∑ B ∈ s, finrank (f B)` for a finite family of submodules. -/
lemma finrank_biSup_le_sum {ι E : Type*} [DecidableEq ι]
    [AddCommGroup E] [Module F E] [Module.Finite F E]
    (s : Finset ι) (f : ι → Submodule F E) :
    Module.finrank F ↥(⨆ i ∈ s, f i) ≤ ∑ i ∈ s, Module.finrank F (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ i ∈ insert a s, f i) = f a ⊔ ⨆ i ∈ s, f i := by
      simp [iSup_or, iSup_sup_eq]
    rw [hsup]
    have hle : Module.finrank F ↥(f a ⊔ ⨆ i ∈ s, f i) ≤
        Module.finrank F (f a) + Module.finrank F ↥(⨆ i ∈ s, f i) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ s, f i)
      omega
    omega

/-- Canonical injective embedding `Dual F (codeProd V W) ->ₗ[F] (V ->ₗ[F] Dual F W)`. -/
def codeProdDualEmbed (V W : Submodule F (T → F)) :
    Module.Dual F (codeProd V W) →ₗ[F] (V →ₗ[F] Module.Dual F W) where
  toFun φ :=
    { toFun := fun v =>
        { toFun := fun x => φ ⟨v.1 * x.1, mul_mem_codeProd v.2 x.2⟩
          map_add' := fun x₁ x₂ => by
            have h : (⟨v.1 * (x₁.1 + x₂.1), mul_mem_codeProd v.2 (Submodule.add_mem _ x₁.2 x₂.2)⟩ : codeProd V W) =
                ⟨v.1 * x₁.1, mul_mem_codeProd v.2 x₁.2⟩ + ⟨v.1 * x₂.1, mul_mem_codeProd v.2 x₂.2⟩ := by
              ext i; simp [mul_add]
            change φ ⟨v.1 * (x₁.1 + x₂.1), _⟩ = _
            rw [h, map_add]
          map_smul' := fun c x => by
            have h : (⟨v.1 * (c • x.1), mul_mem_codeProd v.2 (Submodule.smul_mem _ c x.2)⟩ : codeProd V W) =
                c • ⟨v.1 * x.1, mul_mem_codeProd v.2 x.2⟩ := by
              ext i; simp; ring
            change φ ⟨v.1 * (c • x.1), _⟩ = _
            rw [h, map_smul]; rfl }
      map_add' := fun v₁ v₂ => by
        ext x
        have h : (⟨(v₁.1 + v₂.1) * x.1, mul_mem_codeProd (Submodule.add_mem _ v₁.2 v₂.2) x.2⟩ : codeProd V W) =
            ⟨v₁.1 * x.1, mul_mem_codeProd v₁.2 x.2⟩ + ⟨v₂.1 * x.1, mul_mem_codeProd v₂.2 x.2⟩ := by
          ext i; simp [add_mul]
        change φ ⟨(v₁.1 + v₂.1) * x.1, _⟩ = _
        rw [h, map_add]; rfl
      map_smul' := fun c v => by
        ext x
        have h : (⟨(c • v.1) * x.1, mul_mem_codeProd (Submodule.smul_mem _ c v.2) x.2⟩ : codeProd V W) =
            c • ⟨v.1 * x.1, mul_mem_codeProd v.2 x.2⟩ := by
          ext i; simp; ring
        change φ ⟨(c • v.1) * x.1, _⟩ = _
        rw [h, map_smul]; rfl }
  map_add' _ _ := by ext v x; rfl
  map_smul' _ _ := by ext v x; rfl

omit [Fintype T] [DecidableEq T] in
lemma codeProdDualEmbed_ker_eq_bot (V W : Submodule F (T → F)) :
    LinearMap.ker (codeProdDualEmbed V W) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro φ hφ
  ext y
  have hy : y.1 ∈ codeProd V W := y.2
  have h0 : ∀ a ∈ codeProd V W, ∀ ha : a ∈ codeProd V W, φ ⟨a, ha⟩ = 0 := by
    intro a ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨v, hv, x, hx, rfl⟩ _
      exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp hφ) ⟨v, hv⟩) ⟨x, hx⟩
    · intro _; exact map_zero φ
    · intro a b ha' hb' iha ihb hmem
      have hadd : (⟨a + b, hmem⟩ : codeProd V W) = ⟨a, ha'⟩ + ⟨b, hb'⟩ := rfl
      rw [hadd, map_add, iha ha', ihb hb', add_zero]
    · intro c a ha' iha hmem
      have hsm : (⟨c • a, hmem⟩ : codeProd V W) = c • ⟨a, ha'⟩ := rfl
      rw [hsm, map_smul, iha ha', smul_zero]
  exact h0 y.1 hy y.2

lemma finrank_span_singleton_le_one {E : Type*} [AddCommGroup E] [Module F E]
    (v : E) : Module.finrank F (Submodule.span F ({v} : Set E)) ≤ 1 := by
  by_cases hv : v = 0
  · subst hv
    rw [Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le 1
  · rw [finrank_span_singleton hv]

/-- Abstract block-diagonal merge rank invariant for Mirandola-Zemor's Code Kneser proof:
isolating `MU` and `MW` as abstract finite-dimensional vector spaces avoids dependent-Pi
instance diamonds on `Submodule F (Module.Dual F V)`. -/
lemma code_kneser_merge_rank_inv
    {MU MW : Type*}
    [AddCommGroup MU] [Module F MU] [Module.Finite F MU]
    [AddCommGroup MW] [Module F MW] [Module.Finite F MW]
    (u : T → MU) (w : T → MW) (c : T → F) (Si : Finset T)
    (P_touch : Finset (Finset T))
    (hdisj : (P_touch : Set (Finset T)).PairwiseDisjoint id)
    (hS_sub : Si ⊆ P_touch.biUnion id)
    (hblock_nz : ∀ B ∈ P_touch, ∃ α : Module.Dual F MU,
      ∑ j ∈ B ∩ Si, (c j * α (u j)) • w j ≠ 0)
    (htot_rank1 : ∃ w₀ ∈ Submodule.span F (w '' ((P_touch.biUnion id : Finset T) : Set T)),
      ∀ α : Module.Dual F MU, ∃ r : F,
        ∑ j ∈ Si, (c j * α (u j)) • w j = r • w₀)
    (hinv : ∀ B ∈ P_touch,
      Module.finrank F (Submodule.span F (u '' (B : Set T))) +
      Module.finrank F (Submodule.span F (w '' (B : Set T))) ≤ B.card + 1) :
    Module.finrank F (Submodule.span F (u '' ((P_touch.biUnion id : Finset T) : Set T))) +
    Module.finrank F (Submodule.span F (w '' ((P_touch.biUnion id : Finset T) : Set T))) ≤
      (P_touch.biUnion id).card + 1 := by
  classical
  set B_new : Finset T := P_touch.biUnion id
  let UB : Finset T → Submodule F MU := fun B => Submodule.span F (u '' (B : Set T))
  let WB : Finset T → Submodule F MW := fun B => Submodule.span F (w '' (B : Set T))
  have hBnew_card : B_new.card = ∑ B ∈ P_touch, B.card :=
    Finset.card_biUnion fun B₁ h1 B₂ h2 hne => hdisj h1 h2 hne
  have hUB_le : ∀ B : P_touch, UB B.1 ≤ UB B_new := fun B =>
    Submodule.span_mono (Set.image_mono (Finset.subset_biUnion_of_mem id B.2))
  have hWB_le : ∀ B : P_touch, WB B.1 ≤ WB B_new := fun B =>
    Submodule.span_mono (Set.image_mono (Finset.subset_biUnion_of_mem id B.2))
  -- Summation maps `φU` and `φW`.
  let φU : (∀ B : P_touch, UB B.1) →ₗ[F] UB B_new :=
    { toFun := fun f => ⟨∑ B : P_touch, (f B).1,
        Submodule.sum_mem _ fun B _ => hUB_le B (f B).2⟩
      map_add' := fun f g => by apply Subtype.ext; simp [Finset.sum_add_distrib]
      map_smul' := fun r f => by apply Subtype.ext; simp [Finset.smul_sum] }
  let φW : (∀ B : P_touch, WB B.1) →ₗ[F] WB B_new :=
    { toFun := fun f => ⟨∑ B : P_touch, (f B).1,
        Submodule.sum_mem _ fun B _ => hWB_le B (f B).2⟩
      map_add' := fun f g => by apply Subtype.ext; simp [Finset.sum_add_distrib]
      map_smul' := fun r f => by apply Subtype.ext; simp [Finset.smul_sum] }
  have hφU_surj : Function.Surjective φU := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro x _
    have hmem_range : ∀ y ∈ UB B_new, ∀ hy : y ∈ UB B_new, ⟨y, hy⟩ ∈ LinearMap.range φU := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, hj, rfl⟩ _
        rcases Finset.mem_biUnion.mp hj with ⟨B, hBPt, hjB⟩
        refine ⟨fun B' => if hEq : B' = ⟨B, hBPt⟩ then
            ⟨u j, hEq ▸ Submodule.subset_span ⟨j, hjB, rfl⟩⟩ else 0, ?_⟩
        apply Subtype.ext
        change ∑ B' : P_touch, _ = u j
        rw [Finset.sum_eq_single ⟨B, hBPt⟩]
        · simp
        · intro B' _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro _; exact ⟨0, map_zero φU⟩
      · intro a b ha hb iha ihb _
        rcases iha ha with ⟨fa, hfa⟩
        rcases ihb hb with ⟨fb, hfb⟩
        refine ⟨fa + fb, ?_⟩
        rw [map_add, hfa, hfb]; rfl
      · intro r a ha iha _
        rcases iha ha with ⟨fa, hfa⟩
        refine ⟨r • fa, ?_⟩
        rw [map_smul, hfa]; rfl
    exact hmem_range x.1 x.2 x.2
  have hφW_surj : Function.Surjective φW := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro x _
    have hmem_range : ∀ y ∈ WB B_new, ∀ hy : y ∈ WB B_new, ⟨y, hy⟩ ∈ LinearMap.range φW := by
      intro y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, hj, rfl⟩ _
        rcases Finset.mem_biUnion.mp hj with ⟨B, hBPt, hjB⟩
        refine ⟨fun B' => if hEq : B' = ⟨B, hBPt⟩ then
            ⟨w j, hEq ▸ Submodule.subset_span ⟨j, hjB, rfl⟩⟩ else 0, ?_⟩
        apply Subtype.ext
        change ∑ B' : P_touch, _ = w j
        rw [Finset.sum_eq_single ⟨B, hBPt⟩]
        · simp
        · intro B' _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro _; exact ⟨0, map_zero φW⟩
      · intro a b ha hb iha ihb _
        rcases iha ha with ⟨fa, hfa⟩
        rcases ihb hb with ⟨fb, hfb⟩
        refine ⟨fa + fb, ?_⟩
        rw [map_add, hfa, hfb]; rfl
      · intro r a ha iha _
        rcases iha ha with ⟨fa, hfa⟩
        refine ⟨r • fa, ?_⟩
        rw [map_smul, hfa]; rfl
    exact hmem_range x.1 x.2 x.2
  have hrank_U : Module.finrank F (UB B_new) + Module.finrank F (LinearMap.ker φU) =
      ∑ B ∈ P_touch, Module.finrank F (UB B) := by
    have h := LinearMap.finrank_range_add_finrank_ker φU
    rw [LinearMap.range_eq_top.mpr hφU_surj, finrank_top, Module.finrank_pi_fintype,
      Finset.sum_coe_sort P_touch (fun B => Module.finrank F (UB B))] at h
    exact h
  have hrank_W : Module.finrank F (WB B_new) + Module.finrank F (LinearMap.ker φW) =
      ∑ B ∈ P_touch, Module.finrank F (WB B) := by
    have h := LinearMap.finrank_range_add_finrank_ker φW
    rw [LinearMap.range_eq_top.mpr hφW_surj, finrank_top, Module.finrank_pi_fintype,
      Finset.sum_coe_sort P_touch (fun B => Module.finrank F (WB B))] at h
    exact h
  -- Injective restriction map `ιU : Dual F (UB B_new) -> ∀ B : P_touch, Dual F (UB B)`.
  let ιU : Module.Dual F (UB B_new) →ₗ[F] (∀ B : P_touch, Module.Dual F (UB B.1)) :=
    { toFun := fun α B =>
        { toFun := fun x => α ⟨x.1, hUB_le B x.2⟩
          map_add' := fun x₁ x₂ => by
            change α (⟨x₁.1, hUB_le B x₁.2⟩ + ⟨x₂.1, hUB_le B x₂.2⟩) = _
            exact map_add α _ _
          map_smul' := fun r x => by
            change α (r • ⟨x.1, hUB_le B x.2⟩) = r • α ⟨x.1, hUB_le B x.2⟩
            exact map_smul α r _ }
      map_add' := fun _ _ => by ext B x; rfl
      map_smul' := fun _ _ => by ext B x; rfl }
  have hιU_inj : Function.Injective ιU := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro α hα
    ext x
    rcases hφU_surj x with ⟨f, hf⟩
    rw [← hf]
    have hsum : φU f = ∑ B : P_touch, (⟨(f B).1, hUB_le B (f B).2⟩ : UB B_new) := by
      apply Subtype.ext; simp [φU]
    rw [hsum, map_sum]
    refine Finset.sum_eq_zero fun B _ => ?_
    have h0 := congrFun (LinearMap.mem_ker.mp hα) B
    exact LinearMap.congr_fun h0 (f B)
  -- Block-diagonal map `L : (∀ B : P_touch, Dual F (UB B)) -> (∀ B : P_touch, WB B)`.
  let L : (∀ B : P_touch, Module.Dual F (UB B.1)) →ₗ[F] (∀ B : P_touch, WB B.1) :=
    { toFun := fun β B =>
        ⟨∑ j ∈ (B.1 ∩ Si).attach,
          (c j.1 * β B ⟨u j.1, Submodule.subset_span ⟨j.1, (Finset.mem_inter.mp j.2).1, rfl⟩⟩) •
            w j.1, by
          refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
          exact Submodule.subset_span ⟨j.1, (Finset.mem_inter.mp j.2).1, rfl⟩⟩
      map_add' := fun β₁ β₂ => by
        funext B
        apply Subtype.ext
        change (∑ j ∈ (B.1 ∩ Si).attach, _) =
          (∑ j ∈ (B.1 ∩ Si).attach, _) + (∑ j ∈ (B.1 ∩ Si).attach, _)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_add, add_smul]
      map_smul' := fun r β => by
        funext B
        apply Subtype.ext
        change (∑ j ∈ (B.1 ∩ Si).attach, _) = r • (∑ j ∈ (B.1 ∩ Si).attach, _)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [mul_left_comm, smul_smul] }
  -- Step 1: `P_touch.card ≤ finrank (range L)`.
  have hL_rank : P_touch.card ≤ Module.finrank F (LinearMap.range L) := by
    have hblock_ex : ∀ B : P_touch, ∃ βB : Module.Dual F (UB B.1),
        (L (fun B' => if h : B' = B then h ▸ βB else 0)) B ≠ 0 := by
      intro B
      rcases hblock_nz B.1 B.2 with ⟨α, hα⟩
      let βB : Module.Dual F (UB B.1) :=
        { toFun := fun x => α x.1
          map_add' := fun x₁ x₂ => map_add α x₁.1 x₂.1
          map_smul' := fun r x => map_smul α r x.1 }
      refine ⟨βB, fun h0 => hα ?_⟩
      have h1 : ((L (fun B' => if h : B' = B then h ▸ βB else 0)) B).1 = 0 :=
        congrArg Subtype.val h0
      rw [← h1]
      change ∑ j ∈ B.1 ∩ Si, (c j * α (u j)) • w j = ∑ j ∈ (B.1 ∩ Si).attach, _
      rw [← Finset.sum_attach (s := B.1 ∩ Si) (f := fun j => (c j * α (u j)) • w j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [βB]
    let vecL : P_touch → LinearMap.range L := fun B =>
      ⟨L (fun B' => if h : B' = B then h ▸ Classical.choose (hblock_ex B) else 0),
        LinearMap.mem_range_self L _⟩
    have hliL : LinearIndependent F vecL := by
      rw [Fintype.linearIndependent_iff]
      intro r hr B₀
      have hcomp : (∑ B : P_touch, r B • (vecL B).1) B₀ = 0 := by
        have h0 : (∑ B : P_touch, r B • vecL B).1 = 0 := congrArg Subtype.val hr
        have hsum : (∑ B : P_touch, r B • vecL B).1 = ∑ B : P_touch, r B • (vecL B).1 := by
          simp
        rw [hsum] at h0
        exact congrFun h0 B₀
      rw [Finset.sum_apply, Finset.sum_eq_single B₀] at hcomp
      · simp only [Pi.smul_apply] at hcomp
        exact (smul_eq_zero.mp hcomp).resolve_right (Classical.choose_spec (hblock_ex B₀))
      · intro B _ hBne
        have h0 : (vecL B).1 B₀ = 0 := by
          apply Subtype.ext
          change ∑ j ∈ (B₀.1 ∩ Si).attach, _ = 0
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [Ne.symm hBne]
        simp [h0]
      · intro h; exact (h (Finset.mem_univ B₀)).elim
    have hle := LinearIndependent.fintype_card_le_finrank hliL
    simpa using hle
  -- Step 2: `finrank (((LinearMap.range ιU).map L).map φW) ≤ 1`.
  have hcomp_rank1 : Module.finrank F (((LinearMap.range ιU).map L).map φW) ≤ 1 := by
    rcases htot_rank1 with ⟨w₀, hw₀, hrank1⟩
    rcases Submodule.exists_isCompl (UB B_new) with ⟨U', hUU'⟩
    let ret : MU →ₗ[F] UB B_new := (UB B_new).projectionOnto U' hUU'
    have hle_span : ((LinearMap.range ιU).map L).map φW ≤
        Submodule.span F {(⟨w₀, hw₀⟩ : WB B_new)} := by
      rintro _ ⟨_, ⟨_, ⟨α, rfl⟩, rfl⟩, rfl⟩
      let αExt : Module.Dual F MU := α.comp ret
      rcases hrank1 αExt with ⟨r, hr⟩
      have heq : φW (L (ιU α)) = r • (⟨w₀, hw₀⟩ : WB B_new) := by
        apply Subtype.ext
        change ∑ B : P_touch, (L (ιU α) B).1 = r • w₀
        rw [← hr]
        have hL_ev : ∑ B : P_touch, (L (ιU α) B).1 =
            ∑ B : P_touch, ∑ j ∈ B.1 ∩ Si, (c j * αExt (u j)) • w j := by
          refine Finset.sum_congr rfl fun B _ => ?_
          change ∑ j ∈ (B.1 ∩ Si).attach, _ = _
          rw [← Finset.sum_attach (s := B.1 ∩ Si) (f := fun j => (c j * αExt (u j)) • w j)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hret : ret (u j.1) = ⟨u j.1, hUB_le B (Submodule.subset_span ⟨j.1, (Finset.mem_inter.mp j.2).1, rfl⟩)⟩ :=
            Submodule.projectionOnto_apply_left hUU' ⟨u j.1, hUB_le B (Submodule.subset_span ⟨j.1, (Finset.mem_inter.mp j.2).1, rfl⟩)⟩
          have hαeq : αExt (u j.1) = (ιU α B) ⟨u j.1, Submodule.subset_span ⟨j.1, (Finset.mem_inter.mp j.2).1, rfl⟩⟩ := by
            change α (ret (u j.1)) = α ⟨u j.1, hUB_le B (Submodule.subset_span ⟨j.1, (Finset.mem_inter.mp j.2).1, rfl⟩)⟩
            rw [hret]
          rw [hαeq]
        rw [hL_ev]
        have hbiUnion_S : P_touch.biUnion (fun B => B ∩ Si) = Si := by
          ext j
          simp only [Finset.mem_biUnion, Finset.mem_inter]
          constructor
          · rintro ⟨_, _, _, hjS⟩; exact hjS
          · intro hjS
            have hjBnew := hS_sub hjS
            rcases Finset.mem_biUnion.mp hjBnew with ⟨B, hBPt, hjB⟩
            exact ⟨B, hBPt, hjB, hjS⟩
        have hdisj_S : (P_touch : Set (Finset T)).PairwiseDisjoint (fun B => B ∩ Si) := by
          intro B₁ h1 B₂ h2 hne
          exact (hdisj h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
        rw [Finset.sum_coe_sort P_touch (fun B => ∑ j ∈ B ∩ Si, (c j * αExt (u j)) • w j),
          ← Finset.sum_biUnion hdisj_S, hbiUnion_S]
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact (Submodule.finrank_mono hle_span).trans (finrank_span_singleton_le_one _)
  -- Step 3: Combine via the two rank-nullity inequalities!
  have h1 := finrank_range_le_map_add_codim L (LinearMap.range ιU)
  have h2 := finrank_le_map_add_ker φW ((LinearMap.range ιU).map L)
  have hcodim_U : Module.finrank F (∀ B : P_touch, Module.Dual F (UB B.1)) -
      Module.finrank F (LinearMap.range ιU) = Module.finrank F (LinearMap.ker φU) := by
    have hdom : Module.finrank F (∀ B : P_touch, Module.Dual F (UB B.1)) =
        ∑ B ∈ P_touch, Module.finrank F (UB B) := by
      rw [Module.finrank_pi_fintype,
        Finset.sum_coe_sort P_touch (fun B => Module.finrank F (Module.Dual F (UB B)))]
      refine Finset.sum_congr rfl fun B _ => Subspace.dual_finrank_eq
    have hrng : Module.finrank F (LinearMap.range ιU) = Module.finrank F (UB B_new) := by
      rw [LinearMap.finrank_range_of_inj hιU_inj, Subspace.dual_finrank_eq]
    rw [hdom, hrng]
    omega
  have hsum_inv : ∑ B ∈ P_touch, (Module.finrank F (UB B) + Module.finrank F (WB B)) ≤
      B_new.card + P_touch.card := by
    calc
      ∑ B ∈ P_touch, (Module.finrank F (UB B) + Module.finrank F (WB B))
          ≤ ∑ B ∈ P_touch, (B.card + 1) :=
        Finset.sum_le_sum fun B hB => hinv B hB
      _ = ∑ B ∈ P_touch, B.card + ∑ _B ∈ P_touch, 1 := Finset.sum_add_distrib
      _ = B_new.card + P_touch.card := by simp [hBnew_card]
  rw [Finset.sum_add_distrib] at hsum_inv
  change Module.finrank F (UB B_new) + Module.finrank F (WB B_new) ≤ B_new.card + 1
  omega

/-- **Mirandola-Zemor Code Kneser Inequality (`eq:kneser`)**:
For any full-support linear codes `V, W <= (T -> F)` over a field `F`,
`finrank F V + finrank F W <= finrank F (codeProd V W) + splitNum (codeProd V W)`. -/
theorem code_kneser (V W : Submodule F (T → F))
    (hV : HasFullSupport V) (hW : HasFullSupport W) :
    Module.finrank F V + Module.finrank F W ≤
      Module.finrank F (codeProd V W) + splitNum (codeProd V W) := by
  classical
  let VW := codeProd V W
  -- Generator columns `u i ∈ Dual F V`, `w i ∈ Dual F W`, and rank-1 bilinear maps `z i : V -> Dual F W`.
  let u : T → Module.Dual F V := evalDual V
  let w : T → Module.Dual F W := evalDual W
  let z : T → (V →ₗ[F] Module.Dual F W) := fun i =>
    { toFun := fun v => u i v • w i
      map_add' := fun v₁ v₂ => by simp [map_add, add_smul]
      map_smul' := fun c v => by simp [map_smul, smul_smul] }
  let Ψ := codeProdDualEmbed V W
  have hΨ_eval : ∀ i : T, Ψ (evalDual VW i) = z i := fun i => by
    ext v x; rfl
  -- Pick a basis `I₀ ⊆ T` of `{evalDual VW i}`.
  rcases exists_basis_finset (F := F) (evalDual VW) with ⟨I₀, hI₀_li, hI₀_sp⟩
  have hI₀_top : Submodule.span F (Set.range fun j : I₀ => evalDual VW j.1) = ⊤ := by
    rw [eq_top_iff, ← span_evalDual_eq_top VW, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; exact hI₀_sp i
  let bI₀ : Module.Basis I₀ F (Module.Dual F VW) := Module.Basis.mk hI₀_li hI₀_top.ge
  have hI₀_card : I₀.card = Module.finrank F VW := by
    have h1 : Fintype.card I₀ = Module.finrank F (Module.Dual F VW) :=
      (Module.finrank_eq_card_basis bI₀).symm
    rw [Fintype.card_coe, Subspace.dual_finrank_eq] at h1
    exact h1
  have hz_li : ∀ g : I₀ → F, (∑ j : I₀, g j • z j.1) = 0 → ∀ j : I₀, g j = 0 := by
    intro g hg
    have hker : ∑ j : I₀, g j • evalDual VW j.1 ∈ LinearMap.ker Ψ := by
      rw [LinearMap.mem_ker, map_sum]
      simpa only [map_smul, hΨ_eval] using hg
    rw [codeProdDualEmbed_ker_eq_bot V W, Submodule.mem_bot] at hker
    exact Fintype.linearIndependent_iff.mp hI₀_li g hker
  -- Expansion coefficients `c i j` (`evalDual VW i = ∑ j ∈ I₀, c i j • evalDual VW j`) and supports `S i`.
  let c : T → T → F := fun i j => if hj : j ∈ I₀ then bI₀.repr (evalDual VW i) ⟨j, hj⟩ else 0
  have heval_exp : ∀ i : T, evalDual VW i = ∑ j ∈ I₀, c i j • evalDual VW j := by
    intro i
    have h := (bI₀.sum_repr (evalDual VW i)).symm
    rw [h]
    have hcoe : ∑ j : I₀, bI₀.repr (evalDual VW i) j • bI₀ j =
        ∑ j : I₀, c i j.1 • evalDual VW j.1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [c, bI₀, j.2]
    rw [hcoe, Finset.sum_coe_sort I₀ (fun j => c i j • evalDual VW j)]
  have hz_exp : ∀ i : T, z i = ∑ j ∈ I₀, c i j • z j := fun i => by
    rw [← hΨ_eval i, heval_exp i, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hΨ_eval j]
  let S : T → Finset T := fun i => I₀.filter (fun j => c i j ≠ 0)
  have hS_sub : ∀ i : T, S i ⊆ I₀ := fun i => Finset.filter_subset _ _
  have hS_ne : ∀ i : T, (S i).Nonempty := fun i => by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hc0 : ∀ j ∈ I₀, c i j = 0 := fun j hj => by
      by_contra hne
      have : j ∈ S i := Finset.mem_filter.mpr ⟨hj, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty j this
    have hz0 : z i = 0 := by
      rw [hz_exp i]
      exact Finset.sum_eq_zero fun j hj => by rw [hc0 j hj, zero_smul]
    rcases hV i with ⟨v, hv, hvi⟩
    rcases hW i with ⟨x, hx, hxi⟩
    have hne : (z i ⟨v, hv⟩) ⟨x, hx⟩ ≠ 0 := mul_ne_zero hvi hxi
    rw [hz0] at hne
    exact hne rfl
  have hS_of_mem : ∀ j ∈ I₀, S j = {j} := fun j hj => by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_singleton]
    have hrepr : bI₀.repr (evalDual VW j) = Finsupp.single ⟨j, hj⟩ (1 : F) := by
      have hb : evalDual VW j = bI₀ ⟨j, hj⟩ := by simp [bI₀]
      rw [hb, Module.Basis.repr_self]
    constructor
    · rintro ⟨hk, hck⟩
      simp only [c, dite_eq_left hk, hrepr, Finsupp.single_apply] at hck
      by_contra hne
      exact hck (ite_eq_right (fun h => hne (congrArg Subtype.val h).symm))
    · rintro rfl
      refine ⟨hj, ?_⟩
      simp [c, hj, hrepr]
  -- Contraction: for every `i : T`, `u i ∈ span (u '' S i)` and `w i ∈ span (w '' S i)`.
  let UB : Finset T → Submodule F (Module.Dual F V) := fun B => Submodule.span F (u '' (B : Set T))
  let WB : Finset T → Submodule F (Module.Dual F W) := fun B => Submodule.span F (w '' (B : Set T))
  have hu_mem_S : ∀ i : T, u i ∈ UB (S i) := by
    intro i
    rcases hW i with ⟨x₀, hx₀, hxi⟩
    have hu_eq : u i = ∑ j ∈ S i, (c i j * w j ⟨x₀, hx₀⟩ * (w i ⟨x₀, hx₀⟩)⁻¹) • u j := by
      ext v
      have hz_eval : u i v * w i ⟨x₀, hx₀⟩ = ∑ j ∈ S i, c i j * (u j v * w j ⟨x₀, hx₀⟩) := by
        have h := LinearMap.congr_fun (LinearMap.congr_fun (hz_exp i) v) ⟨x₀, hx₀⟩
        change u i v * w i ⟨x₀, hx₀⟩ = (∑ j ∈ I₀, c i j • z j) v ⟨x₀, hx₀⟩ at h
        rw [h, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_subset (hS_sub i)]
        · refine Finset.sum_congr rfl fun j _ => ?_
          change (c i j • (u j v • w j)) ⟨x₀, hx₀⟩ = _
          simp only [LinearMap.smul_apply, smul_eq_mul]
        · intro j hj hnot
          have hc0 : c i j = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
          simp [hc0]
      have hwi_ne : w i ⟨x₀, hx₀⟩ ≠ 0 := hxi
      calc
        u i v = (u i v * w i ⟨x₀, hx₀⟩) * (w i ⟨x₀, hx₀⟩)⁻¹ := by
          rw [mul_inv_cancel_right₀ hwi_ne]
        _ = (∑ j ∈ S i, c i j * (u j v * w j ⟨x₀, hx₀⟩)) * (w i ⟨x₀, hx₀⟩)⁻¹ := by rw [hz_eval]
        _ = ∑ j ∈ S i, (c i j * w j ⟨x₀, hx₀⟩ * (w i ⟨x₀, hx₀⟩)⁻¹) * u j v := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j ∈ S i, (c i j * w j ⟨x₀, hx₀⟩ * (w i ⟨x₀, hx₀⟩)⁻¹) • u j) v := by
          rw [LinearMap.sum_apply]; rfl
    rw [hu_eq]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hw_mem_S : ∀ i : T, w i ∈ WB (S i) := by
    intro i
    rcases hV i with ⟨v₀, hv₀, hvi⟩
    have hw_eq : w i = ∑ j ∈ S i, (c i j * u j ⟨v₀, hv₀⟩ * (u i ⟨v₀, hv₀⟩)⁻¹) • w j := by
      ext x
      have hz_eval : u i ⟨v₀, hv₀⟩ * w i x = ∑ j ∈ S i, c i j * (u j ⟨v₀, hv₀⟩ * w j x) := by
        have h := LinearMap.congr_fun (LinearMap.congr_fun (hz_exp i) ⟨v₀, hv₀⟩) x
        change u i ⟨v₀, hv₀⟩ * w i x = (∑ j ∈ I₀, c i j • z j) ⟨v₀, hv₀⟩ x at h
        rw [h, LinearMap.sum_apply, LinearMap.sum_apply, ← Finset.sum_subset (hS_sub i)]
        · refine Finset.sum_congr rfl fun j _ => ?_
          change (c i j • (u j ⟨v₀, hv₀⟩ • w j)) x = _
          simp only [LinearMap.smul_apply, smul_eq_mul]
        · intro j hj hnot
          have hc0 : c i j = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
          simp [hc0]
      have hui_ne : u i ⟨v₀, hv₀⟩ ≠ 0 := hvi
      calc
        w i x = (u i ⟨v₀, hv₀⟩ * w i x) * (u i ⟨v₀, hv₀⟩)⁻¹ := by
          rw [mul_comm (u i ⟨v₀, hv₀⟩), mul_inv_cancel_right₀ hui_ne]
        _ = (∑ j ∈ S i, c i j * (u j ⟨v₀, hv₀⟩ * w j x)) * (u i ⟨v₀, hv₀⟩)⁻¹ := by rw [hz_eval]
        _ = ∑ j ∈ S i, (c i j * u j ⟨v₀, hv₀⟩ * (u i ⟨v₀, hv₀⟩)⁻¹) * w j x := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        _ = (∑ j ∈ S i, (c i j * u j ⟨v₀, hv₀⟩ * (u i ⟨v₀, hv₀⟩)⁻¹) • w j) x := by
          rw [LinearMap.sum_apply]; rfl
    rw [hw_eq]
    exact Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  -- Partition invariant on `I₀`.
  let GoodPart (P : Finset (Finset T)) : Prop :=
    (∀ B ∈ P, B.Nonempty) ∧
    (P : Set (Finset T)).PairwiseDisjoint id ∧
    P.biUnion id = I₀ ∧
    (∀ B ∈ P, Module.finrank F (UB B) + Module.finrank F (WB B) ≤ B.card + 1)
  -- Core merge step: merging all parts of `P` touched by `S i` preserves `GoodPart`!
  have hmerge : ∀ (P : Finset (Finset T)), GoodPart P → ∀ (i : T),
      let P_touch := P.filter (fun B => (B ∩ S i).Nonempty)
      let B_new := P_touch.biUnion id
      let P' := insert B_new (P \ P_touch)
      GoodPart P' ∧ P'.card + P_touch.card = P.card + 1 := by
    intro P hP i
    dsimp only
    set P_touch := P.filter (fun B => (B ∩ S i).Nonempty)
    set B_new := P_touch.biUnion id
    set P' := insert B_new (P \ P_touch)
    have hPt_sub : P_touch ⊆ P := Finset.filter_subset _ _
    have hPt_ne : P_touch.Nonempty := by
      rcases hS_ne i with ⟨j, hj⟩
      have hjI₀ : j ∈ I₀ := hS_sub i hj
      rw [← hP.2.2.1, Finset.mem_biUnion] at hjI₀
      rcases hjI₀ with ⟨B, hBP, hjB⟩
      exact ⟨B, Finset.mem_filter.mpr ⟨hBP, ⟨j, Finset.mem_inter.mpr ⟨hjB, hj⟩⟩⟩⟩
    have hBnew_ne : B_new.Nonempty := by
      rcases hPt_ne with ⟨B, hB⟩
      rcases hP.1 B (hPt_sub hB) with ⟨j, hj⟩
      exact ⟨j, Finset.mem_biUnion.mpr ⟨B, hB, hj⟩⟩
    have hBnew_not : B_new ∉ P \ P_touch := by
      intro hmem
      rcases Finset.mem_sdiff.mp hmem with ⟨hBnewP, hBnew_notPt⟩
      rcases hPt_ne with ⟨B, hBPt⟩
      rcases hP.1 B (hPt_sub hBPt) with ⟨j, hjB⟩
      have hjBnew : j ∈ B_new := Finset.mem_biUnion.mpr ⟨B, hBPt, hjB⟩
      have hBne : B ≠ B_new := fun h => hBnew_notPt (h ▸ hBPt)
      have hdisj := hP.2.1 (hPt_sub hBPt) hBnewP hBne
      exact Finset.disjoint_left.mp hdisj hjB hjBnew
    have hcard_eq : P'.card + P_touch.card = P.card + 1 := by
      rw [Finset.card_insert_of_notMem hBnew_not, Finset.card_sdiff_of_subset hPt_sub]
      have hle : P_touch.card ≤ P.card := Finset.card_le_card hPt_sub
      omega
    have hdisj_P' : (P' : Set (Finset T)).PairwiseDisjoint id := by
      intro B₁ hB₁ B₂ hB₂ hne
      simp only [Finset.mem_coe, P', Finset.mem_insert, Finset.mem_sdiff] at hB₁ hB₂
      rcases hB₁ with rfl | ⟨h1P, h1not⟩
      · rcases hB₂ with rfl | ⟨h2P, h2not⟩
        · exact (hne rfl).elim
        · change Disjoint B_new B₂
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_biUnion.mp hx1 with ⟨B, hBPt, hxB⟩
          have hBne2 : B ≠ B₂ := fun h => h2not (h ▸ hBPt)
          exact Finset.disjoint_left.mp (hP.2.1 (hPt_sub hBPt) h2P hBne2) hxB hx2
      · rcases hB₂ with rfl | ⟨h2P, _⟩
        · change Disjoint B₁ B_new
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_biUnion.mp hx2 with ⟨B, hBPt, hxB⟩
          have hBne1 : B₁ ≠ B := fun h => h1not (h ▸ hBPt)
          exact Finset.disjoint_left.mp (hP.2.1 h1P (hPt_sub hBPt) hBne1) hx1 hxB
        · exact hP.2.1 h1P h2P hne
    have hunion_P' : P'.biUnion id = I₀ := by
      rw [← hP.2.2.1]
      ext x
      simp only [P', Finset.mem_biUnion, id, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ⟨B, rfl | ⟨hBP, _⟩, hxB⟩
        · rcases Finset.mem_biUnion.mp hxB with ⟨B', hB'Pt, hxB'⟩
          exact ⟨B', hPt_sub hB'Pt, hxB'⟩
        · exact ⟨B, hBP, hxB⟩
      · rintro ⟨B, hBP, hxB⟩
        by_cases hBPt : B ∈ P_touch
        · exact ⟨B_new, Or.inl rfl, Finset.mem_biUnion.mpr ⟨B, hBPt, hxB⟩⟩
        · exact ⟨B, Or.inr ⟨hBP, hBPt⟩, hxB⟩
    -- Prove the rank invariant on `B_new` via `code_kneser_merge_rank_inv`!
    have hinv_Bnew : Module.finrank F (UB B_new) + Module.finrank F (WB B_new) ≤ B_new.card + 1 := by
      have hS_sub_Bnew : S i ⊆ B_new := by
        intro j hj
        have hjI₀ : j ∈ I₀ := hS_sub i hj
        rw [← hP.2.2.1, Finset.mem_biUnion] at hjI₀
        rcases hjI₀ with ⟨B, hBP, hjB⟩
        have hBPt : B ∈ P_touch :=
          Finset.mem_filter.mpr ⟨hBP, ⟨j, Finset.mem_inter.mpr ⟨hjB, hj⟩⟩⟩
        exact Finset.mem_biUnion.mpr ⟨B, hBPt, hjB⟩
      have hdisj_Pt : (P_touch : Set (Finset T)).PairwiseDisjoint id :=
        fun B₁ h1 B₂ h2 hne => hP.2.1 (hPt_sub h1) (hPt_sub h2) hne
      have hblock_nz : ∀ B ∈ P_touch, ∃ α : Module.Dual F (Module.Dual F V),
          ∑ j ∈ B ∩ S i, (c i j * α (u j)) • w j ≠ 0 := by
        intro B hBPt
        have hBS_ne : (B ∩ S i).Nonempty := (Finset.mem_filter.mp hBPt).2
        have hzB_ne : (∑ j ∈ B ∩ S i, c i j • z j) ≠ 0 := by
          intro h0
          have hsubI₀ : B ∩ S i ⊆ I₀ := Finset.inter_subset_right.trans (hS_sub i)
          let coeff : I₀ → F := fun j => if j.1 ∈ B ∩ S i then c i j.1 else 0
          have hsum0 : ∑ j : I₀, coeff j • z j.1 = 0 := by
            rw [Finset.sum_coe_sort I₀ (fun j => (if j ∈ B ∩ S i then c i j else 0) • z j),
              ← Finset.sum_subset hsubI₀]
            · rw [← h0]
              refine Finset.sum_congr rfl fun j hj => by simp [hj]
            · intro j _ hnot; simp [hnot]
          have hcoeff0 := hz_li coeff hsum0
          rcases hBS_ne with ⟨j₀, hj₀⟩
          have h1 := hcoeff0 ⟨j₀, hsubI₀ hj₀⟩
          simp only [coeff, ite_eq_left hj₀] at h1
          exact (Finset.mem_filter.mp (Finset.mem_inter.mp hj₀).2).2 h1
        have hex_vx : ∃ (v₀ : V) (x₀ : W), (∑ j ∈ B ∩ S i, c i j • z j) v₀ x₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hzB_ne
          ext v₀ x₀
          exact hall v₀ x₀
        rcases hex_vx with ⟨v₀, x₀, hvx⟩
        refine ⟨Module.evalEquiv F V v₀, fun h0 => hvx ?_⟩
        have hval : (∑ j ∈ B ∩ S i, (c i j * (Module.evalEquiv F V v₀) (u j)) • w j) x₀ = 0 := by
          rw [h0]; rfl
        rw [← hval, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (c i j • (u j v₀ • w j)) x₀ = ((c i j * u j v₀) • w j) x₀
        simp only [LinearMap.smul_apply, smul_eq_mul, mul_assoc]
      have htot_rank1 : ∃ w₀ ∈ WB B_new, ∀ α : Module.Dual F (Module.Dual F V),
          ∃ r : F, ∑ j ∈ S i, (c i j * α (u j)) • w j = r • w₀ := by
        refine ⟨w i, Submodule.span_mono (Set.image_mono hS_sub_Bnew) (hw_mem_S i), fun α => ?_⟩
        let v : V := (Module.evalEquiv F V).symm α
        refine ⟨u i v, ?_⟩
        ext x
        have hαu : ∀ j : T, α (u j) = u j v := fun j => by
          have h1 : (Module.evalEquiv F V v) (u j) = u j v := rfl
          rw [← h1, LinearEquiv.apply_symm_apply]
        have hz_eval := LinearMap.congr_fun (LinearMap.congr_fun (hz_exp i) v) x
        change u i v * w i x = (∑ j ∈ I₀, c i j • z j) v x at hz_eval
        change (∑ j ∈ S i, (c i j * α (u j)) • w j) x = u i v * w i x
        rw [hz_eval, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply,
          ← Finset.sum_subset (hS_sub i)]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [hαu j]
          change ((c i j * u j v) • w j) x = (c i j • (u j v • w j)) x
          simp only [LinearMap.smul_apply, smul_eq_mul, mul_assoc]
        · intro j hj hnot
          have hc0 : c i j = 0 := by
            by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
          simp [hc0]
      exact code_kneser_merge_rank_inv u w (c i) (S i) P_touch hdisj_Pt hS_sub_Bnew
        hblock_nz htot_rank1 (fun B hB => hP.2.2.2 B (hPt_sub hB))
    refine ⟨⟨?_, hdisj_P', hunion_P', ?_⟩, hcard_eq⟩
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBsdiff
      · exact hBnew_ne
      · exact hP.1 B (Finset.mem_sdiff.mp hBsdiff).1
    · intro B hB
      rcases Finset.mem_insert.mp hB with rfl | hBsdiff
      · exact hinv_Bnew
      · exact hP.2.2.2 B (Finset.mem_sdiff.mp hBsdiff).1
  -- Construct initial singleton partition `P₀` of `I₀` and iterate merges until every `S i` is contained in a single part!
  have hP0_good : GoodPart (I₀.image (fun j => ({j} : Finset T))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      exact Finset.singleton_nonempty j
    · intro B₁ h1 B₂ h2 hne
      rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j₂, _, rfl⟩
      have hne' : j₁ ≠ j₂ := fun h => hne (by rw [h])
      exact Finset.disjoint_singleton.mpr hne'
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_image, id]
      exact ⟨fun ⟨_, ⟨j, hj, rfl⟩, hx⟩ => (Finset.mem_singleton.mp hx) ▸ hj,
        fun hx => ⟨{x}, ⟨x, hx, rfl⟩, Finset.mem_singleton_self x⟩⟩
    · intro B hB
      rcases Finset.mem_image.mp hB with ⟨j, _, rfl⟩
      have hU1 : Module.finrank F (UB {j}) ≤ 1 := by
        have heq : u '' (({j} : Finset T) : Set T) = {u j} := by simp
        unfold UB; rw [heq]; exact finrank_span_singleton_le_one (u j)
      have hW1 : Module.finrank F (WB {j}) ≤ 1 := by
        have heq : w '' (({j} : Finset T) : Set T) = {w j} := by simp
        unfold WB; rw [heq]; exact finrank_span_singleton_le_one (w j)
      simp only [Finset.card_singleton]
      omega
  have hex_final : ∀ k : ℕ, ∀ P : Finset (Finset T), P.card ≤ k → GoodPart P →
      ∃ P_fin : Finset (Finset T), GoodPart P_fin ∧
        ∀ i : T, ∃ B ∈ P_fin, S i ⊆ B := by
    intro k
    induction k with
    | zero =>
      intro P hPcard hP
      refine ⟨P, hP, fun i => ?_⟩
      rcases hS_ne i with ⟨j, hj⟩
      have hjI₀ := hS_sub i hj
      rw [← hP.2.2.1, Finset.mem_biUnion] at hjI₀
      rcases hjI₀ with ⟨B, hBP, _⟩
      have hpos : 0 < P.card := Finset.card_pos.mpr ⟨B, hBP⟩
      omega
    | succ k ih =>
      intro P hPcard hP
      by_cases hdone : ∀ i : T, (P.filter (fun B => (B ∩ S i).Nonempty)).card ≤ 1
      · refine ⟨P, hP, fun i => ?_⟩
        rcases hS_ne i with ⟨j₀, hj₀⟩
        have hj₀I₀ := hS_sub i hj₀
        rw [← hP.2.2.1, Finset.mem_biUnion] at hj₀I₀
        rcases hj₀I₀ with ⟨B₀, hB₀P, hj₀B₀⟩
        have hB₀Pt : B₀ ∈ P.filter (fun B => (B ∩ S i).Nonempty) :=
          Finset.mem_filter.mpr ⟨hB₀P, ⟨j₀, Finset.mem_inter.mpr ⟨hj₀B₀, hj₀⟩⟩⟩
        refine ⟨B₀, hB₀P, fun j hj => ?_⟩
        have hjI₀ := hS_sub i hj
        rw [← hP.2.2.1, Finset.mem_biUnion] at hjI₀
        rcases hjI₀ with ⟨B, hBP, hjB⟩
        have hBPt : B ∈ P.filter (fun B => (B ∩ S i).Nonempty) :=
          Finset.mem_filter.mpr ⟨hBP, ⟨j, Finset.mem_inter.mpr ⟨hjB, hj⟩⟩⟩
        have hEq : B = B₀ := Finset.card_le_one.mp (hdone i) B hBPt B₀ hB₀Pt
        rwa [← hEq]
      · push Not at hdone
        rcases hdone with ⟨i, hi_ge2⟩
        rcases hmerge P hP i with ⟨hP'_good, hP'_card⟩
        exact ih _ (by omega) hP'_good
  rcases hex_final _ _ le_rfl hP0_good with ⟨P_fin, hPfin, hS_in⟩
  -- Extend `P_fin` to a valid splitting `P_tilde` of `VW` on `T` with `P_tilde.card = P_fin.card`!
  let extPart : Finset T → Finset T := fun B => Finset.univ.filter (fun i : T => S i ⊆ B)
  have hsub_ext : ∀ B ∈ P_fin, B ⊆ extPart B := fun B hB j hj => by
    have hjI₀ : j ∈ I₀ := by rw [← hPfin.2.2.1]; exact Finset.mem_biUnion.mpr ⟨B, hB, hj⟩
    simp only [extPart, Finset.mem_filter, Finset.mem_univ, true_and, hS_of_mem j hjI₀]
    exact Finset.singleton_subset_iff.mpr hj
  have hext_disj : ∀ B₁ ∈ P_fin, ∀ B₂ ∈ P_fin, B₁ ≠ B₂ → Disjoint (extPart B₁) (extPart B₂) := by
    intro B₁ h1 B₂ h2 hne
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    have hs1 : S i ⊆ B₁ := (Finset.mem_filter.mp hi1).2
    have hs2 : S i ⊆ B₂ := (Finset.mem_filter.mp hi2).2
    rcases hS_ne i with ⟨j, hj⟩
    exact Finset.disjoint_left.mp (hPfin.2.1 h1 h2 hne) (hs1 hj) (hs2 hj)
  have hext_inj : Set.InjOn extPart (P_fin : Set (Finset T)) := by
    intro B₁ h1 B₂ h2 hEq
    by_contra hne
    have hdisj := hext_disj B₁ h1 B₂ h2 hne
    rcases hPfin.1 B₁ h1 with ⟨j, hj⟩
    exact Finset.disjoint_left.mp hdisj (hsub_ext B₁ h1 hj) (hEq ▸ hsub_ext B₁ h1 hj)
  let P_tilde : Finset (Finset T) := P_fin.image extPart
  have hPtilde_card : P_tilde.card = P_fin.card := Finset.card_image_of_injOn hext_inj
  have hPtilde_split : IsSplitting VW P_tilde := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B' hB'
      rcases Finset.mem_image.mp hB' with ⟨B, hBP, rfl⟩
      rcases hPfin.1 B hBP with ⟨j, hj⟩
      exact ⟨j, hsub_ext B hBP hj⟩
    · intro B₁' h1' B₂' h2' hne'
      rcases Finset.mem_image.mp h1' with ⟨B₁, h1, rfl⟩
      rcases Finset.mem_image.mp h2' with ⟨B₂, h2, rfl⟩
      have hne : B₁ ≠ B₂ := fun h => hne' (by rw [h])
      exact hext_disj B₁ h1 B₂ h2 hne
    · ext i
      simp only [P_tilde, Finset.mem_biUnion, Finset.mem_image, id, Finset.mem_univ, iff_true]
      rcases hS_in i with ⟨B, hBP, hSiB⟩
      exact ⟨extPart B, ⟨B, hBP, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSiB⟩⟩
    · intro B' hB' x hx
      rcases Finset.mem_image.mp hB' with ⟨B, hBP, rfl⟩
      -- Construct `x' ∈ VW` matching `x` on `B` and `0` on `I₀ \ B` via double-duality on `bI₀`!
      let target : I₀ → F := fun j => if j.1 ∈ B then x j.1 else 0
      let φ : Module.Dual F (Module.Dual F VW) := bI₀.constr F target
      let x' : VW := (Module.evalEquiv F VW).symm φ
      have hx'_I₀ : ∀ j : I₀, x'.1 j.1 = if j.1 ∈ B then x j.1 else 0 := fun j => by
        have h1 : x'.1 j.1 = (Module.evalEquiv F VW x') (evalDual VW j.1) := rfl
        rw [h1, LinearEquiv.apply_symm_apply]
        have hb : evalDual VW j.1 = bI₀ j := by simp [bI₀]
        rw [hb]
        change (bI₀.constr F target) (bI₀ j) = _
        rw [Module.Basis.constr_basis]
      have hx'_eq : x'.1 = maskVec (extPart B) x := by
        ext i
        have hi_x' : x'.1 i = ∑ j ∈ S i, c i j * x'.1 j := by
          have h := LinearMap.congr_fun (heval_exp i) x'
          change x'.1 i = (∑ j ∈ I₀, c i j • evalDual VW j) x' at h
          rw [h, LinearMap.sum_apply, ← Finset.sum_subset (hS_sub i)]
          · refine Finset.sum_congr rfl fun j _ => rfl
          · intro j hj hnot
            have hc0 : c i j = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
            simp [hc0]
        have hi_x : x i = ∑ j ∈ S i, c i j * x j := by
          have h := LinearMap.congr_fun (heval_exp i) ⟨x, hx⟩
          change x i = (∑ j ∈ I₀, c i j • evalDual VW j) ⟨x, hx⟩ at h
          rw [h, LinearMap.sum_apply, ← Finset.sum_subset (hS_sub i)]
          · refine Finset.sum_congr rfl fun j _ => rfl
          · intro j hj hnot
            have hc0 : c i j = 0 := by
              by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hj, hne⟩)
            simp [hc0]
        rw [hi_x', maskVec]
        by_cases hiB : i ∈ extPart B
        · rw [ite_eq_left hiB, hi_x]
          have hSiB : S i ⊆ B := (Finset.mem_filter.mp hiB).2
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hx'_I₀ ⟨j, hS_sub i hj⟩, ite_eq_left (hSiB hj)]
        · rw [ite_eq_right hiB]
          rcases hS_in i with ⟨B₂, hB₂P, hSiB₂⟩
          have hB₂_ne : B₂ ≠ B := fun h =>
            hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h ▸ hSiB₂⟩)
          have hdisj := hPfin.2.1 hB₂P hBP hB₂_ne
          refine Finset.sum_eq_zero fun j hj => ?_
          have hnotB : j ∉ B := Finset.disjoint_left.mp hdisj (hSiB₂ hj)
          rw [hx'_I₀ ⟨j, hS_sub i hj⟩, ite_eq_right hnotB, mul_zero]
      rw [← hx'_eq]
      exact x'.2
  have hPfin_le_h : P_fin.card ≤ splitNum VW := by
    rw [← hPtilde_card]
    exact card_le_splitNum hPtilde_split
  -- Finally, `⨆ B ∈ P_fin, UB B = ⊤` and `⨆ B ∈ P_fin, WB B = ⊤`, so summing the invariant closes!
  have hU_top : (⨆ B ∈ P_fin, UB B) = ⊤ := by
    rw [eq_top_iff, ← span_evalDual_eq_top V, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases hS_in i with ⟨B, hBP, hSiB⟩
    have hmem : u i ∈ UB B := Submodule.span_mono (Set.image_mono hSiB) (hu_mem_S i)
    exact Submodule.mem_iSup_of_mem B (Submodule.mem_iSup_of_mem hBP hmem)
  have hW_top : (⨆ B ∈ P_fin, WB B) = ⊤ := by
    rw [eq_top_iff, ← span_evalDual_eq_top W, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases hS_in i with ⟨B, hBP, hSiB⟩
    have hmem : w i ∈ WB B := Submodule.span_mono (Set.image_mono hSiB) (hw_mem_S i)
    exact Submodule.mem_iSup_of_mem B (Submodule.mem_iSup_of_mem hBP hmem)
  have hU_le : Module.finrank F V ≤ ∑ B ∈ P_fin, Module.finrank F (UB B) := by
    rw [← Subspace.dual_finrank_eq (K := F) (V := V), ← finrank_top F (Module.Dual F V), ← hU_top]
    exact finrank_biSup_le_sum P_fin UB
  have hW_le : Module.finrank F W ≤ ∑ B ∈ P_fin, Module.finrank F (WB B) := by
    rw [← Subspace.dual_finrank_eq (K := F) (V := W), ← finrank_top F (Module.Dual F W), ← hW_top]
    exact finrank_biSup_le_sum P_fin WB
  have hI₀_sum : ∑ B ∈ P_fin, B.card = I₀.card := by
    have h := Finset.card_biUnion (s := P_fin) (t := id) (fun B₁ h1 B₂ h2 hne => hPfin.2.1 h1 h2 hne)
    rw [hPfin.2.2.1] at h
    exact h.symm
  have htot : Module.finrank F V + Module.finrank F W ≤ I₀.card + P_fin.card := by
    calc
      Module.finrank F V + Module.finrank F W
          ≤ ∑ B ∈ P_fin, Module.finrank F (UB B) + ∑ B ∈ P_fin, Module.finrank F (WB B) :=
        Nat.add_le_add hU_le hW_le
      _ = ∑ B ∈ P_fin, (Module.finrank F (UB B) + Module.finrank F (WB B)) :=
        Finset.sum_add_distrib.symm
      _ ≤ ∑ B ∈ P_fin, (B.card + 1) := Finset.sum_le_sum fun B hB => hPfin.2.2.2 B hB
      _ = ∑ B ∈ P_fin, B.card + ∑ _B ∈ P_fin, 1 := Finset.sum_add_distrib
      _ = I₀.card + P_fin.card := by simp [hI₀_sum]
  change Module.finrank F V + Module.finrank F W ≤ Module.finrank F VW + splitNum VW
  omega

/-- **Iterated Mirandola-Zemor Code Kneser Inequality**:
For any full-support linear code `V <= (T -> F)` and any `m : ℕ`,
`(m + 1) * finrank F V <= finrank F (codePowPos V m) + m * splitNum (codePowPos V m)`. -/
theorem iterated_code_kneser (V : Submodule F (T → F)) (hV : HasFullSupport V) (m : ℕ) :
    (m + 1) * Module.finrank F V ≤
      Module.finrank F (codePowPos V m) + m * splitNum (codePowPos V m) := by
  induction m with
  | zero => simp [codePowPos]; exact le_rfl
  | succ m ih =>
    have hstep := code_kneser (codePowPos V m) V (hasFullSupport_codePowPos hV m) hV
    have hmono : splitNum (codePowPos V m) ≤ splitNum (codePowPos V (m + 1)) :=
      splitNum_codePowPos_mono V (Nat.le_succ m)
    have h1 : m * splitNum (codePowPos V m) ≤ m * splitNum (codePowPos V (m + 1)) :=
      Nat.mul_le_mul_left m hmono
    change (m + 1 + 1) * Module.finrank F V ≤
      Module.finrank F (codeProd (codePowPos V m) V) +
        (m + 1) * splitNum (codeProd (codePowPos V m) V)
    have hmul1 : (m + 1 + 1) * Module.finrank F V = (m + 1) * Module.finrank F V + Module.finrank F V := by ring
    have hmul2 : (m + 1) * splitNum (codeProd (codePowPos V m) V) =
        m * splitNum (codeProd (codePowPos V m) V) + splitNum (codeProd (codePowPos V m) V) := by ring
    change m * splitNum (codePowPos V m) ≤ m * splitNum (codeProd (codePowPos V m) V) at h1
    omega

end CodeKneser

end EGZBelow4
