module

public import WoodallStrictQuarter.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

open scoped Matrix

namespace WoodallStrictQuarter

section CrossingLaminar

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two subsets `A, B ⊆ V` cross if all four Boolean regions are nonempty. -/
def Crosses (A B : Finset V) : Prop :=
  (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ (A ∪ B)ᶜ.Nonempty

/-- Two subsets are compatible if they do not cross. -/
def Compatible (A B : Finset V) : Prop :=
  ¬ Crosses A B

lemma crosses_symm {A B : Finset V} (h : Crosses A B) : Crosses B A := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, h3, h2, ?_⟩
  · rwa [Finset.inter_comm]
  · rwa [Finset.union_comm]

lemma compatible_symm {A B : Finset V} (h : Compatible A B) : Compatible B A :=
  fun hc => h (crosses_symm hc)

lemma compatible_iff {A B : Finset V} :
    Compatible A B ↔ Disjoint A B ∨ A ⊆ B ∨ B ⊆ A ∨ A ∪ B = Finset.univ := by
  unfold Compatible Crosses
  constructor
  · intro h
    by_cases h1 : (A ∩ B).Nonempty
    · by_cases h2 : (A \ B).Nonempty
      · by_cases h3 : (B \ A).Nonempty
        · have h4 : ¬ (A ∪ B)ᶜ.Nonempty := fun h4 => h ⟨h1, h2, h3, h4⟩
          right; right; right
          ext v
          simp only [Finset.mem_univ, iff_true]
          by_contra hv
          exact h4 ⟨v, Finset.mem_compl.mpr hv⟩
        · right; right; left
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h3
          exact h3
      · right; left
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h2
        exact h2
    · left
      rw [Finset.not_nonempty_iff_eq_empty] at h1
      exact Finset.disjoint_iff_inter_eq_empty.mpr h1
  · rintro (h1 | h2 | h3 | h4) ⟨c1, c2, c3, c4⟩
    · rw [Finset.disjoint_iff_inter_eq_empty] at h1
      rw [h1] at c1
      exact Finset.not_nonempty_empty c1
    · rw [← Finset.sdiff_eq_empty_iff_subset] at h2
      rw [h2] at c2
      exact Finset.not_nonempty_empty c2
    · rw [← Finset.sdiff_eq_empty_iff_subset] at h3
      rw [h3] at c3
      exact Finset.not_nonempty_empty c3
    · rw [h4, Finset.compl_univ] at c4
      exact Finset.not_nonempty_empty c4

lemma crosses_compl_left {A B : Finset V} : Crosses Aᶜ B ↔ Crosses A B := by
  unfold Crosses
  have h1 : Aᶜ ∩ B = B \ A := by ext x; simp [and_comm]
  have h2 : Aᶜ \ B = (A ∪ B)ᶜ := by ext x; simp
  have h3 : B \ Aᶜ = A ∩ B := by ext x; simp [and_comm]
  have h4 : (Aᶜ ∪ B)ᶜ = A \ B := by ext x; simp
  rw [h1, h2, h3, h4]
  tauto

lemma compatible_compl_left {A B : Finset V} : Compatible Aᶜ B ↔ Compatible A B := by
  unfold Compatible
  rw [crosses_compl_left]

lemma compatible_compl_right {A B : Finset V} : Compatible A Bᶜ ↔ Compatible A B := by
  rw [show Compatible A Bᶜ ↔ Compatible Bᶜ A from ⟨compatible_symm, compatible_symm⟩,
      compatible_compl_left]
  exact ⟨compatible_symm, compatible_symm⟩

/-- If `A` and `B` cross and `C` is compatible with both `A` and `B`, then `C` is compatible
with both `A ∩ B` and `A ∪ B`. -/
lemma compatible_inter_and_union {A B C : Finset V} (hAB : Crosses A B)
    (hCA : Compatible C A) (hCB : Compatible C B) :
    Compatible C (A ∩ B) ∧ Compatible C (A ∪ B) := by
  -- Helper for the case `C ⊆ B`.
  have hsubB : ∀ X : Finset V, Crosses A B → Compatible X A → X ⊆ B →
      Compatible X (A ∩ B) ∧ Compatible X (A ∪ B) := by
    intro X hXAB hXA hXB
    have hUnion : Compatible X (A ∪ B) := compatible_iff.mpr (Or.inr (Or.inl (Finset.Subset.trans hXB Finset.subset_union_right)))
    refine ⟨?_, hUnion⟩
    rw [compatible_iff] at hXA ⊢
    rcases hXA with hdisj | hXAsub | hAXsub | hXAuniv
    · left
      exact Finset.disjoint_of_subset_right Finset.inter_subset_left hdisj
    · right; left
      exact Finset.subset_inter hXAsub hXB
    · exfalso
      rcases hXAB with ⟨_, ⟨a, ha⟩, _, _⟩
      rw [Finset.mem_sdiff] at ha
      exact ha.2 (hXB (hAXsub ha.1))
    · exfalso
      rcases hXAB with ⟨_, _, _, ⟨v, hv⟩⟩
      rw [Finset.mem_compl, Finset.mem_union] at hv
      have hvXA : v ∈ X ∪ A := hXAuniv.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hvXA with hvX | hvA
      · exact hv (Or.inr (hXB hvX))
      · exact hv (Or.inl hvA)
  rw [compatible_iff] at hCB
  rcases hCB with hdisj | hCsubB | hBsubC | hCuniv
  · -- `Disjoint C B`, i.e., `C ⊆ Bᶜ`.
    have h1 : Compatible C (A ∩ B) := compatible_iff.mpr (Or.inl
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj))
    refine ⟨h1, ?_⟩
    -- Either `C ⊆ A` or `Disjoint C A` or `A ⊆ C` or `C ∪ A = univ`
    rw [compatible_iff] at hCA ⊢
    rcases hCA with hCAdisj | hCAsub | hACsub | hCAuniv
    · left
      exact Finset.disjoint_union_right.mpr ⟨hCAdisj, hdisj⟩
    · right; left
      exact Finset.Subset.trans hCAsub Finset.subset_union_left
    · exfalso
      rcases hAB with ⟨⟨v, hv⟩, _, _, _⟩
      rw [Finset.mem_inter] at hv
      exact Finset.disjoint_left.mp hdisj (hACsub hv.1) hv.2
    · right; right; right
      ext v
      simp only [Finset.mem_univ, iff_true, Finset.mem_union]
      have hv : v ∈ C ∪ A := hCAuniv.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv with hvC | hvA
      · exact Or.inl hvC
      · exact Or.inr (Or.inl hvA)
  · exact hsubB C hAB hCA hCsubB
  · -- `B ⊆ C`, so `Cᶜ ⊆ Bᶜ` (i.e. `Disjoint Cᶜ B`), use complement symmetry.
    have hC'A : Compatible Cᶜ A := compatible_compl_left.mpr hCA
    have hC'B : Disjoint Cᶜ B :=
      Finset.disjoint_left.mpr (fun v hv1 hv2 => Finset.mem_compl.mp hv1 (hBsubC hv2))
    have hC'inter : Compatible Cᶜ (A ∩ B) :=
      compatible_iff.mpr (Or.inl (Finset.disjoint_of_subset_right Finset.inter_subset_right hC'B))
    have hC'union : Compatible Cᶜ (A ∪ B) := by
      rw [compatible_iff] at hC'A ⊢
      rcases hC'A with hdisj | hsub | hsup | huniv
      · left; exact Finset.disjoint_union_right.mpr ⟨hdisj, hC'B⟩
      · right; left; exact Finset.Subset.trans hsub Finset.subset_union_left
      · exfalso
        rcases hAB with ⟨⟨v, hv⟩, _, _, _⟩
        rw [Finset.mem_inter] at hv
        exact Finset.disjoint_left.mp hC'B (hsup hv.1) hv.2
      · right; right; right
        ext v; simp only [Finset.mem_univ, iff_true, Finset.mem_union]
        have hv : v ∈ Cᶜ ∪ A := huniv.symm ▸ Finset.mem_univ v
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · exact Or.inl hv1
        · exact Or.inr (Or.inl hv2)
    exact ⟨compatible_compl_left.mp hC'inter, compatible_compl_left.mp hC'union⟩
  · -- `C ∪ B = univ`, so `Cᶜ ⊆ B`!
    have hC'subB : Cᶜ ⊆ B := by
      intro v hv
      have hv' : v ∈ C ∪ B := hCuniv.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hv' with hvC | hvB
      · exact absurd hvC (Finset.mem_compl.mp hv)
      · exact hvB
    have hres := hsubB Cᶜ hAB (compatible_compl_left.mpr hCA) hC'subB
    exact ⟨compatible_compl_left.mp hres.1, compatible_compl_left.mp hres.2⟩

/-- A crossing family of shores on `V`. -/
def IsCrossingFamily (C : Finset (Finset V)) : Prop :=
  (∀ A ∈ C, Digraph.IsShore A) ∧
  ∀ A ∈ C, ∀ B ∈ C, Crosses A B → A ∩ B ∈ C ∧ A ∪ B ∈ C

/-- A crossing-modular integer function on `C`. -/
def IsCrossingModular (C : Finset (Finset V)) (f : Finset V → ℤ) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, Crosses A B → f A + f B = f (A ∩ B) + f (A ∪ B)

/-- A laminar family on `V`: any two intersecting sets are nested. -/
def IsLaminar (L : Finset (Finset V)) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, (A ∩ B).Nonempty → A ⊆ B ∨ B ⊆ A

/-- Indicator vector `1_A : V → ℝ`. -/
def indVec (A : Finset V) : V → ℝ :=
  fun v => if v ∈ A then 1 else 0

omit [Fintype V] in
lemma indVec_add_eq (A B : Finset V) :
    indVec A + indVec B = indVec (A ∩ B) + indVec (A ∪ B) := by
  funext v
  simp only [Pi.add_apply, indVec, Finset.mem_inter, Finset.mem_union]
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB]

lemma exists_maximal_compatible_subfamily (T : Finset (Finset V)) :
    ∃ L ⊆ T, (∀ A ∈ L, ∀ B ∈ L, Compatible A B) ∧
      (∀ A ∈ T, (∀ B ∈ L, Compatible A B) → A ∈ L) := by
  classical
  let compatFams : Finset (Finset (Finset V)) :=
    T.powerset.filter (fun L => ∀ A ∈ L, ∀ B ∈ L, Compatible A B)
  have hne : compatFams.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset T, by simp⟩⟩
  rcases Finset.exists_max_image compatFams Finset.card hne with ⟨L, hLmem, hLmax⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hLmem
  refine ⟨L, hLmem.1, hLmem.2, ?_⟩
  intro A hAT hAcomp
  by_contra hAnL
  have hins_mem : insert A L ∈ compatFams := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset hAT hLmem.1, ?_⟩
    intro X hX Y hY
    rcases Finset.mem_insert.mp hX with rfl | hXL <;>
      rcases Finset.mem_insert.mp hY with rfl | hYL
    · exact compatible_iff.mpr (Or.inr (Or.inl Finset.Subset.rfl))
    · exact hAcomp Y hYL
    · exact compatible_symm (hAcomp X hXL)
    · exact hLmem.2 X hXL Y hYL
  have hle := hLmax (insert A L) hins_mem
  rw [Finset.card_insert_of_notMem hAnL] at hle
  omega

/-- Spanning lemma: if `T` is crossing-closed and `L ⊆ T` is a maximal pairwise-compatible
subfamily, then `{1_B : B ∈ L}` spans `{1_A : A ∈ T}` over `ℝ`. -/
lemma indVec_mem_span_maximal_compatible {T L : Finset (Finset V)}
    (hclosed : ∀ A ∈ T, ∀ B ∈ T, Crosses A B → A ∩ B ∈ T ∧ A ∪ B ∈ T)
    (hLT : L ⊆ T) (hLcomp : ∀ A ∈ L, ∀ B ∈ L, Compatible A B)
    (hLmax : ∀ A ∈ T, (∀ B ∈ L, Compatible A B) → A ∈ L) :
    ∀ A ∈ T, indVec A ∈ Submodule.span ℝ ((indVec '' (L : Set (Finset V)))) := by
  classical
  have haux : ∀ n : ℕ, ∀ A ∈ T, (L.filter (fun B => Crosses A B)).card ≤ n →
      indVec A ∈ Submodule.span ℝ (indVec '' (L : Set (Finset V))) := by
    intro n
    induction n with
    | zero =>
      intro A hAT hcard
      have hemp : L.filter (fun B => Crosses A B) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      have hcomp : ∀ B ∈ L, Compatible A B := by
        intro B hBL hcr
        have : B ∈ L.filter (fun B => Crosses A B) := Finset.mem_filter.mpr ⟨hBL, hcr⟩
        rw [hemp] at this
        exact Finset.notMem_empty B this
      exact Submodule.subset_span ⟨A, hLmax A hAT hcomp, rfl⟩
    | succ m ih =>
      intro A hAT hcard
      by_cases h0 : (L.filter (fun B => Crosses A B)).card = 0
      · exact ih A hAT (by omega)
      · rcases Finset.card_pos.mp (Nat.pos_of_ne_zero h0) with ⟨B, hBmem⟩
        rw [Finset.mem_filter] at hBmem
        rcases hBmem with ⟨hBL, hAB⟩
        have hclosedAB := hclosed A hAT B (hLT hBL) hAB
        have hsub_inter : L.filter (fun C => Crosses (A ∩ B) C) ⊆
            (L.filter (fun C => Crosses A C)).erase B := by
          intro C hC
          rw [Finset.mem_filter] at hC
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hC.1, ?_⟩⟩
          · intro hEq; subst hEq
            exact compatible_iff.mpr (Or.inr (Or.inl Finset.inter_subset_right)) hC.2
          · by_contra hCA
            have hCB : Compatible C B := hLcomp C hC.1 B hBL
            have := (compatible_inter_and_union hAB (compatible_symm hCA) hCB).1
            exact compatible_symm this hC.2
        have hsub_union : L.filter (fun C => Crosses (A ∪ B) C) ⊆
            (L.filter (fun C => Crosses A C)).erase B := by
          intro C hC
          rw [Finset.mem_filter] at hC
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨hC.1, ?_⟩⟩
          · intro hEq; subst hEq
            exact compatible_iff.mpr (Or.inr (Or.inr (Or.inl Finset.subset_union_right))) hC.2
          · by_contra hCA
            have hCB : Compatible C B := hLcomp C hC.1 B hBL
            have := (compatible_inter_and_union hAB (compatible_symm hCA) hCB).2
            exact compatible_symm this hC.2
        have hB_in : B ∈ L.filter (fun C => Crosses A C) := Finset.mem_filter.mpr ⟨hBL, hAB⟩
        have hcard_erase : ((L.filter (fun C => Crosses A C)).erase B).card ≤ m := by
          have := Finset.card_erase_add_one hB_in
          omega
        have h_inter := ih (A ∩ B) hclosedAB.1
          (le_trans (Finset.card_le_card hsub_inter) hcard_erase)
        have h_union := ih (A ∪ B) hclosedAB.2
          (le_trans (Finset.card_le_card hsub_union) hcard_erase)
        have h_B : indVec B ∈ Submodule.span ℝ (indVec '' (L : Set (Finset V))) :=
          Submodule.subset_span ⟨B, hBL, rfl⟩
        have h_eq : indVec A = indVec (A ∩ B) + indVec (A ∪ B) - indVec B := by
          ext v
          have hv := congrFun (indVec_add_eq A B) v
          simp only [Pi.add_apply, Pi.sub_apply] at hv ⊢
          linarith
        rw [h_eq]
        exact Submodule.sub_mem _ (Submodule.add_mem _ h_inter h_union) h_B
  intro A hAT
  exact haux L.card A hAT (Finset.card_filter_le _ _)

end CrossingLaminar

/-! ### Elementary full-rank vertex existence on bounded polyhedra -/

section VertexExistence

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

/-- Standard dot product on `V → ℝ`. -/
def vdot (u v : V → ℝ) : ℝ := ∑ w : V, u w * v w

omit [DecidableEq V] in
lemma vdot_add_left (u₁ u₂ v : V → ℝ) : vdot (u₁ + u₂) v = vdot u₁ v + vdot u₂ v := by
  simp [vdot, add_mul, Finset.sum_add_distrib]

omit [DecidableEq V] in
lemma vdot_add_right (u v₁ v₂ : V → ℝ) : vdot u (v₁ + v₂) = vdot u v₁ + vdot u v₂ := by
  simp [vdot, mul_add, Finset.sum_add_distrib]

omit [DecidableEq V] in
lemma vdot_smul_left (c : ℝ) (u v : V → ℝ) : vdot (c • u) v = c * vdot u v := by
  simp [vdot, mul_assoc, Finset.mul_sum]

omit [DecidableEq V] in
lemma vdot_smul_right (c : ℝ) (u v : V → ℝ) : vdot u (c • v) = c * vdot u v := by
  simp only [vdot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  ring

omit [DecidableEq V] in
/-- If a proper subspace `S < ⊤` of `V → ℝ` is given, there exists a nonzero vector `d : V → ℝ`
orthogonal to every vector in `S`. -/
lemma exists_nonzero_ortho_of_lt_top {S : Submodule ℝ (V → ℝ)} (hS : S < ⊤) :
    ∃ d : V → ℝ, d ≠ 0 ∧ ∀ u ∈ S, vdot u d = 0 := by
  let b := Module.finBasis ℝ S
  let L : (V → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ S) → ℝ) :=
    { toFun := fun d j => vdot (b j).1 d
      map_add' := fun d₁ d₂ => by funext j; exact vdot_add_right _ d₁ d₂
      map_smul' := fun c d => by funext j; simp [vdot_smul_right] }
  have hlt : Module.finrank ℝ (Fin (Module.finrank ℝ S) → ℝ) < Module.finrank ℝ (V → ℝ) := by
    rw [Module.finrank_fin_fun]
    have h1 := Submodule.finrank_lt_finrank_of_lt hS
    rw [finrank_top] at h1
    exact h1
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective L := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  rw [Submodule.ne_bot_iff] at hker
  rcases hker with ⟨d, hdker, hdne⟩
  refine ⟨d, hdne, ?_⟩
  intro u hu
  have hu_repr : (⟨u, hu⟩ : S) = ∑ j : Fin (Module.finrank ℝ S), (b.repr ⟨u, hu⟩ j) • b j :=
    (b.sum_repr ⟨u, hu⟩).symm
  have hu_eq : u = ∑ j : Fin (Module.finrank ℝ S), (b.repr ⟨u, hu⟩ j) • (b j).1 := by
    have hval : (⟨u, hu⟩ : S).1 = (∑ j : Fin (Module.finrank ℝ S), (b.repr ⟨u, hu⟩ j) • b j).1 :=
      congrArg Subtype.val hu_repr
    rw [Submodule.coe_sum] at hval
    simpa only [SetLike.val_smul] using hval
  rw [hu_eq]
  have hlin : ∀ (s : Finset (Fin (Module.finrank ℝ S))) (c : Fin (Module.finrank ℝ S) → ℝ),
      vdot (∑ j ∈ s, c j • (b j).1) d = ∑ j ∈ s, c j * vdot (b j).1 d := by
    intro s c
    induction s using Finset.induction with
    | empty => simp [vdot]
    | @insert j s' hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, vdot_add_left, vdot_smul_left, ih]
  rw [hlin]
  apply Finset.sum_eq_zero
  intro j _
  have hLj : L d j = 0 := congrFun (LinearMap.mem_ker.mp hdker) j
  dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk] at hLj
  rw [hLj, mul_zero]

omit [DecidableEq V] in
/-- On any nonempty bounded polyhedron `{x | ∀ i, ⟨a i, x⟩ ≤ b i}`, there exists a point `x`
whose tight constraints span `V → ℝ`. -/
lemma exists_full_rank_tight_point (a : ι → (V → ℝ)) (b : ι → ℝ)
    (x₀ : V → ℝ) (hx₀ : ∀ i, vdot (a i) x₀ ≤ b i)
    (M : ℝ) (hM : ∀ x : V → ℝ, (∀ i, vdot (a i) x ≤ b i) → ∀ v : V, |x v| ≤ M) :
    ∃ x : V → ℝ, (∀ i, vdot (a i) x ≤ b i) ∧
      Submodule.span ℝ {u : V → ℝ | ∃ i : ι, vdot (a i) x = b i ∧ a i = u} = ⊤ := by
  let tightSpan : (V → ℝ) → Submodule ℝ (V → ℝ) := fun x =>
    Submodule.span ℝ {u : V → ℝ | ∃ i : ι, vdot (a i) x = b i ∧ a i = u}
  have haux : ∀ k : ℕ, ∀ x : V → ℝ, (∀ i, vdot (a i) x ≤ b i) →
      Fintype.card V - Module.finrank ℝ (tightSpan x) ≤ k →
      ∃ y : V → ℝ, (∀ i, vdot (a i) y ≤ b i) ∧ tightSpan y = ⊤ := by
    intro k
    induction k with
    | zero =>
      intro x hx hk
      have hle : Module.finrank ℝ (tightSpan x) ≤ Fintype.card V := by
        simpa [Module.finrank_pi] using Submodule.finrank_le (tightSpan x)
      have heq : Module.finrank ℝ (tightSpan x) = Module.finrank ℝ (V → ℝ) := by
        rw [Module.finrank_pi]; omega
      exact ⟨x, hx, Submodule.eq_top_of_finrank_eq heq⟩
    | succ m ih =>
      intro x hx hk
      by_cases htop : tightSpan x = ⊤
      · exact ⟨x, hx, htop⟩
      · have hlt : tightSpan x < ⊤ := lt_top_iff_ne_top.mpr htop
        rcases exists_nonzero_ortho_of_lt_top hlt with ⟨d, hdne, hdortho⟩
        let J : Finset ι := Finset.univ.filter (fun i => 0 < vdot (a i) d)
        have hJne : J.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hnonpos : ∀ i : ι, vdot (a i) d ≤ 0 := by
            intro i
            by_contra hpos
            push Not at hpos
            have : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
            rw [hemp] at this
            exact Finset.notMem_empty i this
          have hv : ∃ v : V, d v ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hdne (funext hall)
          rcases hv with ⟨v, hdv⟩
          have habs : 0 < |d v| := abs_pos.mpr hdv
          let t : ℝ := (|M| + |x v| + 1) / |d v|
          have ht : 0 ≤ t := by positivity
          have hfeas : ∀ i, vdot (a i) (x + t • d) ≤ b i := by
            intro i
            rw [vdot_add_right, vdot_smul_right]
            have h1 := hx i
            have h2 := mul_nonpos_of_nonneg_of_nonpos ht (hnonpos i)
            linarith
          have hbd := hM (x + t • d) hfeas v
          have htri : t * |d v| - |x v| ≤ |x v + t * d v| := by
            have h1 := abs_sub_abs_le_abs_sub (t * d v) (-x v)
            simp only [sub_neg_eq_add, abs_neg, abs_mul, abs_of_nonneg ht] at h1
            rw [add_comm (t * d v) (x v)] at h1
            exact h1
          have htv : t * |d v| = |M| + |x v| + 1 := div_mul_cancel₀ _ (ne_of_gt habs)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbd
          have hMle : M ≤ |M| := le_abs_self M
          linarith
        -- Choose `j ∈ J` minimizing `(b i - vdot (a i) x) / vdot (a i) d`.
        let step : ι → ℝ := fun i => (b i - vdot (a i) x) / vdot (a i) d
        rcases Finset.exists_min_image J step hJne with ⟨j, hjJ, hjmin⟩
        have hjpos : 0 < vdot (a j) d := (Finset.mem_filter.mp hjJ).2
        have hstep_nonneg : 0 ≤ step j := by
          dsimp only [step]
          exact div_nonneg (sub_nonneg.mpr (hx j)) (le_of_lt hjpos)
        let x' : V → ℝ := x + step j • d
        have hx' : ∀ i, vdot (a i) x' ≤ b i := by
          intro i
          dsimp only [x']
          rw [vdot_add_right, vdot_smul_right]
          by_cases hiJ : i ∈ J
          · have hipos : 0 < vdot (a i) d := (Finset.mem_filter.mp hiJ).2
            have hle := hjmin i hiJ
            dsimp only [step] at hle
            have hmul : step j * vdot (a i) d ≤ b i - vdot (a i) x := by
              have := (le_div_iff₀ hipos).mp hle
              exact this
            linarith
          · have hnonpos : vdot (a i) d ≤ 0 := by
              by_contra hpos
              push Not at hpos
              exact hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
            have := mul_nonpos_of_nonneg_of_nonpos hstep_nonneg hnonpos
            linarith [hx i]
        have hsub : tightSpan x ≤ tightSpan x' := by
          apply Submodule.span_mono
          rintro u ⟨i, htight, rfl⟩
          refine ⟨i, ?_, rfl⟩
          dsimp only [x']
          rw [vdot_add_right, vdot_smul_right]
          have hortho : vdot (a i) d = 0 :=
            hdortho (a i) (Submodule.subset_span ⟨i, htight, rfl⟩)
          rw [hortho, mul_zero, add_zero, htight]
        have hj_tight : vdot (a j) x' = b j := by
          dsimp only [x', step]
          rw [vdot_add_right, vdot_smul_right, div_mul_cancel₀ _ (ne_of_gt hjpos)]
          ring
        have hj_in' : a j ∈ tightSpan x' := Submodule.subset_span ⟨j, hj_tight, rfl⟩
        have hj_notin : a j ∉ tightSpan x := fun hmem =>
          ne_of_gt hjpos (hdortho (a j) hmem)
        have hstrict : tightSpan x < tightSpan x' :=
          lt_of_le_of_ne hsub (fun hEq => hj_notin (hEq ▸ hj_in'))
        have hrank_lt : Module.finrank ℝ (tightSpan x) < Module.finrank ℝ (tightSpan x') :=
          Submodule.finrank_lt_finrank_of_lt hstrict
        exact ih x' hx' (by omega)
  exact haux (Fintype.card V) x₀ hx₀ (Nat.sub_le _ _)

end VertexExistence

/-! ### Total unimodularity of the union of two laminar families -/

section TotalUnimodularity

/-- If every column of an `n × n` integer matrix has entries in `{-1, 0, 1}` with at most
one `+1` and at most one `-1`, then `det M ∈ {-1, 0, 1}`. -/
lemma det_mem_neg_one_zero_one_of_col_bipartite :
    ∀ n : ℕ, ∀ M : Matrix (Fin n) (Fin n) ℤ,
      (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) →
      (∀ j i₁ i₂, M i₁ j = 1 → M i₂ j = 1 → i₁ = i₂) →
      (∀ j i₁ i₂, M i₁ j = -1 → M i₂ j = -1 → i₁ = i₂) →
      M.det = -1 ∨ M.det = 0 ∨ M.det = 1 := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _
    right; right
    simp
  | succ k ih =>
    intro M hent hpos1 hneg1
    -- Check if there is a column with at most one nonzero entry.
    by_cases hex : ∃ j : Fin (k + 1), ¬ ((∃ i, M i j = 1) ∧ (∃ i, M i j = -1))
    · rcases hex with ⟨j₀, hj₀⟩
      by_cases hzero : ∀ i, M i j₀ = 0
      · right; left
        exact Matrix.det_eq_zero_of_column_eq_zero j₀ hzero
      · push Not at hzero
        rcases hzero with ⟨i₀, hi₀⟩
        -- `i₀` is the unique nonzero entry in column `j₀`, and equals `1` or `-1`.
        have hval : M i₀ j₀ = 1 ∨ M i₀ j₀ = -1 := by
          rcases hent i₀ j₀ with h | h | h
          · exact Or.inr h
          · exact absurd h hi₀
          · exact Or.inl h
        have huniq : ∀ i : Fin (k + 1), i ≠ i₀ → M i j₀ = 0 := by
          intro i hine
          rcases hent i j₀ with h | h | h
          · rcases hval with h1 | hm1
            · exact absurd ⟨⟨i₀, h1⟩, ⟨i, h⟩⟩ hj₀
            · exact absurd (hneg1 j₀ i i₀ h hm1) hine
          · exact h
          · rcases hval with h1 | hm1
            · exact absurd (hpos1 j₀ i i₀ h h1) hine
            · exact absurd ⟨⟨i, h⟩, ⟨i₀, hm1⟩⟩ hj₀
        -- Expand `M.det` along column `j₀`.
        rw [Matrix.det_succ_column M j₀]
        have hsum : ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i.1 + j₀.1) * M i j₀ *
            (M.submatrix i.succAbove j₀.succAbove).det =
            (-1 : ℤ) ^ (i₀.1 + j₀.1) * M i₀ j₀ * (M.submatrix i₀.succAbove j₀.succAbove).det := by
          rw [Finset.sum_eq_single i₀]
          · intro i _ hine
            rw [huniq i hine, mul_zero, zero_mul]
          · intro hnot
            exact absurd (Finset.mem_univ i₀) hnot
        rw [hsum]
        let M' : Matrix (Fin k) (Fin k) ℤ := M.submatrix i₀.succAbove j₀.succAbove
        have hM' := ih M'
          (fun i j => hent _ _)
          (fun j i₁ i₂ h1 h2 => Fin.succAbove_right_injective (hpos1 _ _ _ h1 h2))
          (fun j i₁ i₂ h1 h2 => Fin.succAbove_right_injective (hneg1 _ _ _ h1 h2))
        have hsign : (-1 : ℤ) ^ (i₀.1 + j₀.1) = 1 ∨ (-1 : ℤ) ^ (i₀.1 + j₀.1) = -1 :=
          neg_one_pow_eq_or ℤ (i₀.1 + j₀.1)
        rcases hsign with hs | hs <;> rcases hval with hv | hv <;> rcases hM' with hd | hd | hd <;>
          simp [M', hs, hv, hd]
    · -- Every column has both a `+1` and a `-1`, so all rows sum to `0` and `det M = 0`.
      push Not at hex
      have hcolsum : ∀ j : Fin (k + 1), ∑ i : Fin (k + 1), M i j = 0 := by
        intro j
        rcases hex j with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
        have hne : i₁ ≠ i₂ := by
          intro hEq; rw [hEq, hi₂] at hi₁; omega
        have hrest : ∀ i : Fin (k + 1), i ≠ i₁ → i ≠ i₂ → M i j = 0 := by
          intro i h1 h2
          rcases hent i j with hm | h0 | hp
          · exact absurd (hneg1 j i i₂ hm hi₂) h2
          · exact h0
          · exact absurd (hpos1 j i i₁ hp hi₁) h1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        have hi₂_mem : i₂ ∈ (Finset.univ : Finset (Fin (k + 1))).erase i₁ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩
        rw [← Finset.add_sum_erase _ _ hi₂_mem]
        have h0 : ∑ i ∈ ((Finset.univ : Finset (Fin (k + 1))).erase i₁).erase i₂, M i j = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_erase, Finset.mem_erase] at hi
          exact hrest i hi.2.1 hi.1
        rw [h0, hi₁, hi₂]
        ring
      right; left
      -- Since `∑ i, M i = 0`, the rows are linearly dependent over `ℤ`, hence `det M = 0`.
      rw [← Matrix.det_transpose]
      have hmul : Mᵀ *ᵥ (fun _ => (1 : ℤ)) = 0 := by
        funext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_one, Pi.zero_apply]
        exact hcolsum j
      have hne : (fun _ : Fin (k + 1) => (1 : ℤ)) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      -- Multiply by `adjugate Mᵀ`: `det Mᵀ • 1 = 0`, so `det Mᵀ = 0`.
      have hadj := congrArg (fun v => Mᵀ.adjugate *ᵥ v) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
          Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
      have h0 := congrFun hadj 0
      simpa using h0

/-- Total unimodularity of the union of two laminar families on `V'`: if `f : Fin n → Finset V' × Bool`
is injective on each `Bool` side and each side forms a laminar family, then the incidence matrix
`Q i j = 1_{e j ∈ (f i).1}` has `det Q ∈ {-1, 0, 1}`. -/
lemma det_two_laminar_mem {V' : Type*} [Fintype V'] [DecidableEq V'] {n : ℕ}
    (e : Fin n ≃ V') (f : Fin n → Finset V' × Bool)
    (hinj : ∀ i j, (f i).2 = (f j).2 → (f i).1 = (f j).1 → i = j)
    (hlam : ∀ b : Bool, IsLaminar ((Finset.univ.filter (fun i => (f i).2 = b)).image (fun i => (f i).1))) :
    let Q : Matrix (Fin n) (Fin n) ℤ := fun i j => if e j ∈ (f i).1 then 1 else 0
    Q.det = -1 ∨ Q.det = 0 ∨ Q.det = 1 := by
  intro Q
  classical
  -- Maximal proper child relation on each laminar side.
  let isChild : Fin n → Fin n → Prop := fun j i =>
    (f j).2 = (f i).2 ∧ (f j).1 ⊂ (f i).1 ∧
    ∀ k : Fin n, (f k).2 = (f i).2 → (f j).1 ⊂ (f k).1 → ¬ (f k).1 ⊂ (f i).1
  let sgn : Bool → ℤ := fun b => if b then -1 else 1
  let U : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j =>
    if j = i then sgn (f i).2
    else if isChild j i then -sgn (f i).2
    else 0
  have hU_apply : ∀ i j, U i j = if j = i then sgn (f i).2
      else if isChild j i then -sgn (f i).2 else 0 := fun _ _ => rfl
  -- First compute `|det U| = 1` by sorting indices by cardinality of `(f i).1`.
  let perm : Fin n ≃ Fin n := Tuple.sort (fun i : Fin n => (f i).1.card)
  have hU_tri : (U.submatrix perm perm).IsLowerTriangular := by
    intro a b hab
    change a < b at hab
    rw [Matrix.submatrix_apply, hU_apply]
    have hne : perm b ≠ perm a := fun h => ne_of_lt hab (perm.injective h).symm
    have hnot_child : ¬ isChild (perm b) (perm a) := by
      rintro ⟨_, hssub, _⟩
      have hcard_lt : (f (perm b)).1.card < (f (perm a)).1.card := Finset.card_lt_card hssub
      have hmono : (f (perm a)).1.card ≤ (f (perm b)).1.card :=
        Tuple.monotone_sort (fun i : Fin n => (f i).1.card) (le_of_lt hab)
      omega
    simp [hne, hnot_child]
  have hdetU_eq : U.det = ∏ a : Fin n, sgn (f (perm a)).2 := by
    have h1 : (U.submatrix perm perm).det = U.det := Matrix.det_submatrix_equiv_self perm U
    rw [← h1, Matrix.det_of_isLowerTriangular _ hU_tri]
    apply Finset.prod_congr rfl
    intro a _
    rw [Matrix.submatrix_apply, hU_apply]
    simp
  have hdetU_pm : U.det = -1 ∨ U.det = 1 := by
    rw [hdetU_eq]
    have hprod : ∀ s : Finset (Fin n),
        (∏ a ∈ s, sgn (f (perm a)).2) = -1 ∨ (∏ a ∈ s, sgn (f (perm a)).2) = 1 := by
      intro s
      induction s using Finset.induction with
      | empty => right; simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have hs : sgn (f (perm a)).2 = -1 ∨ sgn (f (perm a)).2 = 1 := by
          cases (f (perm a)).2 <;> simp [sgn]
        rcases hs with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
    exact hprod Finset.univ
  -- Next compute `Q' := U * Q` and verify its column property!
  let Q' : Matrix (Fin n) (Fin n) ℤ := U * Q
  -- Key characterization of `Q' i j`: nonzero iff `(f i).1` is the minimal set on side `(f i).2` containing `e j`.
  have hQ'_entry : ∀ i j : Fin n,
      Q' i j = if e j ∈ (f i).1 ∧ ∀ k : Fin n, (f k).2 = (f i).2 → e j ∈ (f k).1 → (f i).1 ⊆ (f k).1
               then sgn (f i).2 else 0 := by
    intro i j
    have hmul : Q' i j = sgn (f i).2 * (Q i j - ∑ k ∈ Finset.univ.filter (fun k => isChild k i), Q k j) := by
      change (U * Q) i j = _
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hU_apply]
      simp only [↓reduceIte]
      have hrest : ∑ x ∈ Finset.univ.erase i, U i x * Q x j =
          ∑ x ∈ Finset.univ.filter (fun k => isChild k i), (-sgn (f i).2) * Q x j := by
        have hsub : Finset.univ.filter (fun k => isChild k i) ⊆ Finset.univ.erase i := by
          intro k hk
          rw [Finset.mem_filter] at hk
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩
          intro hEq; subst hEq; exact hk.2.2.1.ne rfl
        rw [← Finset.sum_subset hsub]
        · apply Finset.sum_congr rfl
          intro k hk
          have hne : k ≠ i := Finset.ne_of_mem_erase (hsub hk)
          have hch : isChild k i := (Finset.mem_filter.mp hk).2
          rw [hU_apply]; simp [hne, hch]
        · intro k hk hnot
          have hne : k ≠ i := Finset.ne_of_mem_erase hk
          have hnc : ¬ isChild k i := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
          rw [hU_apply]; simp [hne, hnc]
      rw [hrest, ← Finset.mul_sum]
      ring
    rw [hmul]
    -- Show that among `k` with `isChild k i`, AT MOST ONE contains `e j`, and one does iff
    -- there exists a proper subset `(f k).1 ⊂ (f i).1` on the same side containing `e j`.
    have hchild_disj : ∀ k₁ k₂ : Fin n, isChild k₁ i → isChild k₂ i → k₁ ≠ k₂ →
        Disjoint (f k₁).1 (f k₂).1 := by
      intro k₁ k₂ hc₁ hc₂ hne
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne_int
      have hnon : ((f k₁).1 ∩ (f k₂).1).Nonempty := Finset.ne_empty_iff_nonempty.mp hne_int
      have hk₁_mem : (f k₁).1 ∈ (Finset.univ.filter (fun k => (f k).2 = (f i).2)).image (fun k => (f k).1) :=
        Finset.mem_image.mpr ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁.1⟩, rfl⟩
      have hk₂_mem : (f k₂).1 ∈ (Finset.univ.filter (fun k => (f k).2 = (f i).2)).image (fun k => (f k).1) :=
        Finset.mem_image.mpr ⟨k₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₂.1⟩, rfl⟩
      rcases hlam (f i).2 _ hk₁_mem _ hk₂_mem hnon with h12 | h21
      · by_cases hEq : (f k₁).1 = (f k₂).1
        · exact hne (hinj k₁ k₂ (hc₁.1.trans hc₂.1.symm) hEq)
        · exact hc₁.2.2 k₂ hc₂.1 (lt_of_le_of_ne h12 hEq) hc₂.2.1
      · by_cases hEq : (f k₂).1 = (f k₁).1
        · exact hne (hinj k₁ k₂ (hc₁.1.trans hc₂.1.symm) hEq.symm)
        · exact hc₂.2.2 k₁ hc₁.1 (lt_of_le_of_ne h21 hEq) hc₁.2.1
    have hQij_def : ∀ k : Fin n, Q k j = if e j ∈ (f k).1 then 1 else 0 := fun _ => rfl
    by_cases hmem : e j ∈ (f i).1
    · by_cases hmin : ∀ k : Fin n, (f k).2 = (f i).2 → e j ∈ (f k).1 → (f i).1 ⊆ (f k).1
      · -- No child of `i` contains `e j`, so the sum is 0 and `Q i j = 1`.
        have hsum0 : ∑ k ∈ Finset.univ.filter (fun k => isChild k i), Q k j = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hch : isChild k i := (Finset.mem_filter.mp hk).2
          have hnot : e j ∉ (f k).1 := by
            intro hkj
            exact hch.2.1.not_subset (hmin k hch.1 hkj)
          rw [hQij_def]; simp [hnot]
        have hQij : Q i j = 1 := by rw [hQij_def]; simp [hmem]
        rw [hQij, hsum0, sub_zero, mul_one]
        split_ifs with hc
        · rfl
        · exact absurd ⟨hmem, hmin⟩ hc
      · -- Some `k` on the same side has `e j ∈ (f k).1` and `¬ (f i).1 ⊆ (f k).1`.
        have hex_prop : ∃ k : Fin n, (f k).2 = (f i).2 ∧ e j ∈ (f k).1 ∧ (f k).1 ⊂ (f i).1 := by
          push Not at hmin
          rcases hmin with ⟨k, hkb, hkj, hnotsub⟩
          have hk_mem : (f k).1 ∈ (Finset.univ.filter (fun l => (f l).2 = (f i).2)).image (fun l => (f l).1) :=
            Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkb⟩, rfl⟩
          have hi_mem : (f i).1 ∈ (Finset.univ.filter (fun l => (f l).2 = (f i).2)).image (fun l => (f l).1) :=
            Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
          have hnon : ((f k).1 ∩ (f i).1).Nonempty := ⟨e j, Finset.mem_inter.mpr ⟨hkj, hmem⟩⟩
          rcases hlam (f i).2 _ hk_mem _ hi_mem hnon with hki | hik
          · refine ⟨k, hkb, hkj, lt_of_le_of_ne hki ?_⟩
            intro hEq; exact hnotsub (hEq ▸ Finset.Subset.rfl)
          · exact absurd hik hnotsub
        let cands : Finset (Fin n) :=
          Finset.univ.filter (fun k => (f k).2 = (f i).2 ∧ e j ∈ (f k).1 ∧ (f k).1 ⊂ (f i).1)
        rcases hex_prop with ⟨k₁, hk₁⟩
        have hcands_ne : cands.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁⟩⟩
        rcases Finset.exists_max_image cands (fun k => (f k).1.card) hcands_ne with ⟨k₀, hk₀mem, hk₀max⟩
        rw [Finset.mem_filter] at hk₀mem
        rcases hk₀mem.2 with ⟨hk₀b, hk₀j, hk₀ssub⟩
        have hk₀_child : isChild k₀ i := by
          refine ⟨hk₀b, hk₀ssub, ?_⟩
          intro l hlb hk₀l hli
          have hl_mem : l ∈ cands := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hlb, hk₀l.subset hk₀j, hli⟩
          have hle := hk₀max l hl_mem
          have hlt := Finset.card_lt_card hk₀l
          omega
        have hk₀_in_filt : k₀ ∈ Finset.univ.filter (fun k => isChild k i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_child⟩
        have hsum1 : ∑ k ∈ Finset.univ.filter (fun k => isChild k i), Q k j = 1 := by
          rw [Finset.sum_eq_single_of_mem k₀ hk₀_in_filt]
          · rw [hQij_def]; simp [hk₀j]
          · intro k hk hkne
            have hch : isChild k i := (Finset.mem_filter.mp hk).2
            have hdisj := hchild_disj k k₀ hch hk₀_child hkne
            have hnot : e j ∉ (f k).1 := fun h => Finset.disjoint_left.mp hdisj h hk₀j
            rw [hQij_def]; simp [hnot]
        have hQij : Q i j = 1 := by rw [hQij_def]; simp [hmem]
        have hnotc : ¬ (e j ∈ (f i).1 ∧ ∀ k : Fin n, (f k).2 = (f i).2 → e j ∈ (f k).1 → (f i).1 ⊆ (f k).1) :=
          fun h => hmin h.2
        rw [hQij, hsum1, sub_self, mul_zero]
        simp [hnotc]
    · -- `e j ∉ (f i).1`, so no child contains `e j` either, and `Q i j = 0`.
      have hsum0 : ∑ k ∈ Finset.univ.filter (fun k => isChild k i), Q k j = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hch : isChild k i := (Finset.mem_filter.mp hk).2
        have hnot : e j ∉ (f k).1 := fun h => hmem (hch.2.1.subset h)
        rw [hQij_def]; simp [hnot]
      have hQij : Q i j = 0 := by rw [hQij_def]; simp [hmem]
      have hnotc : ¬ (e j ∈ (f i).1 ∧ ∀ k : Fin n, (f k).2 = (f i).2 → e j ∈ (f k).1 → (f i).1 ⊆ (f k).1) :=
        fun h => hmem h.1
      rw [hQij, hsum0, sub_zero, mul_zero]
      simp [hnotc]
  -- Verify `Q'` satisfies the column hypotheses of `det_mem_neg_one_zero_one_of_col_bipartite`.
  have hQ'_det : Q'.det = -1 ∨ Q'.det = 0 ∨ Q'.det = 1 := by
    apply det_mem_neg_one_zero_one_of_col_bipartite n Q'
    · intro i j
      rw [hQ'_entry i j]
      split_ifs
      · cases (f i).2 <;> simp [sgn]
      · simp
    · intro j i₁ i₂ h1 h2
      rw [hQ'_entry i₁ j] at h1
      rw [hQ'_entry i₂ j] at h2
      split_ifs at h1 with hc₁
      · split_ifs at h2 with hc₂
        · have hb₁ : (f i₁).2 = false := by cases hb : (f i₁).2 <;> simp [sgn, hb] at h1 ⊢
          have hb₂ : (f i₂).2 = false := by cases hb : (f i₂).2 <;> simp [sgn, hb] at h2 ⊢
          have h12 : (f i₁).1 ⊆ (f i₂).1 := hc₁.2 i₂ (hb₂.trans hb₁.symm) hc₂.1
          have h21 : (f i₂).1 ⊆ (f i₁).1 := hc₂.2 i₁ (hb₁.trans hb₂.symm) hc₁.1
          exact hinj i₁ i₂ (hb₁.trans hb₂.symm) (Finset.Subset.antisymm h12 h21)
        · omega
      · omega
    · intro j i₁ i₂ h1 h2
      rw [hQ'_entry i₁ j] at h1
      rw [hQ'_entry i₂ j] at h2
      split_ifs at h1 with hc₁
      split_ifs at h2 with hc₂
      have hb₁ : (f i₁).2 = true := by cases hb : (f i₁).2 <;> simp [sgn, hb] at h1 ⊢
      have hb₂ : (f i₂).2 = true := by cases hb : (f i₂).2 <;> simp [sgn, hb] at h2 ⊢
      have h12 : (f i₁).1 ⊆ (f i₂).1 := hc₁.2 i₂ (hb₂.trans hb₁.symm) hc₂.1
      have h21 : (f i₂).1 ⊆ (f i₁).1 := hc₂.2 i₁ (hb₁.trans hb₂.symm) hc₁.1
      exact hinj i₁ i₂ (hb₁.trans hb₂.symm) (Finset.Subset.antisymm h12 h21)
  have hdet_mul : Q'.det = U.det * Q.det := Matrix.det_mul U Q
  rw [hdet_mul] at hQ'_det
  rcases hdetU_pm with hU | hU <;> rw [hU] at hQ'_det <;> rcases hQ'_det with hQ' | hQ' | hQ'
  · right; right; linarith
  · right; left; linarith
  · left; linarith
  · left; linarith
  · right; left; linarith
  · right; right; linarith

end TotalUnimodularity

/-! ### Lemma 6.1: Unimodular vertex integrality -/

section Lemma61

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Helper: fold a subset `A ⊆ V` into `V' = {v : V // v ≠ r}` by complementing if `r ∈ A`. -/
def foldRoot (r : V) (A : Finset V) : Finset {v : V // v ≠ r} :=
  Finset.univ.filter (fun v => if r ∈ A then v.1 ∉ A else v.1 ∈ A)

lemma foldRoot_sign_sum (r : V) (A : Finset V) (x : V → ℝ) (hsum : ∑ v : V, x v = 0) :
    ∑ v ∈ A, x v = (if r ∈ A then (-1 : ℝ) else 1) * ∑ v ∈ foldRoot r A, x v.1 := by
  by_cases hr : r ∈ A
  · simp only [hr, ↓reduceIte, neg_one_mul]
    have hcomp : ∑ v ∈ A, x v + ∑ v ∈ Aᶜ, x v = 0 := by
      rw [Finset.sum_add_sum_compl, hsum]
    have hAc : ∑ v ∈ Aᶜ, x v = ∑ v ∈ foldRoot r A, x v.1 := by
      refine Finset.sum_bij (fun v hv => ⟨v, fun h => (Finset.mem_compl.mp hv) (h ▸ hr)⟩)
        ?_ ?_ ?_ ?_
      · intro v hv
        simp [foldRoot, hr, Finset.mem_compl.mp hv]
      · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
      · intro v hv
        simp only [foldRoot, hr, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact ⟨v.1, Finset.mem_compl.mpr hv, rfl⟩
      · intro _ _; rfl
    linarith
  · simp only [hr, ↓reduceIte, one_mul]
    refine Finset.sum_bij (fun v hv => ⟨v, fun h => hr (h ▸ hv)⟩) ?_ ?_ ?_ ?_
    · intro v hv
      simp [foldRoot, hr, hv]
    · intro v₁ _ v₂ _ h; exact congrArg Subtype.val h
    · intro v hv
      simp only [foldRoot, hr, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨v.1, hv, rfl⟩
    · intro _ _; rfl

lemma foldRoot_laminar_of_compatible (r : V) {A B : Finset V} (hcomp : Compatible A B) :
    ((foldRoot r A ∩ foldRoot r B).Nonempty) → foldRoot r A ⊆ foldRoot r B ∨ foldRoot r B ⊆ foldRoot r A := by
  let A' : Finset V := if r ∈ A then Aᶜ else A
  let B' : Finset V := if r ∈ B then Bᶜ else B
  have hrA' : r ∉ A' := by dsimp only [A']; split_ifs with h <;> simp [h]
  have hrB' : r ∉ B' := by dsimp only [B']; split_ifs with h <;> simp [h]
  have hcomp' : Compatible A' B' := by
    dsimp only [A', B']
    split_ifs <;> simp [compatible_compl_left, compatible_compl_right, hcomp]
  have hmemA : ∀ v : {v : V // v ≠ r}, v ∈ foldRoot r A ↔ v.1 ∈ A' := by
    intro v; dsimp only [foldRoot, A']; split_ifs <;> simp
  have hmemB : ∀ v : {v : V // v ≠ r}, v ∈ foldRoot r B ↔ v.1 ∈ B' := by
    intro v; dsimp only [foldRoot, B']; split_ifs <;> simp
  rintro ⟨w, hw⟩
  rw [Finset.mem_inter, hmemA, hmemB] at hw
  rw [compatible_iff] at hcomp'
  rcases hcomp' with hdisj | hAB | hBA | huniv
  · exact absurd hw.2 (Finset.disjoint_left.mp hdisj hw.1)
  · left; intro v hv; exact (hmemB v).mpr (hAB ((hmemA v).mp hv))
  · right; intro v hv; exact (hmemA v).mpr (hBA ((hmemB v).mp hv))
  · exfalso
    have hr_in : r ∈ A' ∪ B' := huniv.symm ▸ Finset.mem_univ r
    rcases Finset.mem_union.mp hr_in with h1 | h2
    · exact hrA' h1
    · exact hrB' h2

/-- Lemma 6.1 (Unimodular vertex integrality): if `C₁, C₂` are crossing families of shores on `V`
with integer-valued crossing-modular functions `f₁, f₂`, and the system `x(V) = 0`,
`x(U) ≤ f₁(U)` (`U ∈ C₁`), `x(W) ≤ f₂(W)` (`W ∈ C₂`) admits a real solution `x'`, then it admits
an integral solution `x : V → ℤ`. -/
theorem lem_unimodular_vertex
    (C₁ C₂ : Finset (Finset V)) (f₁ f₂ : Finset V → ℤ)
    (hC₁ : IsCrossingFamily C₁) (hC₂ : IsCrossingFamily C₂)
    (hf₁ : IsCrossingModular C₁ f₁) (hf₂ : IsCrossingModular C₂ f₂)
    (x' : V → ℝ) (hsum' : ∑ v : V, x' v = 0)
    (hx₁' : ∀ U ∈ C₁, ∑ v ∈ U, x' v ≤ f₁ U)
    (hx₂' : ∀ W ∈ C₂, ∑ v ∈ W, x' v ≤ f₂ W) :
    ∃ x : V → ℤ, (∑ v : V, x v = 0) ∧
      (∀ U ∈ C₁, ∑ v ∈ U, x v ≤ f₁ U) ∧
      (∀ W ∈ C₂, ∑ v ∈ W, x v ≤ f₂ W) := by
  classical
  by_cases hEmpty : IsEmpty V
  · refine ⟨0, by simp, ?_, ?_⟩
    · intro U hU; rcases (hC₁.1 U hU).1 with ⟨v, _⟩; exact isEmptyElim v
    · intro W hW; rcases (hC₂.1 W hW).1 with ⟨v, _⟩; exact isEmptyElim v
  have hNonempty : Nonempty V := not_isEmpty_iff.mp hEmpty
  obtain ⟨r⟩ := hNonempty
  -- Choose integer box bound `M ≥ max_v |x' v|`.
  let M : ℕ := Finset.univ.sup (fun v : V => Nat.ceil |x' v|)
  have hx'_box : ∀ v : V, |x' v| ≤ (M : ℝ) := by
    intro v
    have h1 : |x' v| ≤ (Nat.ceil |x' v| : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil |x' v| ≤ M := Finset.le_sup (f := fun w : V => Nat.ceil |x' w|) (Finset.mem_univ v)
    exact le_trans h1 (Nat.cast_le.mpr h2)
  -- Index all inequalities in a finite sum type:
  -- `Sum.inl (Sum.inl ())` : `x(V) ≤ 0`
  -- `Sum.inl (Sum.inr ())` : `-x(V) ≤ 0`
  -- `Sum.inr (Sum.inl (v, false))` : `x_v ≤ M`
  -- `Sum.inr (Sum.inl (v, true))`  : `-x_v ≤ M`
  -- `Sum.inr (Sum.inr (Sum.inl U))` : `x(U) ≤ f₁(U)` for `U ∈ C₁`
  -- `Sum.inr (Sum.inr (Sum.inr W))` : `x(W) ≤ f₂(W)` for `W ∈ C₂`
  let ι := (Unit ⊕ Unit) ⊕ ((V × Bool) ⊕ ({U : Finset V // U ∈ C₁} ⊕ {W : Finset V // W ∈ C₂}))
  let a : ι → (V → ℝ) := fun idx =>
    match idx with
    | Sum.inl (Sum.inl ()) => fun _ => 1
    | Sum.inl (Sum.inr ()) => fun _ => -1
    | Sum.inr (Sum.inl (v, false)) => fun w => if w = v then 1 else 0
    | Sum.inr (Sum.inl (v, true)) => fun w => if w = v then -1 else 0
    | Sum.inr (Sum.inr (Sum.inl U)) => indVec U.1
    | Sum.inr (Sum.inr (Sum.inr W)) => indVec W.1
  let b : ι → ℝ := fun idx =>
    match idx with
    | Sum.inl (Sum.inl ()) => 0
    | Sum.inl (Sum.inr ()) => 0
    | Sum.inr (Sum.inl (_, _)) => (M : ℝ)
    | Sum.inr (Sum.inr (Sum.inl U)) => (f₁ U.1 : ℝ)
    | Sum.inr (Sum.inr (Sum.inr W)) => (f₂ W.1 : ℝ)
  have hvdot_ind : ∀ (S : Finset V) (y : V → ℝ), vdot (indVec S) y = ∑ v ∈ S, y v := by
    intro S y
    simp only [vdot, indVec, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  have hx'_feas : ∀ i : ι, vdot (a i) x' ≤ b i := by
    rintro ((⟨⟩ | ⟨⟩) | (⟨v, s⟩ | (U | W)))
    · simpa [a, b, vdot] using le_of_eq hsum'
    · simpa [a, b, vdot, neg_one_mul] using le_of_eq (neg_eq_zero.mpr hsum')
    · cases s
      · have h : vdot (a (Sum.inr (Sum.inl (v, false)))) x' = x' v := by
          simp [a, vdot]
        rw [h]; exact le_trans (le_abs_self _) (hx'_box v)
      · have h : vdot (a (Sum.inr (Sum.inl (v, true)))) x' = -x' v := by
          simp [a, vdot]
        rw [h]; exact le_trans (neg_le_abs _) (hx'_box v)
    · dsimp only [a, b]; rw [hvdot_ind]; exact hx₁' U.1 U.2
    · dsimp only [a, b]; rw [hvdot_ind]; exact hx₂' W.1 W.2
  have hbounded : ∀ y : V → ℝ, (∀ i : ι, vdot (a i) y ≤ b i) → ∀ v : V, |y v| ≤ (M : ℝ) := by
    intro y hy v
    have h1 := hy (Sum.inr (Sum.inl (v, false)))
    have h2 := hy (Sum.inr (Sum.inl (v, true)))
    simp only [a, b, vdot, ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h1 h2
    exact abs_le.mpr ⟨by linarith, h1⟩
  rcases exists_full_rank_tight_point a b x' hx'_feas (M : ℝ) hbounded with ⟨x, hxfeas, hxspan⟩
  have hsum_x : ∑ v : V, x v = 0 := by
    have h1 := hxfeas (Sum.inl (Sum.inl ()))
    have h2 := hxfeas (Sum.inl (Sum.inr ()))
    simp only [a, b, vdot, one_mul, neg_one_mul, Finset.sum_neg_distrib] at h1 h2
    linarith
  have hx₁ : ∀ U ∈ C₁, ∑ v ∈ U, x v ≤ f₁ U := fun U hU => by
    have := hxfeas (Sum.inr (Sum.inr (Sum.inl ⟨U, hU⟩)))
    dsimp only [a, b] at this; rwa [hvdot_ind] at this
  have hx₂ : ∀ W ∈ C₂, ∑ v ∈ W, x v ≤ f₂ W := fun W hW => by
    have := hxfeas (Sum.inr (Sum.inr (Sum.inr ⟨W, hW⟩)))
    dsimp only [a, b] at this; rwa [hvdot_ind] at this
  -- Tight families in `C₁` and `C₂` are crossing-closed.
  let T₁ : Finset (Finset V) := C₁.filter (fun U => ∑ v ∈ U, x v = (f₁ U : ℝ))
  let T₂ : Finset (Finset V) := C₂.filter (fun W => ∑ v ∈ W, x v = (f₂ W : ℝ))
  have hT₁_closed : ∀ A ∈ T₁, ∀ B ∈ T₁, Crosses A B → A ∩ B ∈ T₁ ∧ A ∪ B ∈ T₁ := by
    intro A hA B hB hcr
    rw [Finset.mem_filter] at hA hB
    have hAB := hC₁.2 A hA.1 B hB.1 hcr
    have hmod := hf₁ A hA.1 B hB.1 hcr
    have hsum_mod : (∑ v ∈ A, x v) + (∑ v ∈ B, x v) =
        (∑ v ∈ A ∩ B, x v) + (∑ v ∈ A ∪ B, x v) :=
      (Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := x)).symm.trans (add_comm _ _)
    have hle1 := hx₁ (A ∩ B) hAB.1
    have hle2 := hx₁ (A ∪ B) hAB.2
    have hmodR : (f₁ A : ℝ) + (f₁ B : ℝ) = (f₁ (A ∩ B) : ℝ) + (f₁ (A ∪ B) : ℝ) := by
      exact_mod_cast hmod
    refine ⟨Finset.mem_filter.mpr ⟨hAB.1, by linarith⟩,
            Finset.mem_filter.mpr ⟨hAB.2, by linarith⟩⟩
  have hT₂_closed : ∀ A ∈ T₂, ∀ B ∈ T₂, Crosses A B → A ∩ B ∈ T₂ ∧ A ∪ B ∈ T₂ := by
    intro A hA B hB hcr
    rw [Finset.mem_filter] at hA hB
    have hAB := hC₂.2 A hA.1 B hB.1 hcr
    have hmod := hf₂ A hA.1 B hB.1 hcr
    have hsum_mod : (∑ v ∈ A, x v) + (∑ v ∈ B, x v) =
        (∑ v ∈ A ∩ B, x v) + (∑ v ∈ A ∪ B, x v) :=
      (Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := x)).symm.trans (add_comm _ _)
    have hle1 := hx₂ (A ∩ B) hAB.1
    have hle2 := hx₂ (A ∪ B) hAB.2
    have hmodR : (f₂ A : ℝ) + (f₂ B : ℝ) = (f₂ (A ∩ B) : ℝ) + (f₂ (A ∪ B) : ℝ) := by
      exact_mod_cast hmod
    refine ⟨Finset.mem_filter.mpr ⟨hAB.1, by linarith⟩,
            Finset.mem_filter.mpr ⟨hAB.2, by linarith⟩⟩
  rcases exists_maximal_compatible_subfamily T₁ with ⟨L₁, hL₁T, hL₁comp, hL₁max⟩
  rcases exists_maximal_compatible_subfamily T₂ with ⟨L₂, hL₂T, hL₂comp, hL₂max⟩
  -- Eliminate `x_r = -∑_{v ∈ V'} x_v` by projecting vectors `u : V → ℝ` to `proj u v' := u v'.1 - u r`.
  let V' := {v : V // v ≠ r}
  let proj : (V → ℝ) →ₗ[ℝ] (V' → ℝ) :=
    { toFun := fun u v => u v.1 - u r
      map_add' := fun u₁ u₂ => by funext v; simp; ring
      map_smul' := fun c u => by funext v; simp; ring }
  have hproj_surj : Function.Surjective proj := by
    intro w
    refine ⟨fun v => if h : v = r then 0 else w ⟨v, h⟩, ?_⟩
    funext v
    simp [proj, v.2]
  have hproj_ind : ∀ A : Finset V,
      proj (indVec A) = (if r ∈ A then (-1 : ℝ) else 1) • indVec (foldRoot r A) := by
    intro A
    funext v
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, indVec, Pi.smul_apply, smul_eq_mul,
      foldRoot, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hrA : r ∈ A <;> by_cases hvA : v.1 ∈ A <;> simp [hrA, hvA]
  -- Define folded laminar families on `V'`:
  -- `L₁'` includes folded `L₁`, tight box singletons `{v}` (`v ∈ V'`), and `univ` if `|x r| = M`.
  let boxV' : Finset (Finset V') :=
    (Finset.univ.filter (fun v : V' => x v.1 = (M : ℝ) ∨ x v.1 = -(M : ℝ))).image (fun v => {v})
  let boxR : Finset (Finset V') :=
    if x r = (M : ℝ) ∨ x r = -(M : ℝ) then {Finset.univ} else ∅
  let L₁' : Finset (Finset V') := (L₁.image (foldRoot r)) ∪ boxV' ∪ boxR
  let L₂' : Finset (Finset V') := L₂.image (foldRoot r)
  have hL₁'_lam : IsLaminar L₁' := by
    intro S hS T hT hnon
    have hmem_cases : ∀ X ∈ L₁', (∃ A ∈ L₁, foldRoot r A = X) ∨
        (∃ v : V', X = {v}) ∨ X = Finset.univ := by
      intro X hX
      simp only [L₁', Finset.mem_union, Finset.mem_image, boxV', boxR] at hX
      rcases hX with (⟨A, hAL, rfl⟩ | ⟨v, _, rfl⟩) | hR
      · exact Or.inl ⟨A, hAL, rfl⟩
      · exact Or.inr (Or.inl ⟨v, rfl⟩)
      · split_ifs at hR
        · exact Or.inr (Or.inr (Finset.mem_singleton.mp hR))
        · exact absurd hR (Finset.notMem_empty _)
    rcases hmem_cases S hS with ⟨A, hAL, rfl⟩ | ⟨v, rfl⟩ | rfl
    · rcases hmem_cases T hT with ⟨B, hBL, rfl⟩ | ⟨w, rfl⟩ | rfl
      · exact foldRoot_laminar_of_compatible r (hL₁comp A hAL B hBL) hnon
      · right
        rcases hnon with ⟨z, hz⟩
        rw [Finset.mem_inter, Finset.mem_singleton] at hz
        rw [← hz.2]; exact Finset.singleton_subset_iff.mpr hz.1
      · left; exact Finset.subset_univ _
    · left
      rcases hnon with ⟨z, hz⟩
      rw [Finset.mem_inter, Finset.mem_singleton] at hz
      rw [← hz.1]; exact Finset.singleton_subset_iff.mpr hz.2
    · right; exact Finset.subset_univ _
  have hL₂'_lam : IsLaminar L₂' := by
    intro S hS T hT hnon
    rcases Finset.mem_image.mp hS with ⟨A, hAL, rfl⟩
    rcases Finset.mem_image.mp hT with ⟨B, hBL, rfl⟩
    exact foldRoot_laminar_of_compatible r (hL₂comp A hAL B hBL) hnon
  -- Every set `S ∈ L₁'` and `S ∈ L₂'` has integer sum `∑ v ∈ S, x v.1 ∈ ℤ`!
  have hL₁'_int : ∀ S ∈ L₁', ∃ d : ℤ, ∑ v ∈ S, x v.1 = (d : ℝ) := by
    intro S hS
    simp only [L₁', Finset.mem_union, Finset.mem_image, boxV', boxR] at hS
    rcases hS with (⟨A, hAL, rfl⟩ | ⟨v, hv, rfl⟩) | hR
    · have hAT := hL₁T hAL
      rw [Finset.mem_filter] at hAT
      have hfold := foldRoot_sign_sum r A x hsum_x
      rw [hAT.2] at hfold
      by_cases hrA : r ∈ A
      · refine ⟨-f₁ A, ?_⟩
        simp only [hrA, ↓reduceIte, neg_one_mul] at hfold
        push_cast; linarith
      · refine ⟨f₁ A, ?_⟩
        simp only [hrA, ↓reduceIte, one_mul] at hfold
        exact hfold.symm
    · rw [Finset.mem_filter] at hv
      rcases hv.2 with hp | hm
      · exact ⟨(M : ℤ), by simp [hp]⟩
      · exact ⟨-(M : ℤ), by simp [hm]⟩
    · split_ifs at hR with hrM
      · rw [Finset.mem_singleton.mp hR]
        have hsumV' : ∑ v : V', x v.1 = -x r := by
          have h1 : x r + ∑ v : V', x v.1 = ∑ v : V, x v := by
            rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ r)]
            congr 1
            refine Finset.sum_bij (fun v _ => v.1) ?_ ?_ ?_ ?_
            · intro v _; exact Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩
            · intro v₁ _ v₂ _ h; exact Subtype.ext h
            · intro v hv; exact ⟨⟨v, Finset.ne_of_mem_erase hv⟩, Finset.mem_univ _, rfl⟩
            · intro _ _; rfl
          linarith
        rcases hrM with hp | hm
        · exact ⟨-(M : ℤ), by simp [hsumV', hp]⟩
        · exact ⟨(M : ℤ), by simp [hsumV', hm]⟩
      · exact absurd hR (Finset.notMem_empty _)
  have hL₂'_int : ∀ S ∈ L₂', ∃ d : ℤ, ∑ v ∈ S, x v.1 = (d : ℝ) := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨A, hAL, rfl⟩
    have hAT := hL₂T hAL
    rw [Finset.mem_filter] at hAT
    have hfold := foldRoot_sign_sum r A x hsum_x
    rw [hAT.2] at hfold
    by_cases hrA : r ∈ A
    · refine ⟨-f₂ A, ?_⟩
      simp only [hrA, ↓reduceIte, neg_one_mul] at hfold
      push_cast; linarith
    · refine ⟨f₂ A, ?_⟩
      simp only [hrA, ↓reduceIte, one_mul] at hfold
      exact hfold.symm
  -- Tag the spanning family: `G := (L₁'.image (·, false)) ∪ (L₂'.image (·, true))`.
  let G : Finset (Finset V' × Bool) :=
    (L₁'.image (fun S => (S, false))) ∪ (L₂'.image (fun S => (S, true)))
  let vecG : (Finset V' × Bool) → (V' → ℝ) := fun p => indVec p.1
  have hG_span : Submodule.span ℝ (vecG '' (G : Set (Finset V' × Bool))) = ⊤ := by
    -- Show `proj` maps every tight generator into `span (vecG '' G)`.
    have hgen : ∀ u ∈ ({u : V → ℝ | ∃ i : ι, vdot (a i) x = b i ∧ a i = u} : Set (V → ℝ)),
        proj u ∈ Submodule.span ℝ (vecG '' (G : Set (Finset V' × Bool))) := by
      rintro u ⟨i, htight, rfl⟩
      rcases i with (⟨⟩ | ⟨⟩) | (⟨v, s⟩ | (U | W))
      · -- `a = 1`, `proj a = 0`
        have : proj (a (Sum.inl (Sum.inl ()))) = 0 := by funext w; simp [proj, a]
        rw [this]; exact Submodule.zero_mem _
      · -- `a = -1`, `proj a = 0`
        have : proj (a (Sum.inl (Sum.inr ()))) = 0 := by funext w; simp [proj, a]
        rw [this]; exact Submodule.zero_mem _
      · -- Box constraint at `(v, s)`
        have hxv : x v = (M : ℝ) ∨ x v = -(M : ℝ) := by
          cases s
          · left
            simpa [a, b, vdot] using htight
          · right
            have : -x v = (M : ℝ) := by simpa [a, b, vdot] using htight
            linarith
        by_cases hvr : v = r
        · subst hvr
          have huniv_in : (Finset.univ, false) ∈ G := by
            simp only [G, Finset.mem_union, Finset.mem_image, L₁', boxR, hxv, ↓reduceIte]
            left; exact ⟨Finset.univ, Or.inr (Finset.mem_singleton_self _), rfl⟩
          have hmem_u : indVec (Finset.univ : Finset V') ∈
              Submodule.span ℝ (vecG '' (G : Set (Finset V' × Bool))) :=
            Submodule.subset_span ⟨(Finset.univ, false), huniv_in, rfl⟩
          cases s
          · have hEq : proj (a (Sum.inr (Sum.inl (v, false)))) =
                (-1 : ℝ) • indVec (Finset.univ : Finset V') := by
              funext w; simp [proj, a, indVec, w.2]
            rw [hEq]; exact Submodule.smul_mem _ _ hmem_u
          · have hEq : proj (a (Sum.inr (Sum.inl (v, true)))) =
                indVec (Finset.univ : Finset V') := by
              funext w; simp [proj, a, indVec, w.2]
            rw [hEq]; exact hmem_u
        · let v' : V' := ⟨v, hvr⟩
          have hsing_in : ({v'}, false) ∈ G := by
            simp only [G, Finset.mem_union, Finset.mem_image, L₁', boxV', Finset.mem_filter,
              Finset.mem_univ, true_and]
            left
            refine ⟨{v'}, Or.inl (Or.inr ⟨v', hxv, rfl⟩), rfl⟩
          have hmem_s : indVec ({v'} : Finset V') ∈
              Submodule.span ℝ (vecG '' (G : Set (Finset V' × Bool))) :=
            Submodule.subset_span ⟨({v'}, false), hsing_in, rfl⟩
          cases s
          · have hEq : proj (a (Sum.inr (Sum.inl (v, false)))) = indVec ({v'} : Finset V') := by
              funext w
              simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, a, indVec, Finset.mem_singleton, v']
              have hrv : r ≠ v := Ne.symm hvr
              by_cases hwv : w.1 = v
              · have hweq : w = ⟨v, hvr⟩ := Subtype.ext hwv
                simp [hrv, hweq]
              · have hwne : w ≠ ⟨v, hvr⟩ := fun h => hwv (congrArg Subtype.val h)
                simp [hrv, hwv, hwne]
            rw [hEq]; exact hmem_s
          · have hEq : proj (a (Sum.inr (Sum.inl (v, true)))) =
                (-1 : ℝ) • indVec ({v'} : Finset V') := by
              funext w
              simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, a, Pi.smul_apply, smul_eq_mul,
                indVec, Finset.mem_singleton, v']
              have hrv : r ≠ v := Ne.symm hvr
              by_cases hwv : w.1 = v
              · have hweq : w = ⟨v, hvr⟩ := Subtype.ext hwv
                simp [hrv, hweq]
              · have hwne : w ≠ ⟨v, hvr⟩ := fun h => hwv (congrArg Subtype.val h)
                simp [hrv, hwv, hwne]
            rw [hEq]; exact Submodule.smul_mem _ _ hmem_s
      · -- Tight `U ∈ C₁`, so `U ∈ T₁`, so `indVec U ∈ span L₁`, hence `proj (indVec U) ∈ span G`.
        have hUT : U.1 ∈ T₁ := by
          rw [Finset.mem_filter]
          dsimp only [a, b] at htight
          rw [hvdot_ind] at htight
          exact ⟨U.2, htight⟩
        have hspan1 := indVec_mem_span_maximal_compatible hT₁_closed hL₁T hL₁comp hL₁max U.1 hUT
        have hmap := Submodule.mem_map_of_mem (f := proj) hspan1
        rw [Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨A, hAL, rfl⟩, rfl⟩
        rw [hproj_ind A]
        have hA_in : (foldRoot r A, false) ∈ G := by
          simp only [G, Finset.mem_union, Finset.mem_image, L₁']
          left; exact ⟨foldRoot r A, Or.inl (Or.inl ⟨A, hAL, rfl⟩), rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(foldRoot r A, false), hA_in, rfl⟩)
      · -- Tight `W ∈ C₂`, symmetrically.
        have hWT : W.1 ∈ T₂ := by
          rw [Finset.mem_filter]
          dsimp only [a, b] at htight
          rw [hvdot_ind] at htight
          exact ⟨W.2, htight⟩
        have hspan2 := indVec_mem_span_maximal_compatible hT₂_closed hL₂T hL₂comp hL₂max W.1 hWT
        have hmap := Submodule.mem_map_of_mem (f := proj) hspan2
        rw [Submodule.map_span] at hmap
        refine Submodule.span_le.mpr ?_ hmap
        rintro _ ⟨_, ⟨A, hAL, rfl⟩, rfl⟩
        rw [hproj_ind A]
        have hA_in : (foldRoot r A, true) ∈ G := by
          simp only [G, Finset.mem_union, Finset.mem_image, L₂']
          right; exact ⟨foldRoot r A, ⟨A, hAL, rfl⟩, rfl⟩
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(foldRoot r A, true), hA_in, rfl⟩)
    rw [eq_top_iff]
    intro w _
    rcases hproj_surj w with ⟨u, rfl⟩
    have hu : u ∈ Submodule.span ℝ {u : V → ℝ | ∃ i : ι, vdot (a i) x = b i ∧ a i = u} := by
      rw [hxspan]; trivial
    have hmap := Submodule.mem_map_of_mem (f := proj) hu
    rw [Submodule.map_span] at hmap
    exact Submodule.span_le.mpr (by rintro _ ⟨v, hv, rfl⟩; exact hgen v hv) hmap
  -- Extract a basis of `V' → ℝ` of size `n = Fintype.card V'` from `G`!
  let n := Fintype.card V'
  let eV' : Fin n ≃ V' := (Fintype.equivFin V').symm
  -- Use `exists_linearIndependent` on the spanning set `vecG '' G`.
  have hG_basis : ∃ (sel : Fin n → Finset V' × Bool),
      (∀ i, sel i ∈ G) ∧ Function.Injective sel ∧ LinearIndependent ℝ (fun i => vecG (sel i)) := by
    have hspan_top : Submodule.span ℝ (Set.range (fun p : G => vecG p.1)) = ⊤ := by
      rw [eq_top_iff, ← hG_span]
      apply Submodule.span_mono
      rintro v ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    rcases exists_linearIndependent' ℝ (fun p : G => vecG p.1) with
      ⟨κ, idx, hidx_inj, hidx_span, hidx_li⟩
    rw [hspan_top] at hidx_span
    have : Finite κ := Finite.of_injective idx hidx_inj
    let : Fintype κ := Fintype.ofFinite κ
    let bκ : Module.Basis κ ℝ (V' → ℝ) := Module.Basis.mk hidx_li (le_of_eq hidx_span.symm)
    have hcardκ : Fintype.card κ = n := by
      have h1 := Module.finrank_eq_card_basis bκ
      rw [Module.finrank_pi] at h1
      exact h1.symm
    let eκ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcardκ).symm
    refine ⟨fun i => (idx (eκ i)).1, fun i => (idx (eκ i)).2, ?_, ?_⟩
    · intro i j hEq
      exact eκ.injective (hidx_inj (Subtype.ext hEq))
    · exact hidx_li.comp eκ eκ.injective
  rcases hG_basis with ⟨sel, hselG, hsel_inj, hsel_li⟩
  -- Build the integer matrix `Q : Matrix (Fin n) (Fin n) ℤ` and RHS `d : Fin n → ℤ`.
  let Q : Matrix (Fin n) (Fin n) ℤ := fun i j => if eV' j ∈ (sel i).1 then 1 else 0
  have hd_ex : ∀ i : Fin n, ∃ d : ℤ, ∑ v ∈ (sel i).1, x v.1 = (d : ℝ) := by
    intro i
    have hmem := hselG i
    simp only [G, Finset.mem_union, Finset.mem_image] at hmem
    rcases hmem with ⟨S, hS, hEq⟩ | ⟨S, hS, hEq⟩
    · rw [← congrArg Prod.fst hEq]; exact hL₁'_int S hS
    · rw [← congrArg Prod.fst hEq]; exact hL₂'_int S hS
  let d : Fin n → ℤ := fun i => (hd_ex i).choose
  have hd_spec : ∀ i : Fin n, ∑ v ∈ (sel i).1, x v.1 = (d i : ℝ) :=
    fun i => (hd_ex i).choose_spec
  -- Check `Q.map Int.cast *ᵥ (x ∘ eV') = d.map Int.cast`.
  have hQx : (Q.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j => x (eV' j).1) = fun i => (d i : ℝ) := by
    funext i
    rw [← hd_spec i]
    rw [Matrix.mulVec, dotProduct]
    have h1 : ∑ j : Fin n, (Q.map (Int.cast : ℤ → ℝ)) i j * x (eV' j).1 =
        ∑ v : V', (if v ∈ (sel i).1 then (1 : ℝ) else 0) * x v.1 := by
      refine Fintype.sum_equiv eV' _ _ ?_
      intro j
      rw [Matrix.map_apply]
      change (↑(if eV' j ∈ (sel i).1 then (1 : ℤ) else 0) : ℝ) * x (eV' j).1 = _
      split_ifs <;> simp
    rw [h1, ← Finset.sum_subset (Finset.subset_univ (sel i).1)]
    · apply Finset.sum_congr rfl; intro v hv; simp [hv]
    · intro v _ hv; simp [hv]
  -- Rows of `Q.map Int.cast` are linearly independent, so `Q.det ≠ 0`.
  have hQ_det_ne : Q.det ≠ 0 := by
    intro h0
    have h0R : (Q.map (Int.cast : ℤ → ℝ)).det = 0 := by
      have hcast : Q.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix Q := rfl
      rw [hcast, ← RingHom.map_det, h0, map_zero]
    have hrows_li : LinearIndependent ℝ (Q.map (Int.cast : ℤ → ℝ)).row := by
      let equivFun : (V' → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := LinearEquiv.funCongrLeft ℝ ℝ eV'
      have hEq : (Q.map (Int.cast : ℤ → ℝ)).row = fun i => equivFun (vecG (sel i)) := by
        funext i j
        rw [Matrix.row_apply, Matrix.map_apply]
        change (↑(if eV' j ∈ (sel i).1 then (1 : ℤ) else 0) : ℝ) =
          if eV' j ∈ (sel i).1 then 1 else 0
        split_ifs <;> simp
      rw [hEq]
      exact hsel_li.map' equivFun.toLinearMap equivFun.ker
    have hunitM : IsUnit (Q.map (Int.cast : ℤ → ℝ)) :=
      Matrix.linearIndependent_row_iff_isUnit.mp hrows_li
    have hunit : IsUnit (Q.map (Int.cast : ℤ → ℝ)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunitM
    exact hunit.ne_zero h0R
  -- By `det_two_laminar_mem`, `Q.det ∈ {-1, 0, 1}`, hence `Q.det = -1 ∨ Q.det = 1`!
  have hQ_det_mem : Q.det = -1 ∨ Q.det = 0 ∨ Q.det = 1 := by
    apply det_two_laminar_mem eV' sel
    · intro i j hb hS
      apply hsel_inj
      exact Prod.ext hS hb
    · intro side
      cases side
      · -- `false` side is a subset of `L₁'`.
        intro S hS T hT hnon
        rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hT with ⟨j, hj, rfl⟩
        have hbi : (sel i).2 = false := (Finset.mem_filter.mp hi).2
        have hbj : (sel j).2 = false := (Finset.mem_filter.mp hj).2
        have hiL : (sel i).1 ∈ L₁' := by
          have := hselG i; simp only [G, Finset.mem_union, Finset.mem_image] at this
          rcases this with ⟨S', hS', hEq⟩ | ⟨S', _, hEq⟩
          · rw [← congrArg Prod.fst hEq]; exact hS'
          · exact absurd (congrArg Prod.snd hEq) (by simp [hbi])
        have hjL : (sel j).1 ∈ L₁' := by
          have := hselG j; simp only [G, Finset.mem_union, Finset.mem_image] at this
          rcases this with ⟨S', hS', hEq⟩ | ⟨S', _, hEq⟩
          · rw [← congrArg Prod.fst hEq]; exact hS'
          · exact absurd (congrArg Prod.snd hEq) (by simp [hbj])
        exact hL₁'_lam _ hiL _ hjL hnon
      · -- `true` side is a subset of `L₂'`.
        intro S hS T hT hnon
        rcases Finset.mem_image.mp hS with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hT with ⟨j, hj, rfl⟩
        have hbi : (sel i).2 = true := (Finset.mem_filter.mp hi).2
        have hbj : (sel j).2 = true := (Finset.mem_filter.mp hj).2
        have hiL : (sel i).1 ∈ L₂' := by
          have := hselG i; simp only [G, Finset.mem_union, Finset.mem_image] at this
          rcases this with ⟨S', _, hEq⟩ | ⟨S', hS', hEq⟩
          · exact absurd (congrArg Prod.snd hEq) (by simp [hbi])
          · rw [← congrArg Prod.fst hEq]; exact hS'
        have hjL : (sel j).1 ∈ L₂' := by
          have := hselG j; simp only [G, Finset.mem_union, Finset.mem_image] at this
          rcases this with ⟨S', _, hEq⟩ | ⟨S', hS', hEq⟩
          · exact absurd (congrArg Prod.snd hEq) (by simp [hbj])
          · rw [← congrArg Prod.fst hEq]; exact hS'
        exact hL₂'_lam _ hiL _ hjL hnon
  have hdet_sq : Q.det * Q.det = 1 := by
    rcases hQ_det_mem with h | h | h
    · rw [h]; norm_num
    · exact absurd h hQ_det_ne
    · rw [h]; norm_num
  -- Integer inverse `Qinv := Q.det • Q.adjugate` recovers `x` integrally!
  let Qinv : Matrix (Fin n) (Fin n) ℤ := Q.det • Q.adjugate
  have hQinv_mul : Qinv * Q = 1 := by
    dsimp only [Qinv]
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet_sq, one_smul]
  let xZ' : Fin n → ℤ := Qinv *ᵥ d
  have hxZ'_eq : ∀ j : Fin n, (xZ' j : ℝ) = x (eV' j).1 := by
    have hR : (Qinv.map (Int.cast : ℤ → ℝ)) * (Q.map (Int.cast : ℤ → ℝ)) = 1 := by
      have h1 : Qinv.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix Qinv := rfl
      have h2 : Q.map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix Q := rfl
      rw [h1, h2, ← map_mul, hQinv_mul, map_one]
    have hvec : (fun j => (xZ' j : ℝ)) = fun j => x (eV' j).1 := by
      have h1 : (fun j => (xZ' j : ℝ)) = (Qinv.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i => (d i : ℝ)) := by
        funext j
        simp only [xZ', Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
      rw [h1, ← hQx, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
    intro j
    exact congrFun hvec j
  let xZ : V → ℤ := fun v =>
    if h : v = r then -(∑ j : Fin n, xZ' j) else xZ' (eV'.symm ⟨v, h⟩)
  have hxZ_cast : ∀ v : V, (xZ v : ℝ) = x v := by
    intro v
    by_cases hvr : v = r
    · subst hvr
      dsimp only [xZ]
      simp only [↓reduceDIte, Int.cast_neg, Int.cast_sum]
      simp_rw [hxZ'_eq]
      have hsumV' : ∑ j : Fin n, x (eV' j).1 = ∑ w : V', x w.1 :=
        Fintype.sum_equiv eV' (fun j => x (eV' j).1) (fun w => x w.1) (fun _ => rfl)
      rw [hsumV']
      have hsplit : x v + ∑ w : V', x w.1 = ∑ u : V, x u := by
        rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ v)]
        congr 1
        refine Finset.sum_bij (fun w _ => w.1) ?_ ?_ ?_ ?_
        · intro w _; exact Finset.mem_erase.mpr ⟨w.2, Finset.mem_univ _⟩
        · intro w₁ _ w₂ _ h; exact Subtype.ext h
        · intro w hw; exact ⟨⟨w, Finset.ne_of_mem_erase hw⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      linarith
    · dsimp only [xZ]
      simp only [hvr, ↓reduceDIte]
      have := hxZ'_eq (eV'.symm ⟨v, hvr⟩)
      simpa using this
  refine ⟨xZ, ?_, ?_, ?_⟩
  · have : ((∑ v : V, xZ v : ℤ) : ℝ) = 0 := by
      push_cast; simp_rw [hxZ_cast]; exact hsum_x
    exact_mod_cast this
  · intro U hU
    have : ((∑ v ∈ U, xZ v : ℤ) : ℝ) ≤ (f₁ U : ℝ) := by
      push_cast; simp_rw [hxZ_cast]; exact hx₁ U hU
    exact_mod_cast this
  · intro W hW
    have : ((∑ v ∈ W, xZ v : ℤ) : ℝ) ≤ (f₂ W : ℝ) := by
      push_cast; simp_rw [hxZ_cast]; exact hx₂ W hW
    exact_mod_cast this

end Lemma61

end WoodallStrictQuarter
