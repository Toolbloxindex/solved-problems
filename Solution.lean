module

public import Mathlib

/-!
# Freeness of global sections of a sheaf with finite-rank free stalks

On a compact topological space, the global sections of a sheaf of abelian groups with finitely generated free stalks form a free abelian group.

Mathematical source: https://mathoverflow.net/questions/75275
-/

@[expose] public section

/-!
# Global sections of a sheaf with finite-rank free abelian stalks

Source: https://mathoverflow.net/questions/75275 (GMark, 2011-09-13; CC BY-SA).
Credit: @Toolbloxindex

The question concerns a sheaf $S$ of abelian groups over a compact space $X$. Suppose each stalk $S_x$ is finite rank free. Is the group of global sections free?

Conventions: Compact means `CompactSpace`, with no separation axiom. The space and the
underlying types of the abelian groups use a shared universe. The sheaf is a
`TopCat.Sheaf AddCommGrpCat`. Its stalks are given by `TopCat.Presheaf.stalk`
at every point of the space, and its global sections are the value of its
presheaf on the whole open set. All abelian groups have their canonical
`ℤ`-module structure. Finite-rank free means both `Module.Free ℤ` and
`Module.Finite ℤ`, allowing rank zero and allowing the rank to depend on the point.
Freeness of global sections means `Module.Free ℤ` with arbitrary rank.

Not stated here: The comments' separate result for the constant sheaf of integers.
-/

namespace OMA.S_mo_75275

universe u

abbrev claim : Prop :=
    ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X]
      (S : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X)),
      ((∀ x : X,
          Module.Free ℤ (S.presheaf.stalk x) ∧ Module.Finite ℤ (S.presheaf.stalk x)) →
        Module.Free ℤ (S.presheaf.obj (Opposite.op ⊤)))

end OMA.S_mo_75275

open CategoryTheory TopologicalSpace Opposite Cardinal

namespace OMA.Mo75275

universe u

variable {M : Type u} [AddCommGroup M]

def sat (H : Submodule ℤ M) : Submodule ℤ M where
  carrier := {m | ∃ n : ℤ, n ≠ 0 ∧ n • m ∈ H}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
    refine ⟨m * n, mul_ne_zero hm hn, ?_⟩
    rw [smul_add, mul_comm m n, mul_smul, mul_comm n m, mul_smul]
    exact H.add_mem (H.smul_mem n ha) (H.smul_mem m hb)
  smul_mem' := by
    rintro c a ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [smul_comm n c]; exact H.smul_mem c ha⟩

theorem le_sat (H : Submodule ℤ M) : H ≤ sat H := by
  intro a ha
  exact ⟨1, one_ne_zero, by simpa using ha⟩

theorem sat_smul {H : Submodule ℤ M} {m : M} {n : ℤ}
    (hn : n ≠ 0) (h : n • m ∈ sat H) : m ∈ sat H := by
  obtain ⟨k, hk, hkm⟩ := h
  exact ⟨k * n, mul_ne_zero hk hn, by rwa [mul_smul]⟩

theorem sat_monotone : Monotone (sat (M := M)) := by
  rintro H J h m ⟨n, hn, hm⟩
  exact ⟨n, hn, h hm⟩

structure CompactEval (M : Type u) [AddCommGroup M] where
  X : Type u
  top : TopologicalSpace X
  compact : @CompactSpace X top
  A : X → AddCommGrpCat.{u}
  finite : ∀ x, Module.Finite ℤ (A x)
  free : ∀ x, Module.Free ℤ (A x)
  ev : ∀ x, M →ₗ[ℤ] A x
  zero_open : ∀ m, @IsOpen X top {x | ev x m = 0}
  separate : ∀ m, (∀ x, ev x m = 0) → m = 0

noncomputable def ufKer (E : CompactEval M) (U : Ultrafilter E.X) : Submodule ℤ M where
  carrier := {m | {x | E.ev x m = 0} ∈ U}
  zero_mem' := by
    change {x | E.ev x 0 = 0} ∈ (U : Filter E.X)
    simpa only [map_zero, Set.ofPred_true] using (Filter.univ_mem : Set.univ ∈ (U : Filter E.X))
  add_mem' := by
    intro a b ha hb
    apply Filter.mem_of_superset (Filter.inter_mem ha hb)
    rintro x ⟨hx, hy⟩
    change E.ev x (a+b) = 0
    change E.ev x a = 0 at hx
    change E.ev x b = 0 at hy
    rw [map_add, hx, hy, add_zero]
  smul_mem' := by
    intro n a ha
    apply Filter.mem_of_superset ha
    intro x hx
    change E.ev x (n • a) = 0
    change E.ev x a = 0 at hx
    rw [map_smul, hx, smul_zero]

theorem ufKer_pure (E : CompactEval M) (U : Ultrafilter E.X) {n : ℤ} {m : M}
    (hn : n ≠ 0) (hm : n • m ∈ ufKer E U) : m ∈ ufKer E U := by
  apply Filter.mem_of_superset hm
  intro x hx
  haveI := E.free x
  change E.ev x (n • m) = 0 at hx
  change E.ev x m = 0
  rw [map_smul, smul_eq_zero] at hx
  exact hx.resolve_left hn

-- A cluster point supplies a finite quotient from which the ultrafilter quotient descends.
theorem ufKer_contains (E : CompactEval M) (U : Ultrafilter E.X) :
    ∃ x, (E.ev x).ker ≤ ufKer E U := by
  letI : TopologicalSpace E.X := E.top
  letI : CompactSpace E.X := E.compact
  obtain ⟨x, _, hx⟩ := (isCompact_iff_ultrafilter_le_nhds.mp isCompact_univ) U (by simp)
  exact ⟨x, fun m hm => hx ((E.zero_open m).mem_nhds hm)⟩

end OMA.Mo75275

namespace OMA.Mo75275

universe u
variable {M : Type u} [AddCommGroup M]

theorem torsionfree_quotient (H : Submodule ℤ M)
    (hpure : ∀ (n : ℤ) (m : M), n ≠ 0 → n • m ∈ H → m ∈ H) :
    Module.IsTorsionFree ℤ (M ⧸ H) := by
  constructor
  intro n hn a b hab
  obtain ⟨x, rfl⟩ := H.mkQ_surjective a
  obtain ⟨y, rfl⟩ := H.mkQ_surjective b
  apply (Submodule.Quotient.eq H).2
  apply hpure n (x-y) hn.ne_zero
  rw [smul_sub]
  apply (Submodule.Quotient.eq H).1
  change H.mkQ (n • x) = H.mkQ (n • y)
  simpa only [map_smul] using hab

theorem ufClopen {X : Type u} (s : Set X) : IsClopen {U : Ultrafilter X | s ∈ U} := by
  have opn (t : Set X) : IsOpen {U : Ultrafilter X | t ∈ U} := by
    change @IsOpen _ (generateFrom (ultrafilterBasis X)) _
    exact isOpen_generateFrom_of_mem ⟨t, rfl⟩
  refine ⟨?_, opn s⟩
  rw [← isOpen_compl_iff]
  convert opn sᶜ using 1
  ext U
  exact Ultrafilter.compl_mem_iff_notMem.symm

structure ClopenEval (M : Type u) [AddCommGroup M] extends CompactEval M where
  zero_closed : ∀ m, @IsClosed X top {x | ev x m = 0}

theorem ufKer_finite (E : CompactEval M) (U : Ultrafilter E.X) :
    Module.Finite ℤ (M ⧸ ufKer E U) := by
  obtain ⟨x, hx⟩ := ufKer_contains E U
  have hfin : Module.Finite ℤ (M ⧸ (E.ev x).ker) := by
    have := E.finite x
    exact Module.Finite.of_injective
      ((E.ev x).range.subtype.comp (E.ev x).quotKerEquivRange.toLinearMap)
      ((E.ev x).range.subtype_injective.comp (E.ev x).quotKerEquivRange.injective)
  let f := (E.ev x).ker.liftQ (ufKer E U).mkQ (by simpa using hx)
  exact Module.Finite.of_surjective f (by
    intro b
    obtain ⟨m, rfl⟩ := (ufKer E U).mkQ_surjective b
    exact ⟨(E.ev x).ker.mkQ m, rfl⟩)

noncomputable def ufEval (E : CompactEval M) : ClopenEval M where
  X := Ultrafilter E.X
  top := inferInstance
  compact := inferInstance
  A U := AddCommGrpCat.of (M ⧸ ufKer E U)
  finite U := ufKer_finite E U
  free U := by
    have := ufKer_finite E U
    have := torsionfree_quotient (ufKer E U) (fun _ _ => ufKer_pure E U)
    exact Module.free_of_finite_type_torsion_free'
  ev U := (ufKer E U).mkQ
  zero_open m := by
    convert (ufClopen {x | E.ev x m = 0}).2 using 1
    ext U
    exact Submodule.Quotient.mk_eq_zero _
  zero_closed m := by
    convert (ufClopen {x | E.ev x m = 0}).1 using 1
    ext U
    exact Submodule.Quotient.mk_eq_zero _
  separate m hm := by
    apply E.separate m
    intro x
    have h := (Submodule.Quotient.mk_eq_zero (ufKer E (pure x))).1 (hm (pure x))
    exact Ultrafilter.mem_pure.1 h

end OMA.Mo75275

namespace OMA.Mo75275

universe u
variable {X : Type u} [TopologicalSpace X] {A : X → AddCommGrpCat.{u}}

noncomputable def mask (V : Set X) (g : ∀ x, A x) : ∀ x, A x := by
  classical
  exact fun x => if x ∈ V then g x else 0

noncomputable def cut (a b : ∀ x, A x) : ∀ x, A x := mask {x | a x = 0} b

def Allows (H : Submodule ℤ (∀ x, A x)) (V : Set X) : Prop :=
  ∀ b ∈ H, mask V b ∈ H

theorem allows_empty (H : Submodule ℤ (∀ x, A x)) : Allows H ∅ := by
  intro b _
  have he : mask (∅ : Set X) b = 0 := by ext x; simp [mask]
  rw [he]
  exact H.zero_mem

theorem allows_compl {H : Submodule ℤ (∀ x, A x)} {V : Set X}
    (h : Allows H V) : Allows H Vᶜ := by
  classical
  intro b hb
  have he : mask Vᶜ b = b - mask V b := by
    ext x
    by_cases hx : x ∈ V <;> simp [mask, hx]
  rw [he]
  exact H.sub_mem hb (h b hb)

theorem allows_union {H : Submodule ℤ (∀ x, A x)} {U V : Set X}
    (hU : Allows H U) (hV : Allows H V) : Allows H (U ∪ V) := by
  classical
  intro b hb
  have he : mask (U ∪ V) b = mask U b + mask Uᶜ (mask V b) := by
    ext x
    by_cases hx : x ∈ U <;> by_cases hy : x ∈ V <;> simp [mask, hx, hy]
  rw [he]
  exact H.add_mem (hU b hb) (allows_compl hU _ (hV b hb))

def Agree (H : Submodule ℤ (∀ x, A x)) (x y : X) : Prop :=
  ∀ a ∈ H, a x = 0 ↔ a y = 0

-- Use compactness to replace agreement on all of H by finitely many zero-locus tests near x.
theorem closeOnAgree [CompactSpace X] (H : Submodule ℤ (∀ x, A x))
    (hcut : ∀ a ∈ H, ∀ b ∈ H, cut a b ∈ H)
    (hcl : ∀ a ∈ H, IsClopen {x | a x = 0})
    (x : X) (Z : Set X) (hZ : IsClosed Z) (hsep : ∀ y ∈ Z, ¬ Agree H x y) :
    ∃ V : Set X, IsClopen V ∧ Allows H V ∧ x ∈ V ∧ Disjoint V Z := by
  classical
  have hd (y : Z) : ∃ U : Set X, IsClopen U ∧ Allows H U ∧ y.val ∈ U ∧ x ∉ U := by
    have hh := hsep y y.property
    unfold Agree at hh
    push Not at hh
    obtain ⟨a, ha, he⟩ := hh
    let U : Set X := {z | a z = 0}
    have hU : Allows H U := fun b hb => hcut a ha b hb
    rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨Uᶜ, (hcl a ha).compl, allows_compl hU, hy, by simpa [U] using hx⟩
    · exact ⟨U, hcl a ha, hU, hy, hx⟩
  choose U hU hallow hmem hnot using hd
  have hfin (t : Finset Z) : IsClopen (⋃ y ∈ t, U y) ∧ Allows H (⋃ y ∈ t, U y) := by
    induction t using Finset.induction_on with
    | empty => simpa using And.intro isClopen_empty (allows_empty H)
    | insert y t hyt ih =>
      simpa only [Finset.set_biUnion_insert] using
        And.intro ((hU y).union ih.1) (allows_union (hallow y) ih.2)
  obtain ⟨t, ht⟩ := hZ.isCompact.elim_finite_subcover U (fun y => (hU y).2) (by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hmem ⟨y, hy⟩⟩)
  have hfin := hfin t
  refine ⟨(⋃ y ∈ t, U y)ᶜ, hfin.1.compl, allows_compl hfin.2, ?_, ?_⟩
  · simp [Set.mem_iUnion, hnot]
  · exact Set.disjoint_left.mpr fun y hy hz => hy (ht hz)

theorem glue [CompactSpace X] (H : Submodule ℤ (∀ x, A x))
    (hcut : ∀ a ∈ H, ∀ b ∈ H, cut a b ∈ H)
    (hcl : ∀ a ∈ H, IsClopen {x | a x = 0}) (g : ∀ x, A x)
    (hopen : ∀ (n : ℤ) (a : ∀ x, A x), a ∈ H → IsOpen {x | n • g x = a x})
    (hloc : ∀ x, ∃ (n : ℤ) (a : ∀ x, A x), n ≠ 0 ∧ a ∈ H ∧
      ∀ y, Agree H x y → n • g y = a y) :
    ∃ n : ℤ, n ≠ 0 ∧ n • g ∈ H := by
  classical
  let Good (V : Set X) := Allows H V ∧ ∃ n : ℤ, n ≠ 0 ∧ mask V (n • g) ∈ H
  have goodAt (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ Good V := by
    obtain ⟨n, a, hn, ha, he⟩ := hloc x
    let Z : Set X := {y | n • g y = a y}ᶜ
    obtain ⟨V, hV, hAV, hx, hd⟩ := closeOnAgree H hcut hcl x Z
      (hopen n a ha).isClosed_compl (fun y hy hag => hy (he y hag))
    refine ⟨V, hV.2, hx, hAV, n, hn, ?_⟩
    have hm : mask V (n • g) = mask V a := by
      ext y
      by_cases hy : y ∈ V
      · have hz : y ∉ Z := fun hz => Set.disjoint_left.1 hd hy hz
        have heq : n • g y = a y := by simpa [Z] using hz
        simp [mask, hy, heq]
      · simp [mask, hy]
    rw [hm]
    exact hAV a ha
  have gu (U V : Set X) (hU : Good U) (hV : Good V) : Good (U ∪ V) := by
    obtain ⟨hU, n, hn, hng⟩ := hU
    obtain ⟨hV, m, hm, hmg⟩ := hV
    refine ⟨allows_union hU hV, m*n, mul_ne_zero hm hn, ?_⟩
    have he : mask (U ∪ V) ((m*n) • g) =
        m • mask U (n • g) + n • mask Uᶜ (mask V (m • g)) := by
      ext x
      by_cases hx : x ∈ U <;> by_cases hy : x ∈ V <;>
        simp [mask, hx, hy, mul_smul, smul_comm m n]
    rw [he]
    exact H.add_mem (H.smul_mem m hng) (H.smul_mem n (allows_compl hU _ hmg))
  choose V hV hmem hgood using goodAt
  have hg (t : Finset X) : Good (⋃ x ∈ t, V x) := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      refine ⟨allows_empty H, 1, one_ne_zero, ?_⟩
      have hz : mask (∅ : Set X) ((1 : ℤ) • g) = 0 := by ext x; simp [mask]
      rw [hz]
      exact H.zero_mem
    | insert x t hxt ih =>
      simpa only [Finset.set_biUnion_insert] using gu _ _ (hgood x) ih
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV (by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  have hg := hg t
  have he : (⋃ x ∈ t, V x) = Set.univ := Set.eq_univ_of_univ_subset ht
  rw [he] at hg
  obtain ⟨_, n, hn, hng⟩ := hg
  refine ⟨n, hn, ?_⟩
  have heq : mask (Set.univ : Set X) (n • g) = n • g := by ext x; simp [mask]
  rwa [heq] at hng

end OMA.Mo75275

namespace OMA.Mo75275

universe u
variable {X : Type u} [TopologicalSpace X] {A : X → AddCommGrpCat.{u}}
variable {M : Type u} [AddCommGroup M]

noncomputable def localModule (e : M →ₗ[ℤ] (∀ x, A x)) : Submodule ℤ (∀ x, A x) where
  carrier := {g | ∀ x, ∃ a : M, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ V, g y = e a y}
  zero_mem' := fun x => ⟨0, Set.univ, isOpen_univ, Set.mem_univ _, by simp⟩
  add_mem' := by
    intro a b ha hb x
    obtain ⟨a', U, hU, hx, ha'⟩ := ha x
    obtain ⟨b', V, hV, hy, hb'⟩ := hb x
    exact ⟨a'+b', U ∩ V, hU.inter hV, ⟨hx, hy⟩,
      fun y hy => by simp [ha' y hy.1, hb' y hy.2]⟩
  smul_mem' := by
    intro n a ha x
    obtain ⟨a', U, hU, hx, ha'⟩ := ha x
    exact ⟨n • a', U, hU, hx, fun y hy => by simp [ha' y hy]⟩

theorem local_zero_clopen (e : M →ₗ[ℤ] (∀ x, A x))
    (hc : ∀ a : M, IsClopen {x | e a x = 0})
    {g : ∀ x, A x} (hg : g ∈ localModule e) : IsClopen {x | g x = 0} := by
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨a, V, hV, hxV, heq⟩ := hg x
    have ha : x ∈ {y | e a y = 0}ᶜ := fun h => hx ((heq x hxV).trans h)
    exact Filter.mem_of_superset ((hV.inter (hc a).1.isOpen_compl).mem_nhds ⟨hxV, ha⟩)
      (fun y hy h => hy.2 ((heq y hy.1).symm.trans h))
  · rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨a, V, hV, hxV, heq⟩ := hg x
    have ha : x ∈ {y | e a y = 0} := (heq x hxV).symm.trans hx
    exact Filter.mem_of_superset ((hV.inter (hc a).2).mem_nhds ⟨hxV, ha⟩)
      (fun y hy => (heq y hy.1).trans hy.2)

theorem local_cut (e : M →ₗ[ℤ] (∀ x, A x))
    (hc : ∀ a : M, IsClopen {x | e a x = 0})
    {a b : ∀ x, A x} (ha : a ∈ localModule e) (hb : b ∈ localModule e) :
    cut a b ∈ localModule e := by
  classical
  intro x
  have hZ := local_zero_clopen e hc ha
  by_cases hx : a x = 0
  · obtain ⟨b', V, hV, hxV, heq⟩ := hb x
    exact ⟨b', V ∩ {y | a y = 0}, hV.inter hZ.2, ⟨hxV, hx⟩,
      fun y hy => by simpa [cut, mask, (show a y = 0 from hy.2)] using heq y hy.1⟩
  · refine ⟨0, {y | a y = 0}ᶜ, hZ.1.isOpen_compl, hx, ?_⟩
    intro y hy
    have hh : a y ≠ 0 := hy
    simp [cut, mask, hh]

abbrev PairSpace (H : Submodule ℤ (∀ x, A x)) := {p : X × X // Agree H p.1 p.2}

theorem pair_closed (H : Submodule ℤ (∀ x, A x))
    (hcl : ∀ a ∈ H, IsClopen {x | a x = 0}) : IsClosed {p : X × X | Agree H p.1 p.2} := by
  classical
  have he : {p : X × X | Agree H p.1 p.2} =
      ⋂ a : H, ({x | (a : ∀ x, A x) x = 0} ×ˢ {x | (a : ∀ x, A x) x = 0}) ∪
        ({x | (a : ∀ x, A x) x = 0}ᶜ ×ˢ {x | (a : ∀ x, A x) x = 0}ᶜ) := by
    ext p
    simp only [Agree, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_union, Set.mem_prod,
      Set.mem_compl_iff, Subtype.forall]
    constructor <;> intro h a ha <;> specialize h a ha <;> tauto
  rw [he]
  apply isClosed_iInter
  intro a
  exact ((hcl a a.property).1.prod (hcl a a.property).1).union
    ((hcl a a.property).2.isClosed_compl.prod (hcl a a.property).2.isClosed_compl)

noncomputable def pairMap (x y : X) : (∀ z, A z) →ₗ[ℤ] A x × A y :=
  (LinearMap.proj x).prod (LinearMap.proj y)

theorem pairSat_iff (H : Submodule ℤ (∀ x, A x)) (x y : X) (g : ∀ x, A x) :
    pairMap x y g ∈ sat (H.map (pairMap x y)) ↔
      ∃ (n : ℤ) (a : ∀ x, A x), n ≠ 0 ∧ a ∈ H ∧ n • g x = a x ∧ n • g y = a y := by
  constructor
  · rintro ⟨n, hn, a, ha, he⟩
    exact ⟨n, a, hn, ha, (congrArg Prod.fst he).symm, (congrArg Prod.snd he).symm⟩
  · rintro ⟨n, a, hn, ha, hx, hy⟩
    exact ⟨n, hn, a, ha, Prod.ext hx.symm hy.symm⟩

-- The diagonal pair supplies a relation, and agreement transports it across the fiber.
theorem pairDetect [CompactSpace X] (H : Submodule ℤ (∀ x, A x))
    (hcut : ∀ a ∈ H, ∀ b ∈ H, cut a b ∈ H)
    (hcl : ∀ a ∈ H, IsClopen {x | a x = 0})
    (hfree : ∀ x, Module.Free ℤ (A x))
    (g : ∀ x, A x)
    (hopen : ∀ (n : ℤ) (a : ∀ x, A x), a ∈ H → IsOpen {x | n • g x = a x})
    (hg : ∀ p : PairSpace H, pairMap p.val.1 p.val.2 g ∈
      sat (H.map (pairMap p.val.1 p.val.2))) : g ∈ sat H := by
  apply glue H hcut hcl g hopen
  intro x
  have hxx : Agree H x x := fun _ _ => Iff.rfl
  obtain ⟨n, a, hn, ha, hax, _⟩ := (pairSat_iff H x x g).1 (hg ⟨(x,x), hxx⟩)
  refine ⟨n, a, hn, ha, ?_⟩
  intro y hxy
  obtain ⟨m, b, hm, hb, hbx, hby⟩ := (pairSat_iff H x y g).1 (hg ⟨(x,y), hxy⟩)
  have he := (hxy (m • a - n • b) (H.sub_mem (H.smul_mem m ha) (H.smul_mem n hb))).1
    (by change m • a x - n • b x = 0; rw [← hax, ← hbx, smul_comm m n, sub_self])
  change m • a y - n • b y = 0 at he
  have := hfree y
  have he' : m • (n • g y) = m • a y := by
    rw [smul_comm m n, hby, ← sub_eq_zero.mp he]
  exact (smul_right_injective (M := A y) hm) he'

end OMA.Mo75275

namespace OMA.Mo75275

universe u
variable {X : Type u} [TopologicalSpace X] [CompactSpace X] {A : X → AddCommGrpCat.{u}}
variable {M V : Type u} [AddCommGroup M] [AddCommGroup V]

noncomputable def pairEval (e : M →ₗ[ℤ] (∀ x, A x))
    (hc : ∀ a : M, IsClopen {x | e a x = 0})
    (f : V →ₗ[ℤ] (∀ x, A x)) (hf : ∀ v, f v ∈ localModule e)
    (hfin : ∀ x, Module.Finite ℤ (A x)) (hfree : ∀ x, Module.Free ℤ (A x))
    (H : Submodule ℤ (∀ x, A x)) (hH : H ≤ localModule e)
    (hcut : ∀ a ∈ H, ∀ b ∈ H, cut a b ∈ H) : CompactEval (V ⧸ (sat H).comap f) := by
  let Q := (sat H).comap f
  have hcl (a : ∀ x, A x) (ha : a ∈ H) := local_zero_clopen e hc (hH ha)
  have heqopen (v : V) (n : ℤ) (a : ∀ x, A x) (ha : a ∈ H) :
      IsOpen {x | n • f v x = a x} := by
    have ho := (local_zero_clopen e hc ((localModule e).sub_mem ((localModule e).smul_mem n (hf v)) (hH ha))).2
    convert ho using 1
    ext x
    exact sub_eq_zero.symm
  let P := PairSpace H
  let K (p : P) := sat (H.map (pairMap p.val.1 p.val.2))
  let ev (p : P) := Q.liftQ ((K p).mkQ.comp ((pairMap p.val.1 p.val.2).comp f)) (by
    intro v hv
    apply (Submodule.Quotient.mk_eq_zero (K p)).2
    obtain ⟨n, hn, hnv⟩ := hv
    apply (pairSat_iff H _ _ _).2
    exact ⟨n, n • f v, hn, hnv, rfl, rfl⟩)
  refine { X := P
           top := inferInstance
           compact := isCompact_iff_compactSpace.mp (pair_closed H hcl).isCompact
           A := fun p => AddCommGrpCat.of (_ ⧸ K p)
           finite := ?_
           free := ?_
           ev := ev
           zero_open := ?_
           separate := ?_ }
  · intro p
    have := hfin p.val.1
    have := hfin p.val.2
    exact Module.Finite.quotient ℤ (K p)
  · intro p
    have := hfin p.val.1
    have := hfin p.val.2
    have := Module.Finite.quotient ℤ (K p)
    have := torsionfree_quotient (K p) (fun _ _ => sat_smul)
    exact Module.free_of_finite_type_torsion_free'
  · intro z
    induction z using Submodule.Quotient.induction_on with
    | _ v =>
      let T := {n : ℤ // n ≠ 0} × H
      let U (t : T) : Set P := {p | t.1.val • f v p.val.1 = t.2.val p.val.1 ∧
          t.1.val • f v p.val.2 = t.2.val p.val.2}
      have he : {p | ev p (Submodule.Quotient.mk v) = 0} = ⋃ t, U t := by
        ext p
        change (K p).mkQ (pairMap p.val.1 p.val.2 (f v)) = 0 ↔ p ∈ ⋃ t, U t
        rw [show (K p).mkQ _ = 0 ↔ _ from Submodule.Quotient.mk_eq_zero (K p),
          pairSat_iff, Set.mem_iUnion]
        constructor
        · rintro ⟨n, a, hn, ha, hx, hy⟩
          exact ⟨(⟨n, hn⟩, ⟨a, ha⟩), hx, hy⟩
        · rintro ⟨⟨⟨n, hn⟩, ⟨a, ha⟩⟩, hx, hy⟩
          exact ⟨n, a, hn, ha, hx, hy⟩
      rw [he]
      apply isOpen_iUnion
      intro t
      exact ((heqopen v t.1 t.2 t.2.property).prod (heqopen v t.1 t.2 t.2.property)).preimage continuous_subtype_val
  · intro z hz
    obtain ⟨v, rfl⟩ := Q.mkQ_surjective z
    apply (Submodule.Quotient.mk_eq_zero Q).2
    apply pairDetect H hcut hcl hfree (f v) (fun n a => heqopen v n a)
    intro p
    exact (Submodule.Quotient.mk_eq_zero (K p)).1 (hz p)

end OMA.Mo75275

namespace OMA.Mo75275

universe u
variable {X : Type u} {A : X → AddCommGrpCat.{u}}

noncomputable def grow (S : Set (∀ x, A x)) : Set (∀ x, A x) :=
  S ∪ {0} ∪ Set.image2 (· + ·) S S ∪ Set.image2 (fun n : ULift.{u} ℤ => fun a => n.down • a) Set.univ S ∪
    Set.image2 cut S S

theorem le_grow (S : Set (∀ x, A x)) : S ≤ grow S := by
  intro a ha
  exact Or.inl (Or.inl (Or.inl (Or.inl ha)))

noncomputable def growAt (S : Set (∀ x, A x)) : ℕ → Set (∀ x, A x)
  | 0 => S
  | n+1 => grow (growAt S n)

theorem growAt_step (S : Set (∀ x, A x)) : Monotone (growAt S) :=
  monotone_nat_of_le_succ fun n => le_grow (growAt S n)

noncomputable def generated (S : Set (∀ x, A x)) : Submodule ℤ (∀ x, A x) where
  carrier := ⋃ n, growAt S n
  zero_mem' := Set.mem_iUnion.mpr ⟨1, Or.inl (Or.inl (Or.inl (Or.inr rfl)))⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
    exact Set.mem_iUnion.mpr ⟨max i j + 1, Or.inl (Or.inl (Or.inr
      ⟨a, growAt_step S (le_max_left _ _) hi, b, growAt_step S (le_max_right _ _) hj, rfl⟩))⟩
  smul_mem' := by
    intro z a ha
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    exact Set.mem_iUnion.mpr ⟨i+1, Or.inl (Or.inr ⟨⟨z⟩, Set.mem_univ _, a, hi, rfl⟩)⟩

theorem generated_cut (S : Set (∀ x, A x)) :
    ∀ a ∈ generated S, ∀ b ∈ generated S, cut a b ∈ generated S := by
  intro a ha b hb
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hb
  exact Set.mem_iUnion.mpr ⟨max i j + 1, Or.inr
    ⟨a, growAt_step S (le_max_left _ _) hi, b, growAt_step S (le_max_right _ _) hj, rfl⟩⟩

theorem subset_generated (S : Set (∀ x, A x)) : S ⊆ generated S := by
  intro a ha
  exact Set.mem_iUnion.mpr ⟨0, ha⟩

theorem generated_le {S : Set (∀ x, A x)} (H : Submodule ℤ (∀ x, A x))
    (hS : S ⊆ H) (hcut : ∀ a ∈ H, ∀ b ∈ H, cut a b ∈ H) : generated S ≤ H := by
  have h (n : ℕ) : growAt S n ⊆ H := by
    induction n with
    | zero => exact hS
    | succ n ih =>
      intro a ha
      rcases ha with (((hb | hb) | ⟨b,hb,c,hc,rfl⟩) | ⟨z,_,b,hb,rfl⟩) | ⟨b,hb,c,hc,rfl⟩
      · exact ih hb
      · have : a = 0 := hb
        rw [this]
        exact H.zero_mem
      · exact H.add_mem (ih hb) (ih hc)
      · exact H.smul_mem z.down (ih hb)
      · exact hcut b (ih hb) c (ih hc)
  intro a ha
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
  exact h i hi

theorem generated_mono : Monotone (generated (A := A)) :=
  fun _ T h => generated_le (generated T) (h.trans (subset_generated T)) (generated_cut T)

theorem generated_empty : generated (∅ : Set (∀ x, A x)) = ⊥ := by
  apply le_antisymm _ bot_le
  apply generated_le ⊥ (Set.empty_subset _)
  intro a ha b hb
  have hz : b = 0 := (Submodule.mem_bot ℤ).mp hb
  rw [hz]
  apply (Submodule.mem_bot ℤ).mpr
  ext x
  simp [cut, mask]

theorem generated_finite {S : Set (∀ x, A x)} {a : ∀ x, A x} (ha : a ∈ generated S) :
    ∃ T : Finset (∀ x, A x), (↑T : Set _) ⊆ S ∧ a ∈ generated (↑T : Set _) := by
  classical
  let P : Set (∀ x, A x) := {a | ∃ T : Finset (∀ x, A x), (↑T : Set _) ⊆ S ∧ a ∈ generated (↑T : Set _)}
  have join (a b : ∀ x, A x) (ha : a ∈ P) (hb : b ∈ P) :
      ∃ T : Finset (∀ x, A x), (↑T : Set _) ⊆ S ∧ a ∈ generated (↑T : Set _) ∧ b ∈ generated (↑T : Set _) := by
    obtain ⟨U, hU, ha'⟩ := ha
    obtain ⟨V, hV, hb'⟩ := hb
    have hU' : (↑U : Set (∀ x, A x)) ⊆ ↑(U ∪ V) := by
      intro z hz
      exact Finset.mem_union.mpr (Or.inl hz)
    have hV' : (↑V : Set (∀ x, A x)) ⊆ ↑(U ∪ V) := by
      intro z hz
      exact Finset.mem_union.mpr (Or.inr hz)
    exact ⟨U ∪ V, by simpa using Set.union_subset hU hV,
      generated_mono hU' ha', generated_mono hV' hb'⟩
  let H : Submodule ℤ (∀ x, A x) := {
    carrier := P
    zero_mem' := ⟨∅, by simp, (generated _).zero_mem⟩
    add_mem' := fun {a b} ha hb => by
      obtain ⟨T, hT, ha', hb'⟩ := join a b ha hb
      exact ⟨T, hT, (generated _).add_mem ha' hb'⟩
    smul_mem' := fun n _ ⟨T,hT,ha'⟩ => ⟨T,hT,(generated _).smul_mem n ha'⟩ }
  exact generated_le H (fun b hb => ⟨{b}, by simpa using hb, subset_generated _ (by simp)⟩)
    (fun a ha b hb => by
      obtain ⟨T,hT,ha',hb'⟩ := join a b ha hb
      exact ⟨T,hT,generated_cut _ a ha' b hb'⟩) ha

end OMA.Mo75275

namespace OMA.Mo75275

universe u
variable {X : Type u} {A : X → AddCommGrpCat.{u}}

theorem card_union_le {P : Type u} {S T : Set P} {k : Cardinal.{u}}
    (hk : ℵ₀ ≤ k) (hS : #↑S ≤ k) (hT : #↑T ≤ k) : #↑(S ∪ T) ≤ k := by
  calc
    _ ≤ #↑S + #↑T := Cardinal.mk_union_le S T
    _ ≤ k + k := by gcongr
    _ = k := by rw [Cardinal.add_eq_max hk, max_self]

theorem card_image2_le {P Q W : Type u} (f : P → Q → W) {S : Set P} {T : Set Q}
    {k : Cardinal.{u}} (hk : ℵ₀ ≤ k) (hS : #↑S ≤ k) (hT : #↑T ≤ k) : #↑(Set.image2 f S T) ≤ k := by
  calc
    _ ≤ #↑S * #↑T := Cardinal.mk_image2_le
    _ ≤ k * k := by gcongr
    _ = k := by rw [Cardinal.mul_eq_max hk hk, max_self]

theorem card_generated_le (S : Set (∀ x, A x)) (k : Cardinal.{u}) (hk : ℵ₀ ≤ k)
    (hS : #↑S ≤ k) : #(generated S) ≤ k := by
  have hz : #↑({0} : Set (∀ x, A x)) ≤ k := by
    rw [Cardinal.mk_singleton]
    exact Cardinal.one_le_aleph0.trans hk
  have hi : #↑(Set.univ : Set (ULift.{u} ℤ)) ≤ k := by
    simpa only [Cardinal.mk_univ, Cardinal.mk_uLift, Cardinal.mk_int, Cardinal.lift_aleph0] using hk
  have h (n : ℕ) : #↑(growAt S n) ≤ k := by
    induction n with
    | zero => exact hS
    | succ n ih =>
      exact card_union_le hk (card_union_le hk (card_union_le hk (card_union_le hk ih hz)
        (card_image2_le _ hk ih ih)) (card_image2_le _ hk hi ih)) (card_image2_le _ hk ih ih)
  change #↑(⋃ n, growAt S n) ≤ k
  have he : (⋃ n, growAt S n) = ⋃ n : ULift.{u} ℕ, growAt S n.down := by
    ext a
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨n, hn⟩ => ⟨⟨n⟩, hn⟩, fun ⟨n, hn⟩ => ⟨n.down, hn⟩⟩
  rw [he]
  have hnat : #(ULift.{u} ℕ) ≤ k := by
    simpa only [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0] using hk
  have hsup : (⨆ n : ULift.{u} ℕ, #↑(growAt S n.down)) ≤ k := ciSup_le' fun n => h n.down
  calc
    _ ≤ #(ULift.{u} ℕ) * (⨆ n : ULift.{u} ℕ, #↑(growAt S n.down)) := Cardinal.mk_iUnion_le _
    _ ≤ k * k := by gcongr
    _ = k := by rw [Cardinal.mul_eq_max hk hk, max_self]

theorem card_sat_le {P : Type u} [AddCommGroup P] [Module.IsTorsionFree ℤ P]
    (H : Submodule ℤ P) (k : Cardinal.{u}) (hk : ℵ₀ ≤ k) (hH : #H ≤ k) : #(sat H) ≤ k := by
  classical
  have h (x : sat H) : ∃ n : ℤ, n ≠ 0 ∧ n • (x : P) ∈ H := x.property
  choose n hn hmem using h
  let f (x : sat H) : ULift.{u} ℤ × H := (⟨n x⟩, ⟨n x • (x : P), hmem x⟩)
  have hf : Function.Injective f := by
    intro a b hab
    have he := congrArg (fun p : ULift.{u} ℤ × H => p.1.down) hab
    have hv := congrArg (fun p : ULift.{u} ℤ × H => (p.2 : P)) hab
    change n a = n b at he
    change n a • (a : P) = n b • (b : P) at hv
    rw [← he] at hv
    exact Subtype.ext ((smul_right_injective (M := P) (hn a)) hv)
  calc
    _ ≤ #(ULift.{u} ℤ × H) := Cardinal.mk_le_of_injective hf
    _ = ℵ₀ * #H := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id,
      Cardinal.mk_uLift, Cardinal.mk_int, Cardinal.lift_aleph0]
    _ ≤ k * k := by gcongr
    _ = k := by rw [Cardinal.mul_eq_max hk hk, max_self]

end OMA.Mo75275

namespace OMA.Mo75275

universe u
variable {M : Type u} [AddCommGroup M]

theorem splitSubmodules (L U : Submodule ℤ M)
    [Module.Free ℤ (U ⧸ L.comap U.subtype)] :
    ∃ C : Submodule ℤ M, C ≤ U ∧ Disjoint L C ∧ U ≤ L ⊔ C ∧ Module.Free ℤ C := by
  let Q := L.comap U.subtype
  obtain ⟨f, hf⟩ := Q.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr Q.mkQ_surjective)
  have hf' (x : U ⧸ Q) : Q.mkQ (f x) = x := LinearMap.congr_fun hf x
  let g : U ⧸ Q →ₗ[ℤ] M := U.subtype.comp f
  refine ⟨g.range, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨b, rfl⟩
    exact (f b).property
  · rw [Submodule.disjoint_def]
    rintro a ha ⟨b, rfl⟩
    have he : Q.mkQ (f b) = 0 := (Submodule.Quotient.mk_eq_zero Q).2 ha
    have hb : b = 0 := (hf' b).symm.trans he
    rw [hb, map_zero]
  · intro a ha
    let b : U := ⟨a, ha⟩
    let c := Q.mkQ b
    have he : b - f c ∈ Q := by
      apply (Submodule.Quotient.mk_eq_zero Q).1
      change Q.mkQ (b - f c) = 0
      rw [map_sub, hf', sub_self]
    apply Submodule.mem_sup.mpr
    exact ⟨a - g c, he, g c, ⟨c, rfl⟩, sub_add_cancel _ _⟩
  · apply Module.Free.of_equiv (LinearEquiv.ofInjective g ?_)
    intro x y he
    have h' : f x = f y := Subtype.ext he
    simpa only [hf'] using congrArg Q.mkQ h'

theorem freeFromChain {I : Type*} [LinearOrder I] (hw : WellFounded ((· < ·) : I → I → Prop))
    (L U : I → Submodule ℤ M)
    (hstep : ∀ i j, j < i → U j ≤ L i)
    (hprev : ∀ i, L i ≤ ⨆ j : {j // j < i}, U j)
    (htop : (⨆ i, U i) = ⊤)
    (hf : ∀ i, Module.Free ℤ (U i ⧸ (L i).comap (U i).subtype)) : Module.Free ℤ M := by
  classical
  have hs (i : I) := @splitSubmodules M _ (L i) (U i) (hf i)
  choose C hC hdis hUC hfree using hs
  have hspan : (⨆ i, C i) = ⊤ := by
    have hU (i : I) : U i ≤ ⨆ j, C j := by
      induction i using hw.induction with
      | _ i ih =>
        exact (hUC i).trans (sup_le ((hprev i).trans (iSup_le fun j => ih j j.property)) (le_iSup C i))
    rw [← htop]
    exact le_antisymm (iSup_le fun i => (hC i).trans (le_iSup U i)) (iSup_le hU)
  have hInd : iSupIndep C := by
    apply iSupIndep_iff_supIndep.2
    intro s
    induction s using Finset.induction_on_max with
    | empty => exact Finset.supIndep_empty _
    | insert i s hi ih =>
      exact ih.insert ((hdis i).symm.mono_right (Finset.sup_le fun j hj => (hC j).trans (hstep i j (hi j hj))))
  haveI : ∀ i, Module.Free ℤ (C i) := hfree
  have hInt := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hInd hspan
  exact Module.Free.of_equiv (LinearEquiv.ofBijective (DirectSum.coeLinearMap C) hInt)

end OMA.Mo75275

namespace OMA.Mo75275

universe u
variable {M : Type u} [AddCommGroup M]

-- A finite set of coordinate homomorphisms suffices on the saturation of a finite span.
theorem finiteSat {I : Type u} (r : I → M →ₗ[ℤ] ℤ)
    (hr : ∀ a, (∀ i, r i a = 0) → a = 0)
    (H : Submodule ℤ M) (hH : H.FG) : Module.Finite ℤ (sat H) := by
  classical
  have : Module.IsTorsionFree ℤ M := by
    constructor
    intro n hn a b he
    apply sub_eq_zero.mp
    apply hr
    intro i
    have h := congrArg (r i) he
    simp only [map_smul] at h
    rw [map_sub, (smul_right_injective (M := ℤ) hn.ne_zero h), sub_self]
  have := Module.Finite.of_fg hH
  have : Module.IsTorsionFree ℤ H := inferInstance
  have : Module.Free ℤ H := Module.free_of_finite_type_torsion_free'
  let row (i : I) := (r i).comp H.subtype
  have hfg : (Submodule.span ℤ (Set.range row)).FG := IsNoetherian.noetherian _
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (Set.range row)).1 hfg
  have hex (t : ↑T) : ∃ i, row i = t.val := hT t.property
  choose j hj using hex
  let f : sat H →ₗ[ℤ] (↑T → ℤ) := LinearMap.pi fun t => (r (j t)).comp (sat H).subtype
  apply Module.Finite.of_injective f
  apply LinearMap.ker_eq_bot.1
  apply le_antisymm _ bot_le
  intro a ha
  have hfa : f a = 0 := ha
  obtain ⟨n, hn, hna⟩ := a.property
  let b : H := ⟨n • a.val, hna⟩
  have hb : n • a.val = 0 := by
    apply hr
    intro i
    have hmem : row i ∈ Submodule.span ℤ (↑T : Set _) := by
      rw [← hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hle : Submodule.span ℤ (↑T : Set _) ≤ (LinearMap.applyₗ (M₂ := ℤ) b).ker := by
      apply Submodule.span_le.2
      intro t ht
      let tt : ↑T := ⟨t, ht⟩
      have he := congrFun hfa tt
      change r (j tt) a.val = 0 at he
      change t b = 0
      have hj' : row (j tt) = t := hj tt
      rw [← hj']
      change r (j tt) (n • a.val) = 0
      rw [map_smul, he, smul_zero]
    exact hle hmem
  exact (Submodule.mem_bot ℤ).mpr (Subtype.ext ((smul_eq_zero.mp hb).resolve_left hn))

theorem countableFree (E : CompactEval M) [Countable M] : Module.Free ℤ M := by
  classical
  have hfin (x : E.X) := E.free x
  let I := Σ x : E.X, Module.Free.ChooseBasisIndex ℤ (E.A x)
  let r (i : I) : M →ₗ[ℤ] ℤ :=
    (((Module.Free.chooseBasis ℤ (E.A i.1)).coord i.2)).comp (E.ev i.1)
  have hr (m : M) (hm : ∀ i, r i m = 0) : m = 0 := by
    apply E.separate m
    intro x
    apply (Module.Free.chooseBasis ℤ (E.A x)).repr.injective
    ext i
    have h := hm ⟨x, i⟩
    change (Module.Free.chooseBasis ℤ (E.A x)).coord i (E.ev x m) = 0 at h
    simpa only [Module.Basis.coord_apply, map_zero, Finsupp.zero_apply] using h
  have hs : (Set.univ : Set M).Countable := Set.to_countable _
  obtain ⟨e, he⟩ := hs.exists_surjective ⟨0, Set.mem_univ _⟩
  let f (n : ℕ) : M := (e n).val
  have hf : Function.Surjective f := fun m => by
    obtain ⟨n, hn⟩ := he ⟨m, Set.mem_univ _⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  let U (i : ℕ) := sat (Submodule.span ℤ (f '' Set.Iic i))
  let L (i : ℕ) := sat (Submodule.span ℤ (f '' Set.Iio i))
  apply freeFromChain Nat.lt_wfRel.wf L U
  · intro i j hji
    exact sat_monotone (Submodule.span_mono (Set.image_mono fun k hk => lt_of_le_of_lt hk hji))
  · intro i
    cases i with
    | zero =>
      intro a ha
      have hset : Set.Iio (0 : ℕ) = ∅ := by ext n; simp
      obtain ⟨n, hn, hna⟩ := ha
      have hzero : n • a = 0 := by simpa [hset] using hna
      have ha0 : a = 0 := by
        apply hr
        intro j
        have hj := congrArg (r j) hzero
        rw [map_smul, map_zero, smul_eq_zero] at hj
        exact hj.resolve_left hn
      rw [ha0]
      exact Submodule.zero_mem _
    | succ i =>
      have heq : Set.Iio (i + 1) = Set.Iic i := by ext j; simp [Nat.lt_succ_iff]
      change sat (Submodule.span ℤ (f '' Set.Iio (i+1))) ≤ _
      rw [heq]
      exact le_iSup (fun j : {j // j < i+1} => U j) ⟨i, Nat.lt_succ_self _⟩
  · apply top_unique
    intro a _
    obtain ⟨n, rfl⟩ := hf a
    exact le_iSup U n (le_sat _ (Submodule.subset_span ⟨n, Set.mem_Iic.mpr le_rfl, rfl⟩))
  · intro i
    have : Module.Finite ℤ (U i) := finiteSat r hr _
      ((Submodule.fg_def).2 ⟨_, (Set.finite_Iic i).image f, rfl⟩)
    have : Module.IsTorsionFree ℤ (U i ⧸ (L i).comap (U i).subtype) :=
      torsionfree_quotient _ (fun n a hn ha => sat_smul hn (show n • a.val ∈ L i from ha))
    exact Module.free_of_finite_type_torsion_free'

end OMA.Mo75275

namespace OMA.Mo75275

universe u

theorem finite_prefix {I P : Type u} [LinearOrder I] (f : I → P) (i : I)
    (T : Finset P) (hT : (↑T : Set P) ⊆ f '' Set.Iio i) :
    T = ∅ ∨ ∃ j < i, (↑T : Set P) ⊆ f '' Set.Iic j := by
  classical
  induction T using Finset.induction_on with
  | empty => exact Or.inl rfl
  | insert a T ha ih =>
    obtain ⟨j, hji, rfl⟩ := hT (Finset.mem_insert_self _ _)
    have hT' : (↑T : Set P) ⊆ f '' Set.Iio i := fun b hb => hT (Finset.mem_insert_of_mem hb)
    right
    rcases ih hT' with h | ⟨k, hki, hk⟩
    · subst T
      exact ⟨j, hji, by
        intro b hb
        have he : b = f j := by simpa using hb
        exact ⟨j, le_rfl, he.symm⟩⟩
    · refine ⟨max j k, max_lt hji hki, ?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ⟨j, le_max_left _ _, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := hk hb
        exact ⟨q, hq.trans (le_max_right _ _), rfl⟩

set_option maxHeartbeats 800000 in
theorem freeByCardinal (c : Cardinal.{u}) : ∀ (M : Type u) [AddCommGroup M],
    #M = c → CompactEval M → Module.Free ℤ M := by
  induction c using Cardinal.lt_wf.induction with
  | _ c ih =>
    intro M _ hM E
    classical
    by_cases hc : c ≤ ℵ₀
    · have : Countable M := Cardinal.mk_le_aleph0_iff.mp (hM.symm ▸ hc)
      exact countableFree E
    let F := ufEval E
    letI : TopologicalSpace F.X := F.top
    letI : CompactSpace F.X := F.compact
    let P := ∀ x, F.A x
    haveI (x : F.X) : Module.Free ℤ (F.A x) := F.free x
    haveI : Module.IsTorsionFree ℤ P := by dsimp [P]; infer_instance
    let ev : M →ₗ[ℤ] P := LinearMap.pi F.ev
    have hinj : Function.Injective ev := by
      intro a b hab
      apply sub_eq_zero.mp
      apply F.separate
      intro x
      change F.ev x (a - b) = 0
      rw [map_sub]
      have hx : F.ev x a = F.ev x b := congrFun hab x
      rw [hx, sub_self]
    have hcl (a : M) : IsClopen {x | ev a x = 0} := ⟨F.zero_closed a, F.zero_open a⟩
    have hlocal (a : M) : ev a ∈ localModule ev :=
      fun x => ⟨a, Set.univ, isOpen_univ, Set.mem_univ _, fun _ _ => rfl⟩
    let I := c.ord.ToType
    let en : I ≃ M := Classical.choice (Cardinal.eq.mp (by
      change #c.ord.ToType = #M
      rw [Cardinal.mk_toType, Cardinal.card_ord, hM]))
    let f : I → P := fun i => ev (en i)
    let G (s : Set I) := generated (f '' s)
    have hG (s : Set I) : G s ≤ localModule ev := by
      apply generated_le (localModule ev)
      · rintro a ⟨i, hi, rfl⟩
        exact hlocal _
      · exact fun a ha b hb => local_cut ev hcl ha hb
    -- Saturate the cut closures of the strict and inclusive prefixes inside the original group.
    let L (i : I) := (sat (G (Set.Iio i))).comap ev
    let U (i : I) := (sat (G (Set.Iic i))).comap ev
    apply freeFromChain (wellFounded_lt : WellFounded ((· < ·) : I → I → Prop)) L U
    · intro i j hji
      exact Submodule.comap_mono (sat_monotone (generated_mono
        (Set.image_mono fun k hk => lt_of_le_of_lt hk hji)))
    · intro i a ha
      obtain ⟨n, hn, hna⟩ := ha
      obtain ⟨T, hT, hmem⟩ := generated_finite hna
      rcases finite_prefix f i T hT with h | ⟨j, hji, hj⟩
      · subst T
        have he : n • ev a = 0 := by
          simpa only [Finset.coe_empty, generated_empty, Submodule.mem_bot] using hmem
        have ha0 : a = 0 := hinj (by
          rw [map_zero]
          exact (smul_eq_zero.mp he).resolve_left hn)
        rw [ha0]
        exact Submodule.zero_mem _
      · exact le_iSup (fun j : {j // j < i} => U j) ⟨j, hji⟩
          ⟨n, hn, generated_mono hj hmem⟩
    · apply top_unique
      intro a _
      refine le_iSup U (en.symm a) (le_sat _ (subset_generated _ ?_))
      exact ⟨en.symm a, Set.mem_Iic.mpr le_rfl, by simp [f]⟩
    · intro i
      let Q := (L i).comap (U i).subtype
      have hIio : #↑(Set.Iio i) < c := by
        have h := Cardinal.lt_ord.1 (Ordinal.typein_lt_self (o := c.ord) i)
        rw [Ordinal.card_typein] at h
        exact h
      let k := max ℵ₀ (#↑(Set.Iio i))
      have hk : ℵ₀ ≤ k := le_max_left _ _
      have hkc : k < c := max_lt (lt_of_not_ge hc) hIio
      have hIic : #↑(Set.Iic i) ≤ k := by
        have he : Set.Iic i = Set.Iio i ∪ {i} := by
          ext j
          simpa only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff] using
            (le_iff_lt_or_eq : j ≤ i ↔ j < i ∨ j = i)
        rw [he]
        apply card_union_le hk (le_max_right _ _)
        rw [Cardinal.mk_singleton]
        exact Cardinal.one_le_aleph0.trans hk
      have hcard : #(G (Set.Iic i)) ≤ k := card_generated_le _ k hk
        (Cardinal.mk_image_le.trans hIic)
      have hU : #(U i) ≤ k := by
        calc
          _ ≤ #(sat (G (Set.Iic i))) := Cardinal.mk_le_of_injective (f :=
            fun a : U i => (⟨ev a.val, a.property⟩ : sat (G (Set.Iic i))))
            (fun a b he => Subtype.ext (hinj (congrArg Subtype.val he)))
          _ ≤ k := card_sat_le _ k hk hcard
      have hQ : #(U i ⧸ Q) < c := ((Cardinal.mk_le_of_surjective Q.mkQ_surjective).trans hU).trans_lt hkc
      apply ih _ hQ (U i ⧸ Q) rfl
      exact pairEval ev hcl (ev.comp (U i).subtype) (fun a => hlocal a.val) F.finite F.free
        (G (Set.Iio i)) (hG _) (generated_cut _)

end OMA.Mo75275

namespace OMA.Mo75275

universe u

noncomputable def germMap {X : Type u} [TopologicalSpace X]
    (S : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X)) (x : X) :
    S.presheaf.obj (op ⊤) →ₗ[ℤ] S.presheaf.stalk x :=
  (S.presheaf.germ ⊤ x (by trivial)).hom.toIntLinearMap

theorem germZeroOpen {X : Type u} [TopologicalSpace X]
    (S : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X))
    (s : S.presheaf.obj (op ⊤)) : IsOpen {x | germMap S x s = 0} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h : S.presheaf.germ ⊤ x (by trivial) s = S.presheaf.germ ⊤ x (by trivial) 0 := by
    change germMap S x s = germMap S x 0
    rw [map_zero]
    exact hx
  obtain ⟨W, hxW, i, j, hW⟩ :=
    S.presheaf.germ_eq x (U := ⊤) (V := ⊤) (by trivial) (by trivial) s 0 h
  refine Filter.mem_of_superset (W.isOpen.mem_nhds hxW) ?_
  intro y hy
  have hy' := S.presheaf.germ_ext (hxU := by trivial) (hxV := by trivial) W hy i j hW
  change germMap S y s = germMap S y 0 at hy'
  change germMap S y s = 0
  simpa only [map_zero] using hy'

theorem germSeparates {X : Type u} [TopologicalSpace X]
    (S : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X))
    (s : S.presheaf.obj (op ⊤)) (hs : ∀ x, germMap S x s = 0) : s = 0 := by
  classical
  have h (x : X) : ∃ W : Opens X, x ∈ W ∧
      S.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op s = 0 := by
    have h' : S.presheaf.germ ⊤ x (by trivial) s = S.presheaf.germ ⊤ x (by trivial) 0 := by
      change germMap S x s = germMap S x 0
      rw [map_zero]
      exact hs x
    obtain ⟨W, hxW, i, j, hW⟩ :=
      S.presheaf.germ_eq x (U := ⊤) (V := ⊤) (by trivial) (by trivial) s 0 h'
    have hi : i = homOfLE le_top := Subsingleton.elim _ _
    rw [hi] at hW
    exact ⟨W, hxW, hW.trans (map_zero _)⟩
  choose U hU hres using h
  have htop : iSup U = ⊤ := by
    apply le_antisymm le_top
    intro x _
    exact (le_iSup U x) (hU x)
  let i : iSup U ⟶ (⊤ : Opens X) := eqToHom htop
  have heq : S.presheaf.map i.op s = 0 := by
    apply S.eq_of_locally_eq U
    intro x
    change S.presheaf.map (homOfLE (le_iSup U x)).op (S.presheaf.map i.op s) =
      S.presheaf.map (homOfLE (le_iSup U x)).op 0
    rw [map_zero]
    have hc : i.op ≫ (homOfLE (le_iSup U x)).op = (homOfLE (le_top : U x ≤ ⊤)).op :=
      Subsingleton.elim _ _
    rw [← ConcreteCategory.comp_apply, ← S.presheaf.map_comp, hc]
    exact hres x
  haveI : IsIso i := by
    dsimp [i]
    infer_instance
  have he : Function.LeftInverse (S.presheaf.map (inv i.op)) (S.presheaf.map i.op) := by
    intro t
    rw [← ConcreteCategory.comp_apply, ← S.presheaf.map_comp, IsIso.hom_inv_id,
      S.presheaf.map_id, ConcreteCategory.id_apply]
  apply he.injective
  simpa only [map_zero] using heq

end OMA.Mo75275

theorem OMA.solution : @OMA.S_mo_75275.claim := by
  intro X _ _ S hS
  let E : OMA.Mo75275.CompactEval (S.presheaf.obj (op ⊤)) := {
    X := X
    top := inferInstance
    compact := inferInstance
    A := S.presheaf.stalk
    finite := fun x => (hS x).2
    free := fun x => (hS x).1
    ev := OMA.Mo75275.germMap S
    zero_open := OMA.Mo75275.germZeroOpen S
    separate := OMA.Mo75275.germSeparates S }
  exact OMA.Mo75275.freeByCardinal _ _ rfl E
