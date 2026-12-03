import OMAStatements.S_mo_223124

open CategoryTheory Topology

namespace OMA.Mo223124

noncomputable section

universe u v
abbrev G := Equiv.Perm ℕ
abbrev V := Bool → G → ℝ

-- The positive cone on the join of two discrete copies of the permutation group.
-- Each cell uses one coordinate from each copy.
def cell (a b : G) : Set V :=
  {p | (∀ i g, 0 ≤ p i g) ∧ (∀ g ≠ a, p false g = 0) ∧
    (∀ g ≠ b, p true g = 0) ∧ 0 < p false a + p true b}

def D := {p : V // ∃ a b, p ∈ cell a b}

instance : TopologicalSpace D := inferInstanceAs (TopologicalSpace (Subtype _))

lemma cell_convex (a b : G) : Convex ℝ (cell a b) := by
  intro p hp q hq s t hs ht hst
  rcases hp with ⟨hp0, hp1, hp2, hp3⟩
  rcases hq with ⟨hq0, hq1, hq2, hq3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i g
    change 0 ≤ s * p i g + t * q i g
    exact add_nonneg (mul_nonneg hs (hp0 _ _)) (mul_nonneg ht (hq0 _ _))
  · intro g hg
    change s * p false g + t * q false g = 0
    simp [hp1 g hg, hq1 g hg]
  · intro g hg
    change s * p true g + t * q true g = 0
    simp [hp2 g hg, hq2 g hg]
  · change 0 < (s * p false a + t * q false a) + (s * p true b + t * q true b)
    have h : 0 < s ∨ 0 < t := by
      by_cases h : 0 < s
      · exact Or.inl h
      · exact Or.inr (by linarith)
    rcases h with h | h
    · nlinarith [mul_pos h hp3, mul_nonneg ht hq3.le]
    · nlinarith [mul_nonneg hs hp3.le, mul_pos h hq3]

def vertex (i : Bool) (a : G) : V := by
  classical
  exact fun j g => if j = i ∧ g = a then 1 else 0

lemma left_mem (a b : G) : vertex false a ∈ cell a b := by
  classical
  refine ⟨fun i g => ?_, fun g h => ?_, fun g h => ?_, ?_⟩
  · unfold vertex
    split <;> norm_num
  · simp [vertex, h]
  · simp [vertex]
  · norm_num [vertex]

lemma right_mem (a b : G) : vertex true b ∈ cell a b := by
  classical
  refine ⟨fun i g => ?_, fun g h => ?_, fun g h => ?_, ?_⟩
  · unfold vertex
    split <;> norm_num
  · simp [vertex]
  · simp [vertex, h]
  · norm_num [vertex]

def left (a : G) : D := ⟨vertex false a, a, 1, left_mem _ _⟩
def right (b : G) : D := ⟨vertex true b, 1, b, right_mem _ _⟩

lemma joined_cell {p q : D} {a b : G}
    (hp : p.val ∈ cell a b) (hq : q.val ∈ cell a b) : Joined p q := by
  have hc := (cell_convex a b).isPathConnected ⟨p.val, hp⟩
  have hj : Joined (⟨p.val, hp⟩ : cell a b) ⟨q.val, hq⟩ := by
    let : PathConnectedSpace (cell a b) := isPathConnected_iff_pathConnectedSpace.mp hc
    exact PathConnectedSpace.joined _ _
  let f : cell a b → D := fun x => ⟨x.val, a, b, x.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  exact hj.map hf

instance : PathConnectedSpace D := by
  refine ⟨⟨left 1⟩, ?_⟩
  intro p q
  obtain ⟨a, b, hp⟩ := p.property
  obtain ⟨c, d, hq⟩ := q.property
  exact (joined_cell (q := left a) hp (left_mem a b)).trans
    ((joined_cell (p := left a) (q := right 1) (left_mem a 1) (right_mem a 1)).trans
    ((joined_cell (p := right 1) (q := left c) (right_mem c 1) (left_mem c 1)).trans
    (joined_cell (p := left c) (left_mem c d) hq)))

def translate (k : G) (p : D) : D := by
  refine ⟨fun i g => p.val i (k⁻¹ * g), ?_⟩
  obtain ⟨a, b, hp0, hp1, hp2, hp3⟩ := p.property
  refine ⟨k * a, k * b, fun i g => hp0 _ _, ?_, ?_, ?_⟩
  · intro g hg
    apply hp1
    intro he
    apply hg
    simpa using congrArg (fun x => k * x) he
  · intro g hg
    apply hp2
    intro he
    apply hg
    simpa using congrArg (fun x => k * x) he
  · simpa using hp3

instance : MulAction G D where
  smul := translate
  one_smul p := Subtype.ext (by
    funext i g
    change p.val i ((1 : G)⁻¹ * g) = p.val i g
    simp)
  mul_smul k l p := Subtype.ext (by
    funext i g
    change p.val i ((k * l)⁻¹ * g) = p.val i (l⁻¹ * (k⁻¹ * g))
    simp [mul_assoc])

lemma smul_val (k : G) (p : D) (i : Bool) (g : G) :
    (k • p).val i g = p.val i (k⁻¹ * g) := rfl

instance : ContinuousConstSMul G D where
  continuous_const_smul k := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_pi fun g =>
      (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

def star (i : Bool) (g : G) : Set D := {p | 0 < p.val i g}

lemma star_open (i : Bool) (g : G) : IsOpen (star i g) :=
  isOpen_lt continuous_const
    ((continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val))

lemma exists_star (p : D) : ∃ i g, p ∈ star i g := by
  obtain ⟨a, b, _, _, _, h⟩ := p.property
  by_cases ha : 0 < p.val false a
  · exact ⟨false, a, ha⟩
  · exact ⟨true, b, by change 0 < p.val true b; linarith⟩

lemma star_unique {i : Bool} {g k : G} {p : D}
    (h : p ∈ star i g) (hk : k • p ∈ star i g) : k = 1 := by
  obtain ⟨a, b, _, ha, hb, _⟩ := p.property
  change 0 < p.val i g at h
  change 0 < p.val i (k⁻¹ * g) at hk
  suffices he : k⁻¹ * g = g by
    have hi : k⁻¹ = 1 := mul_right_cancel (b := g) (by simpa using he)
    simpa using congrArg Inv.inv hi
  cases i
  · have hg : g = a := by by_contra hn; rw [ha _ hn] at h; exact (lt_irrefl _ h)
    have hkg : k⁻¹ * g = a := by
      by_contra hn
      rw [ha _ hn] at hk
      exact lt_irrefl _ hk
    exact hkg.trans hg.symm
  · have hg : g = b := by by_contra hn; rw [hb _ hn] at h; exact (lt_irrefl _ h)
    have hkg : k⁻¹ * g = b := by
      by_contra hn
      rw [hb _ hn] at hk
      exact lt_irrefl _ hk
    exact hkg.trans hg.symm


abbrev Orb (X : Type v) [MulAction G X] := MulAction.orbitRel.Quotient G X

abbrev orbitMk {X : Type v} [MulAction G X] (x : X) : Orb X := Quotient.mk (MulAction.orbitRel G X) x

lemma orbit_eq {X : Type v} [MulAction G X] {x y : X} :
    orbitMk x = orbitMk y ↔ ∃ k : G, k • y = x := by
  exact Quotient.eq.trans MulAction.orbitRel_apply

lemma orbit_open {X : Type v} [TopologicalSpace X] [MulAction G X]
    [ContinuousConstSMul G X] : IsOpenMap (orbitMk (X := X)) := by
  intro U hU
  change IsOpen ((orbitMk (X := X)) ⁻¹' (orbitMk '' U))
  have hs : (orbitMk (X := X)) ⁻¹' (orbitMk '' U) = ⋃ k : G, (fun x : X => k • x) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, orbit_eq]
    constructor
    · rintro ⟨y, hy, k, hk⟩
      exact ⟨k, hk ▸ hy⟩
    · intro ⟨k, hk⟩
      exact ⟨k • x, hk, k, rfl⟩
  rw [hs]
  exact isOpen_iUnion fun k => hU.preimage (continuous_const_smul k)

abbrev B := Orb D
abbrev E (A : Type u) [MulAction G A] := Orb (D × A)

def proj {A : Type u} [MulAction G A] : E A → B :=
  Quotient.lift (fun x : D × A => orbitMk x.1) (by
    intro x y h
    obtain ⟨k, hk⟩ := orbit_eq.mp (Quotient.sound h)
    exact orbit_eq.mpr ⟨k, congrArg Prod.fst hk⟩)

lemma proj_cont {A : Type u} [MulAction G A] [TopologicalSpace A] :
    Continuous (proj (A := A)) :=
  (continuous_quotient_mk'.comp continuous_fst).quotient_lift _

lemma quotient_connected {A : Type u} [MulAction G A] [TopologicalSpace A]
    [Nonempty A] (ht : ∀ a b : A, ∃ k : G, k • a = b) : PathConnectedSpace (E A) := by
  refine ⟨⟨orbitMk (left 1, Classical.choice inferInstance)⟩, ?_⟩
  intro p q
  induction p using Quotient.inductionOn with
  | _ p =>
    induction q using Quotient.inductionOn with
    | _ q =>
      obtain ⟨k, hk⟩ := ht q.2 p.2
      have hq : orbitMk (k • q.1, p.2) = orbitMk q :=
        orbit_eq.mpr ⟨k, Prod.ext rfl hk⟩
      change Joined (orbitMk p) (orbitMk q)
      rw [← hq]
      exact (PathConnectedSpace.joined p.1 (k • q.1)).map
        (continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const))

-- Every orbit meets a chosen star in at most one point. Over its image the
-- quotient of the product is therefore a product with the original discrete fiber.
lemma proj_cover {A : Type u} [MulAction G A] [TopologicalSpace A]
    [DiscreteTopology A] : IsCoveringMap (proj (A := A)) := by
  let : ContinuousConstSMul G A := ⟨fun _ => continuous_of_discreteTopology⟩
  rintro x
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨i, g, hp⟩ := exists_star p
    let U := star i g
    let W := (orbitMk (X := D)) '' U
    have hW : IsOpen W := orbit_open _ (star_open i g)
    have hpre : IsOpen (proj (A := A) ⁻¹' W) := hW.preimage proj_cont
    let q₁ : U → W := fun z => ⟨orbitMk z.val, z.val, z.property, rfl⟩
    let q₂ : U × A → (proj (A := A) ⁻¹' W) := fun z =>
      ⟨orbitMk (z.1.val, z.2), z.1.val, z.1.property, rfl⟩
    have b₁ : Function.Bijective q₁ := by
      constructor
      · intro z w h
        obtain ⟨k, hk⟩ := orbit_eq.mp (congrArg Subtype.val h)
        have h1 := star_unique w.property (hk ▸ z.property)
        subst k
        exact Subtype.ext (by simpa using hk.symm)
      · rintro ⟨z, w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, rfl⟩
    have b₂ : Function.Bijective q₂ := by
      constructor
      · intro z w h
        obtain ⟨k, hk⟩ := orbit_eq.mp (congrArg Subtype.val h)
        have hk₁ : k • w.1.val = z.1.val := congrArg Prod.fst hk
        have h1 := star_unique w.1.property (hk₁ ▸ z.1.property)
        subst k
        have he : (w.1.val, w.2) = (z.1.val, z.2) := by simpa using hk
        have hleft : z.1.val = w.1.val := congrArg Prod.fst he.symm
        have hright : z.2 = w.2 := congrArg (fun x : D × A => x.2) he.symm
        exact Prod.ext (Subtype.ext hleft) hright
      · rintro ⟨z, hz⟩
        induction z using Quotient.inductionOn with
        | _ z =>
          obtain ⟨w, hw, he⟩ := hz
          obtain ⟨k, hk⟩ := orbit_eq.mp he
          refine ⟨(⟨w, hw⟩, k • z.2), Subtype.ext ?_⟩
          exact orbit_eq.mpr ⟨k, Prod.ext hk rfl⟩
    have c₁ : Continuous q₁ :=
      (continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _
    have c₂ : Continuous q₂ := (continuous_quotient_mk'.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk _
    have o₁ : IsOpenMap q₁ :=
      (orbit_open.comp (star_open i g).isOpenMap_subtype_val).subtype_mk _
    have o₂ : IsOpenMap q₂ := (orbit_open.comp
      ((star_open i g).isOpenMap_subtype_val.prodMap IsOpenMap.id)).subtype_mk _
    let h₁ := (Equiv.ofBijective q₁ b₁).toHomeomorphOfContinuousOpen c₁ o₁
    let h₂ := (Equiv.ofBijective q₂ b₂).toHomeomorphOfContinuousOpen c₂ o₂
    have hev : IsEvenlyCovered (proj (A := A)) (orbitMk p) A := by
      refine ⟨inferInstance, W, ⟨p, hp, rfl⟩, hW, hpre,
        h₂.symm.trans (h₁.prodCongr (Homeomorph.refl A)), ?_⟩
      intro z
      obtain ⟨w, rfl⟩ := b₂.surjective z
      change ((h₁ (h₂.symm (h₂ w)).1 : W) : B) = proj (q₂ w).val
      rw [Homeomorph.symm_apply_apply]
      rfl
    exact hev.to_isEvenlyCovered_preimage

end
end OMA.Mo223124

open CategoryTheory Topology
open OMA.S_mo_223124

namespace OMA.Mo223124

noncomputable section

universe u v
abbrev SX (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

def smap {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    C(SX m, SX n) :=
  ⟨stdSimplex.map f.toOrderHom, stdSimplex.continuous_map _⟩

lemma smap_vertex {m n : ℕ} (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (a : Fin (m + 1)) :
    smap f (stdSimplex.vertex a) = stdSimplex.vertex (f.toOrderHom a) :=
  stdSimplex.map_vertex _ _

def singEval {C : Type u} [SmallCategory C] {X : TopCat.{u}} {n : ℕ}
    (l : nerve C ⟶ TopCat.toSSet.obj X) (s : ComposableArrows C n) : C(SX n, X) :=
  (l.app (Opposite.op (SimplexCategory.mk n)) s).down.hom.comp
    ⟨ULift.up, continuous_uliftUp⟩

def subsimplex {C : Type u} [SmallCategory C] {m n : ℕ}
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (s : ComposableArrows C n) : ComposableArrows C m :=
  s.whiskerLeft (SimplexCategory.toCat.map f).toFunctor

lemma singEval_natural {C : Type u} [SmallCategory C] {X : TopCat.{u}} {m n : ℕ}
    (l : nerve C ⟶ TopCat.toSSet.obj X)
    (f : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (s : ComposableArrows C n) :
    singEval l (subsimplex f s) = (singEval l s).comp (smap f) := by
  ext z
  have h := ConcreteCategory.congr_hom (l.naturality f.op) s
  exact congrArg (fun a => a.down.hom (ULift.up z)) h

lemma liftStd {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : IsCoveringMap p) {n : ℕ} (f : C(SX n, Y))
    (a : Fin (n + 1)) (x : X) (hx : p x = f (stdSimplex.vertex a)) :
    ∃ F : C(SX n, X), F (stdSimplex.vertex a) = x ∧ p ∘ F = f := by
  let : ContractibleSpace (SX n) :=
    (convex_stdSimplex ℝ _).contractibleSpace ⟨_, (stdSimplex.vertex a).property⟩
  let : LocallyPathConnectedSpace (SX n) :=
    Convex.locallyPathConnectedSpace _ (convex_stdSimplex ℝ _)
  exact (hp.existsUnique_continuousMap_lifts f _ x hx).exists

lemma eqStd {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : IsCoveringMap p) {n : ℕ} (f g : C(SX n, X))
    (he : p ∘ f = p ∘ g) (a : Fin (n + 1))
    (ha : f (stdSimplex.vertex a) = g (stdSimplex.vertex a)) : f = g := by
  let : PathConnectedSpace (SX n) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_stdSimplex ℝ _).isPathConnected ⟨_, (stdSimplex.vertex a).property⟩)
  exact DFunLike.coe_injective (hp.eq_of_comp_eq f.continuous g.continuous he _ ha)

def pointFace {n : ℕ} (a : Fin (n + 1)) : SimplexCategory.mk 0 ⟶ SimplexCategory.mk n :=
  SimplexCategory.Hom.mk ⟨fun _ => a, fun _ _ _ => le_rfl⟩

lemma vertex_eval {C : Type u} [SmallCategory C] {X : TopCat.{u}} {n : ℕ}
    (l : nerve C ⟶ TopCat.toSSet.obj X) (s : ComposableArrows C n) (a : Fin (n + 1)) :
    singEval l s (stdSimplex.vertex a) =
      singEval l (ComposableArrows.mk₀ (s.obj a)) (stdSimplex.vertex (0 : Fin 1)) := by
  have h : subsimplex (pointFace a) s = ComposableArrows.mk₀ (s.obj a) :=
    ComposableArrows.ext₀ rfl
  have hn := congrArg (fun f : C(SX 0, X) => f (stdSimplex.vertex (0 : Fin 1)))
    (singEval_natural l (pointFace a) s)
  rw [h] at hn
  change _ = singEval l s (smap (pointFace a) (stdSimplex.vertex (0 : Fin 1))) at hn
  rw [smap_vertex] at hn
  exact hn.symm

def arrowSimplex {I : Type u} [SmallCategory I] {i j : I} (f : i ⟶ j) :
    ComposableArrows (Over j) 1 :=
  ComposableArrows.mk₁ (Over.homMk f (show f ≫ 𝟙 j = f from Category.comp_id _)
    : Over.mk f ⟶ Over.mk (𝟙 j))

lemma eval_cross {I : Type u} [SmallCategory I] {F : I ⥤ TopCat.{u}}
    (H : homotopyLimitPoints F) {i j : I} (f : i ⟶ j) {n : ℕ}
    (s : ComposableArrows (Over i) n) :
    singEval (H.val j) (((Over.map f).mapComposableArrows n).obj s) =
      (F.map f).hom.comp (singEval (H.val i) s) := by
  ext z
  have h := congrArg (fun (l : nerve (Over i) ⟶ TopCat.toSSet.obj (F.obj j)) =>
    l.app (Opposite.op (SimplexCategory.mk n)) s) (H.property f)
  exact congrArg (fun a => a.down.hom (ULift.up z)) h


section Thin

variable {I : Type u} [SmallCategory I] [∀ i j : I, Subsingleton (i ⟶ j)]

instance overThin (k : I) (a b : Over k) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

def tri {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (t : i ⟶ k) :
    ComposableArrows (Over k) 2 :=
  ComposableArrows.mk₂
    (Over.homMk f (Subsingleton.elim _ _) : Over.mk t ⟶ Over.mk g)
    (Over.homMk g (Category.comp_id _) : Over.mk g ⟶ Over.mk (𝟙 k))

lemma edge02 {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (t : i ⟶ k) :
    subsimplex (SimplexCategory.δ (1 : Fin 3)) (tri f g t) = arrowSimplex t := by
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  · rfl
  · rfl
  · exact Subsingleton.elim _ _

lemma edge12 {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (t : i ⟶ k) :
    subsimplex (SimplexCategory.δ (0 : Fin 3)) (tri f g t) = arrowSimplex g := by
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  · rfl
  · rfl
  · exact Subsingleton.elim _ _

lemma edge01 {i j k : I} (f : i ⟶ j) (g : j ⟶ k) (t : i ⟶ k) :
    subsimplex (SimplexCategory.δ (2 : Fin 3)) (tri f g t) =
      ((Over.map g).mapComposableArrows 1).obj (arrowSimplex f) := by
  have h₀ : (subsimplex (SimplexCategory.δ (2 : Fin 3)) (tri f g t)).left =
      (((Over.map g).mapComposableArrows 1).obj (arrowSimplex f)).left := by
    change Over.mk t = Over.mk (f ≫ g)
    rw [show t = f ≫ g from Subsingleton.elim _ _]
  have h₁ : (subsimplex (SimplexCategory.δ (2 : Fin 3)) (tri f g t)).right =
      (((Over.map g).mapComposableArrows 1).obj (arrowSimplex f)).right := by
    change Over.mk g = Over.mk (𝟙 j ≫ g)
    rw [Category.id_comp]
  apply ComposableArrows.ext₁ h₀ h₁
  exact Subsingleton.elim _ _

end Thin

section

variable {I : Type u} [SmallCategory I]

def hpVertex {F : I ⥤ TopCat.{u}} (H : homotopyLimitPoints F) (i : I) : F.obj i :=
  singEval (H.val i) (ComposableArrows.mk₀ (Over.mk (𝟙 i))) (stdSimplex.vertex (0 : Fin 1))

def hpEdge {F : I ⥤ TopCat.{u}} (H : homotopyLimitPoints F) {i j : I} (f : i ⟶ j) :
    C(SX 1, F.obj j) :=
  singEval (H.val j) (arrowSimplex f)

lemma hpEdge_zero {F : I ⥤ TopCat.{u}} (H : homotopyLimitPoints F) {i j : I} (f : i ⟶ j) :
    hpEdge H f (stdSimplex.vertex (0 : Fin 2)) = F.map f (hpVertex H i) := by
  have h := congrArg (fun l : C(SX 0, F.obj j) => l (stdSimplex.vertex (0 : Fin 1)))
    (eval_cross H f (ComposableArrows.mk₀ (Over.mk (𝟙 i))))
  have he : ((Over.map f).mapComposableArrows 0).obj (ComposableArrows.mk₀ (Over.mk (𝟙 i))) =
      ComposableArrows.mk₀ (Over.mk f) := by
    apply ComposableArrows.ext₀
    change Over.mk (𝟙 i ≫ f) = Over.mk f
    rw [Category.id_comp]
  rw [he] at h
  exact (vertex_eval (H.val j) (arrowSimplex f) 0).trans h

lemma hpEdge_one {F : I ⥤ TopCat.{u}} (H : homotopyLimitPoints F) {i j : I} (f : i ⟶ j) :
    hpEdge H f (stdSimplex.vertex (1 : Fin 2)) = hpVertex H j :=
  vertex_eval (H.val j) (arrowSimplex f) 1

-- Transport the chosen vertex at each object to the base point at the terminal
-- object. Lifting a triangle shows that these transported points commute with maps.
lemma strictPoints [∀ i j : I, Subsingleton (i ⟶ j)] {F : I ⥤ TopCat.{u}} (H : homotopyLimitPoints F)
    {Y : Type v} [TopologicalSpace Y] (p : ∀ i, C(F.obj i, Y))
    (cover : ∀ i, IsCoveringMap (p i : F.obj i → Y))
    (comm : ∀ {i j} (f : i ⟶ j) (a : F.obj i), p j (F.map f a) = p i a)
    (k : I) (t : ∀ i, i ⟶ k) :
    ∃ x : ∀ i, F.obj i, ∀ {i j} (f : i ⟶ j), F.map f (x i) = x j := by
  have liftEdge (i : I) := liftStd (cover i) ((p k).comp (hpEdge H (t i))) 0
    (hpVertex H i) (by
      change p i _ = p k (hpEdge H (t i) _)
      rw [hpEdge_zero, comm])
  choose L Lzero Lproj using liftEdge
  refine ⟨fun i => L i (stdSimplex.vertex (1 : Fin 2)), ?_⟩
  intro i j f
  let T := tri f (t j) (t i)
  let A := singEval (H.val k) T
  have face02 : A.comp (smap (SimplexCategory.δ (1 : Fin 3))) = hpEdge H (t i) := by
    rw [← singEval_natural, edge02]
    rfl
  have face12 : A.comp (smap (SimplexCategory.δ (0 : Fin 3))) = hpEdge H (t j) := by
    rw [← singEval_natural, edge12]
    rfl
  have face01 : A.comp (smap (SimplexCategory.δ (2 : Fin 3))) =
      (F.map (t j)).hom.comp (hpEdge H f) := by
    rw [← singEval_natural, edge01, eval_cross]
    rfl
  have hz : p j (F.map f (hpVertex H i)) = ((p k).comp A) (stdSimplex.vertex (0 : Fin 3)) := by
    have hh := congrArg (fun l : C(SX 1, F.obj k) => l (stdSimplex.vertex (0 : Fin 2))) face02
    change A (smap _ (stdSimplex.vertex (0 : Fin 2))) = _ at hh
    rw [smap_vertex] at hh
    change A (stdSimplex.vertex (0 : Fin 3)) = _ at hh
    change _ = p k (A (stdSimplex.vertex (0 : Fin 3)))
    rw [hh, hpEdge_zero, comm, comm]
  obtain ⟨M, Mzero, Mproj⟩ := liftStd (cover j) ((p k).comp A) 0 _ hz
  have Mface {r : Fin 3} (z : SX 1) :
      p j (M (smap (SimplexCategory.δ r) z)) = p k (A (smap (SimplexCategory.δ r) z)) :=
    congrFun Mproj _
  have compare02 : M.comp (smap (SimplexCategory.δ (1 : Fin 3))) =
      (F.map f).hom.comp (L i) := by
    refine eqStd (cover j) _ _ ?_ 0 ?_
    · funext z
      change p j (M (smap _ z)) = p j (F.map f (L i z))
      rw [Mface, comm]
      exact congrArg (p k : F.obj k → Y) (congrArg (fun l : C(SX 1, F.obj k) => l z) face02) |>.trans
        (congrFun (Lproj i) z).symm
    · change M (smap _ (stdSimplex.vertex (0 : Fin 2))) = F.map f (L i _)
      rw [smap_vertex, Lzero]
      exact Mzero
  have compare01 : M.comp (smap (SimplexCategory.δ (2 : Fin 3))) = hpEdge H f := by
    refine eqStd (cover j) _ _ ?_ 0 ?_
    · funext z
      change p j (M (smap _ z)) = p j (hpEdge H f z)
      rw [Mface]
      exact (congrArg (p k : F.obj k → Y) (congrArg (fun l : C(SX 1, F.obj k) => l z) face01)).trans (comm _ _)
    · change M (smap _ (stdSimplex.vertex (0 : Fin 2))) = hpEdge H f _
      rw [smap_vertex, hpEdge_zero]
      exact Mzero
  have Mone : M (stdSimplex.vertex (1 : Fin 3)) = hpVertex H j := by
    have hh := congrArg (fun l : C(SX 1, F.obj j) => l (stdSimplex.vertex (1 : Fin 2))) compare01
    change M (smap _ (stdSimplex.vertex (1 : Fin 2))) = _ at hh
    rw [smap_vertex, hpEdge_one] at hh
    exact hh
  have compare12 : M.comp (smap (SimplexCategory.δ (0 : Fin 3))) = L j := by
    refine eqStd (cover j) _ _ ?_ 0 ?_
    · funext z
      change p j (M (smap _ z)) = p j (L j z)
      rw [Mface]
      exact (congrArg (p k : F.obj k → Y) (congrArg (fun l : C(SX 1, F.obj k) => l z) face12)).trans
        (congrFun (Lproj j) z).symm
    · change M (smap _ (stdSimplex.vertex (0 : Fin 2))) = L j _
      rw [smap_vertex, Lzero]
      exact Mone
  have he₁ := congrArg (fun l : C(SX 1, F.obj j) => l (stdSimplex.vertex (1 : Fin 2))) compare02
  have he₂ := congrArg (fun l : C(SX 1, F.obj j) => l (stdSimplex.vertex (1 : Fin 2))) compare12
  change M (smap _ (stdSimplex.vertex (1 : Fin 2))) = _ at he₁ he₂
  rw [smap_vertex] at he₁ he₂
  exact he₁.symm.trans he₂

end
end
end OMA.Mo223124
namespace OMA.Mo223124

noncomputable section

universe u

-- The fiber over a finite set consists of its injections into the natural numbers.
abbrev Labels := ULift.{u} (Set ℕ)
abbrev Ind := Finset (Labels.{u})
abbrev Fib (s : Ind.{u}) := (↑(s : Finset Labels) : Type u) ↪ ℕ

instance (s : Ind.{u}) : MulAction G (Fib s) where
  smul k f := f.trans k.toEmbedding
  one_smul _f := Function.Embedding.ext fun _ => rfl
  mul_smul _k _l _f := Function.Embedding.ext fun _ => rfl

instance (s : Ind.{u}) : TopologicalSpace (Fib s) := ⊥
instance (s : Ind.{u}) : DiscreteTopology (Fib s) := ⟨rfl⟩

instance (s : Ind.{u}) : Nonempty (Fib s) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (↑s : Type u)
  exact ⟨e.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩⟩

lemma permExt {α : Type u} [Finite α] (f g : α ↪ ℕ) :
    ∃ k : G, ∀ a, k (f a) = g a := by
  classical
  let S := Set.range f
  let T := Set.range g
  let e : S ≃ T := (Equiv.ofInjective f f.injective).symm.trans (Equiv.ofInjective g g.injective)
  let cS : (↑(Sᶜ : Set ℕ) : Type) ≃ ℕ := Classical.choice
    ((Function.Embedding.subtype _).antisymm (Set.Infinite.natEmbedding _ (Set.finite_range f).infinite_compl))
  let cT : (↑(Tᶜ : Set ℕ) : Type) ≃ ℕ := Classical.choice
    ((Function.Embedding.subtype _).antisymm (Set.Infinite.natEmbedding _ (Set.finite_range g).infinite_compl))
  let k := (Equiv.sumCompl (· ∈ S)).symm.trans
    ((Equiv.sumCongr e (cS.trans cT.symm)).trans (Equiv.sumCompl (· ∈ T)))
  refine ⟨k, fun a => ?_⟩
  have hs : f a ∈ S := ⟨a, rfl⟩
  have h : (Equiv.sumCompl (· ∈ S)).symm (f a) = Sum.inl ⟨f a, hs⟩ := by
    apply (Equiv.sumCompl (· ∈ S)).injective
    simp
  change (Equiv.sumCompl (· ∈ T)) (Equiv.sumCongr e (cS.trans cT.symm)
    ((Equiv.sumCompl (· ∈ S)).symm (f a))) = g a
  rw [h]
  change ((e ⟨f a, hs⟩ : T) : ℕ) = g a
  simp [e, S, T]

lemma fiber_transitive (s : Ind.{u}) (a b : Fib s) : ∃ k : G, k • a = b := by
  obtain ⟨k, hk⟩ := permExt a b
  exact ⟨k, Function.Embedding.ext hk⟩

def res {s t : Ind.{u}} (h : t ⊆ s) (a : Fib s) : Fib t :=
  (Function.Embedding.subtypeMap (Function.Embedding.refl _) (by
    intro x hx
    exact h hx)).trans a

def mapE {A A' : Type u} [MulAction G A] [MulAction G A']
    (r : A → A') (hr : ∀ (k : G) a, r (k • a) = k • r a) : E A → E A' :=
  Quotient.map (Prod.map id r) (by
    intro x y he
    obtain ⟨k, hk⟩ := orbit_eq.mp (Quotient.sound he)
    apply Quotient.exact
    have h₁ : k • y.1 = x.1 := congrArg Prod.fst hk
    have h₂ : k • y.2 = x.2 := congrArg Prod.snd hk
    exact orbit_eq.mpr ⟨k, Prod.ext h₁ (by
      change k • r y.2 = r x.2
      rw [← hr, h₂])⟩)

lemma mapE_cont {A A' : Type u} [MulAction G A] [MulAction G A']
    [TopologicalSpace A] [TopologicalSpace A'] (r : A → A')
    (hr : ∀ (k : G) a, r (k • a) = k • r a) (hc : Continuous r) :
    Continuous (mapE r hr) := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  exact continuous_quotient_mk'.comp (continuous_id.prodMap hc)

def resE {s t : Ind.{u}} (h : t ⊆ s) : E (Fib s) → E (Fib t) :=
  mapE (res h) fun _ _ => Function.Embedding.ext fun _ => rfl

lemma resE_mk {s t : Ind.{u}} (h : t ⊆ s) (d : D) (a : Fib s) :
    resE h (orbitMk (d, a)) = orbitMk (d, res h a) := rfl

def diagram : Ind.{u}ᵒᵖ ⥤ TopCat.{u} where
  obj s := TopCat.of (E (Fib s.unop))
  map f := TopCat.ofHom ⟨resE (leOfHom f.unop), mapE_cont _ _ continuous_of_discreteTopology⟩
  map_id s := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn
    apply Quotient.sound
    apply Quotient.exact
    exact orbit_eq.mpr ⟨1, by rw [one_smul]; exact Prod.ext rfl (Function.Embedding.ext fun _ => rfl)⟩
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn
    apply Quotient.sound
    apply Quotient.exact
    exact orbit_eq.mpr ⟨1, by rw [one_smul]; exact Prod.ext rfl (Function.Embedding.ext fun _ => rfl)⟩

lemma proj_comm {s t : Ind.{u}} (h : t ⊆ s) (x : E (Fib s)) :
    proj (resE h x) = proj x := by
  induction x using Quotient.inductionOn
  rfl

def toEmpty (s : Ind.{u}ᵒᵖ) : s ⟶ Opposite.op (∅ : Ind.{u}) :=
  (homOfLE (Finset.empty_subset s.unop)).op

lemma with_rep {A : Type u} [MulAction G A] (d : D) (x : E A)
    (h : proj x = orbitMk d) : ∃ a : A, orbitMk (d, a) = x := by
  induction x using Quotient.inductionOn with
  | _ y =>
    obtain ⟨k, hk⟩ := orbit_eq.mp h.symm
    exact ⟨k • y.2, orbit_eq.mpr ⟨k, Prod.ext hk rfl⟩⟩

lemma same_fiber {A : Type u} [MulAction G A] (d : D) (a b : A)
    (h : orbitMk (d, a) = orbitMk (d, b)) : a = b := by
  obtain ⟨k, hk⟩ := orbit_eq.mp h
  have hd : k • d = d := congrArg Prod.fst hk
  obtain ⟨i, g, hg⟩ := exists_star d
  have hk1 := star_unique hg (hd ▸ hg)
  subst k
  simpa using (congrArg Prod.snd hk).symm

lemma no_strict (x : ∀ i, diagram.{u}.obj i)
    (hx : ∀ {i j} (f : i ⟶ j), diagram.{u}.map f (x i) = x j) : False := by
  classical
  have hb (s : Ind.{u}) : proj (x (Opposite.op s)) = proj (x (Opposite.op ∅)) := by
    rw [← hx (toEmpty (Opposite.op s))]
    exact (proj_comm _ _).symm
  obtain ⟨d, hd⟩ := (isQuotientMap_quotient_mk' (s := MulAction.orbitRel G D)).surjective
    (proj (x (Opposite.op ∅)))
  have ha (s : Ind.{u}) : ∃ a : Fib s, orbitMk (d, a) = x (Opposite.op s) :=
    with_rep d _ ((hb s).trans hd.symm)
  choose a ha using ha
  have hc {s t : Ind.{u}} (h : t ⊆ s) : res h (a s) = a t := by
    apply same_fiber d
    have hmap : resE h (x (Opposite.op s)) = (x (Opposite.op t) : E (Fib t)) :=
      hx (homOfLE h).op
    exact (resE_mk h d (a s)).symm.trans
      ((congrArg (resE h) (ha s)).trans (hmap.trans (ha t).symm))
  let label (l : Labels.{u}) : ℕ := a {l} ⟨l, Finset.mem_singleton_self l⟩
  have hlabel : Function.Injective label := by
    intro l m hlm
    let s : Ind.{u} := {l, m}
    have hl : l ∈ s := Finset.mem_insert_self _ _
    have hm : m ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h₁ := congrArg (fun e : Fib {l} => e ⟨l, Finset.mem_singleton_self l⟩)
      (hc (Finset.singleton_subset_iff.mpr hl))
    have h₂ := congrArg (fun e : Fib {m} => e ⟨m, Finset.mem_singleton_self m⟩)
      (hc (Finset.singleton_subset_iff.mpr hm))
    change a s ⟨l, hl⟩ = label l at h₁
    change a s ⟨m, hm⟩ = label m at h₂
    exact congrArg Subtype.val ((a s).injective (h₁.trans (hlm.trans h₂.symm)))
  let : Countable (Set ℕ) := (hlabel.comp ULift.up_injective).countable
  have hc' : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr inferInstance
  rw [Cardinal.mk_set, Cardinal.mk_nat] at hc'
  exact (not_lt_of_ge hc') (Cardinal.cantor _)

lemma ind_filtered : IsFiltered (Ind.{u}) := by
  classical
  let h : IsFilteredOrEmpty (Ind.{u}) :=
    ⟨fun s t => ⟨s ∪ t, homOfLE Finset.subset_union_left,
      homOfLE Finset.subset_union_right, trivial⟩,
      fun _ _ _ _ => ⟨_, 𝟙 _, Subsingleton.elim _ _⟩⟩
  exact IsFiltered.mk

end
end OMA.Mo223124

open CategoryTheory OMA.Mo223124

theorem OMA.solution : type_of% @OMA.S_mo_223124.main := by
  refine ⟨Cat.of Ind, ind_filtered, diagram, ?_, ?_⟩
  · intro i
    exact quotient_connected (fiber_transitive i.unop)
  · refine ⟨fun H => ?_⟩
    have h : OMA.S_mo_223124.homotopyLimitPoints diagram := H
    obtain ⟨x, hx⟩ := strictPoints (F := diagram) h
      (fun _ => ⟨proj, proj_cont⟩) (fun _ => proj_cover)
      (fun f a => proj_comm (leOfHom f.unop) a) (Opposite.op (∅ : Ind)) toEmpty
    exact no_strict x hx
