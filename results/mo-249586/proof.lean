import OMAStatements.S_mo_249586

open OMA.S_mo_249586

lemma mo249586_lift_relator {A : Type*} [CommGroup A] (g : ℕ) (f : Generator g → A) :
    FreeGroup.lift f (surfaceRelator g) = 1 := by
  rw [surfaceRelator, map_list_prod]
  apply List.prod_eq_one
  intro a ha
  simp only [List.map_ofFn, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  simp [mul_comm, mul_left_comm, mul_assoc]

def mo249586_lift {A : Type*} [CommGroup A] {g : ℕ} (f : Generator g → A) :
    SurfaceGroup g →* A :=
  PresentedGroup.toGroup fun r hr => by
    obtain rfl : r = surfaceRelator g := Set.mem_singleton_iff.mp hr
    exact mo249586_lift_relator g f

lemma mo249586_lift_of {A : Type*} [CommGroup A] {g : ℕ} (f : Generator g → A)
    (a : Generator g) : mo249586_lift f (PresentedGroup.of a) = f a :=
  PresentedGroup.toGroup.of _

lemma mo249586_infinite_primitive (g : ℕ) (hg : 2 ≤ g) :
    Set.Infinite {x : SurfaceGroup g | Primitive x} := by
  let j : Fin g := ⟨0, by omega⟩
  let ia : Generator g := (0, j)
  let ib : Generator g := (1, j)
  have hab : ia ≠ ib := fun h =>
    (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.fst h)
  let a : SurfaceGroup g := PresentedGroup.of ia
  let b : SurfaceGroup g := PresentedGroup.of ib
  let π (i : Generator g) : SurfaceGroup g →* Multiplicative ℤ :=
    mo249586_lift fun j => Multiplicative.ofAdd (if j = i then 1 else 0)
  have hπ (i j : Generator g) :
      (π i (PresentedGroup.of j)).toAdd = if j = i then 1 else 0 :=
    congrArg Multiplicative.toAdd
      (mo249586_lift_of (fun k => Multiplicative.ofAdd (if k = i then 1 else 0)) j)
  let x (k : ℕ) : SurfaceGroup g := a ^ k * b
  have ha (k : ℕ) : (π ia (x k)).toAdd = (k : ℤ) := by
    simp only [x, map_mul, map_pow]
    change k • (π ia a).toAdd + (π ia b).toAdd = _
    simp [a, b, hπ, hab.symm]
  have hb (k : ℕ) : (π ib (x k)).toAdd = 1 := by
    simp only [x, map_mul, map_pow]
    change k • (π ib a).toAdd + (π ib b).toAdd = _
    simp [a, b, hπ, hab]
  apply Set.infinite_of_injective_forall_mem (f := x)
  · intro k l h
    have he := congrArg (fun z => (π ia z).toAdd) h
    rw [ha, ha] at he
    exact_mod_cast he
  · intro k y n hn h
    have he : (π ib (y ^ n)).toAdd = 1 :=
      (congrArg (fun z => (π ib z).toAdd) h).trans (hb k)
    rw [map_pow] at he
    change n • (π ib y).toAdd = 1 at he
    rw [nsmul_eq_mul] at he
    have hn' := Int.eq_one_of_mul_eq_one_right (by positivity : 0 ≤ (n : ℤ)) he
    omega

lemma mo249586_generator_bound (g n : ℕ) (f : Fin n → SurfaceGroup g)
    (hf : Subgroup.closure (Set.range f) = ⊤) : 2 * g ≤ n := by
  classical
  let b := Pi.basisFun ℚ (Generator g)
  let φ : SurfaceGroup g →* Multiplicative (Generator g → ℚ) :=
    mo249586_lift fun i => Multiplicative.ofAdd (b i)
  let s : Finset (Generator g → ℚ) := Finset.univ.image fun i => (φ (f i)).toAdd
  let W := Submodule.span ℚ (↑s : Set (Generator g → ℚ))
  let H : Subgroup (SurfaceGroup g) := W.toAddSubgroup.toSubgroup.comap φ
  have hH : Subgroup.closure (Set.range f) ≤ H := (Subgroup.closure_le H).mpr (by
    rintro _ ⟨i, rfl⟩
    change (φ (f i)).toAdd ∈ W
    exact Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [hf] at hH
  have hW : W = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hm : PresentedGroup.of i ∈ H := hH (Subgroup.mem_top _)
    change (φ (PresentedGroup.of i)).toAdd ∈ W at hm
    simp only [φ, mo249586_lift_of] at hm
    exact hm
  calc
    2 * g = Module.finrank ℚ (Generator g → ℚ) := by
      simp [Fintype.card_prod]
    _ = Module.finrank ℚ W := by rw [hW, finrank_top]
    _ ≤ s.card := by
      simpa [W] using
        (finrank_span_le_card (R := ℚ) (↑s : Set (Generator g → ℚ)))
    _ ≤ n := by simpa [s] using (Finset.card_image_le (s := Finset.univ) (f := fun i => (φ (f i)).toAdd))

theorem OMA.solution : type_of% @OMA.S_mo_249586.main := by
  intro g hg
  refine ⟨mo249586_infinite_primitive g hg, ⟨?_, ?_⟩⟩
  · let e : Fin (2 * g) ≃ Generator g := finProdFinEquiv.symm
    refine ⟨PresentedGroup.of ∘ e, ?_⟩
    rw [e.surjective.range_comp]
    exact PresentedGroup.closure_range_of _
  · rintro n ⟨f, hf⟩
    exact mo249586_generator_bound g n f hf
