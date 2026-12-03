import OMAStatements.S_mo_88119

open scoped TensorProduct
open WithConv

noncomputable section

namespace MO88119

-- The free algebra on the coefficients of a matrix coalgebra of size two.
-- The two lifts place the field and the algebra in independent universes.

universe u v

def K := ULift.{u} ℚ

instance : Field K.{u} := inferInstanceAs (Field (ULift.{u} ℚ))

abbrev I := Fin 2
abbrev W := FreeMonoid (I × I)
local instance : DecidableEq W := fun a b =>
  decidable_of_iff (FreeMonoid.toList a = FreeMonoid.toList b)
    ⟨fun h => FreeMonoid.toList.injective h, fun h => congrArg FreeMonoid.toList h⟩

abbrev B := MonoidAlgebra ℚ (ULift.{v} W)
abbrev V (n : ℕ) := Fin n → I

def ratDown : K.{u} →+* ℚ where
  toFun := ULift.down
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def ratUp : ℚ →+* K.{u} where
  toFun := ULift.up
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

local instance : Algebra K.{u} ℚ := ratDown.toAlgebra

def word {n : ℕ} (a b : V n) : W :=
  FreeMonoid.ofList (List.ofFn fun i => (a i, b i))

def basis (w : W) : B.{v} := MonoidAlgebra.of ℚ (ULift.{v} W) ⟨w⟩

abbrev mat {n : ℕ} (a b : V n) : B.{v} := basis (word a b)

abbrev letter (i j : I) : B.{v} := basis (FreeMonoid.of (i, j))

def delta (a b : I) : K.{u} := if a = b then 1 else 0

def extendRat {A : Type*} [Semiring A] [Algebra ℚ A] (f : I × I → A) : B.{v} →ₐ[ℚ] A :=
  MonoidAlgebra.lift ℚ A (ULift.{v} W) ((FreeMonoid.lift f).comp MulEquiv.ulift.toMonoidHom)

@[simp] theorem extendRat_letter {A : Type*} [Semiring A] [Algebra ℚ A]
    (f : I × I → A) (i j : I) : extendRat.{v} f (letter i j) = f (i, j) := by
  simp only [extendRat, basis, MonoidAlgebra.of_apply, MonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply]
  exact FreeMonoid.lift_eval_of f (i,j)

def extend {A : Type*} [Semiring A] [Algebra K.{u} A] (f : I × I → A) : B.{v} →ₐ[K.{u}] A :=
  letI : Algebra ℚ A := Algebra.compHom A ratUp
  let F : B.{v} →ₐ[ℚ] A := extendRat f
  { F.toRingHom with
    commutes' := fun x => F.commutes (ULift.down x) }

@[simp] theorem extend_letter {A : Type*} [Semiring A] [Algebra K.{u} A]
    (f : I × I → A) (i j : I) : extend.{u,v} f (letter i j) = f (i, j) := by
  let : Algebra ℚ A := Algebra.compHom A ratUp
  change extendRat.{v} f (letter i j) = f (i, j)
  exact extendRat_letter _ _ _

theorem alg_ext {A : Type*} [Semiring A] [Algebra K.{u} A] {f g : B.{v} →ₐ[K.{u}] A}
    (h : ∀ i j, f (letter i j) = g (letter i j)) : f = g := by
  let upW : W →* ULift.{v} W := MulEquiv.ulift.symm.toMonoidHom
  let ofW := MonoidAlgebra.of ℚ (ULift.{v} W)
  have he : f.toMonoidHom.comp (ofW.comp upW) = g.toMonoidHom.comp (ofW.comp upW) := by
    apply FreeMonoid.hom_eq
    rintro ⟨i,j⟩
    exact h i j
  apply MonoidAlgebra.algHom_ext'
  · apply MonoidHom.ext
    rintro ⟨w⟩
    exact DFunLike.congr_fun he w
  · apply AlgHom.ext
    intro x
    change f (algebraMap K.{u} B.{v} (ratUp x)) = g (algebraMap K.{u} B.{v} (ratUp x))
    rw [f.commutes, g.commutes]

def upLinear : ℚ ≃ₗ[K.{u}] K.{u} where
  toEquiv := Equiv.ulift.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def reprK : B.{v} ≃ₗ[K.{u}] (W →₀ K.{u}) :=
  (MonoidAlgebra.coeffLinearEquiv K.{u}).trans
    ((Finsupp.mapRange.linearEquiv upLinear).trans (Finsupp.domLCongr Equiv.ulift))

def matBasis : Module.Basis W K.{u} B.{v} := Module.Basis.ofRepr reprK

theorem reprK_basis (w : W) : reprK.{u,v} (basis.{v} w) = Finsupp.single w 1 := by
  simp [reprK, basis, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.mapRange.linearEquiv, upLinear]
  rfl

theorem matBasis_apply (w : W) : matBasis.{u,v} w = basis.{v} w := by
  apply reprK.{u,v}.injective
  change matBasis.{u,v}.repr (matBasis.{u,v} w) = reprK.{u,v} (basis.{v} w)
  rw [Module.Basis.repr_self, reprK_basis]

def D : B.{v} →ₐ[K.{u}] B.{v} ⊗[K.{u}] B.{v} :=
  extend fun p => ∑ i : I, letter.{v} p.1 i ⊗ₜ[K.{u}] letter.{v} i p.2

def E : B.{v} →ₐ[K.{u}] K.{u} := extend fun p => delta.{u} p.1 p.2

@[simp] theorem D_letter (i j : I) : D.{u,v} (letter.{v} i j) = ∑ t : I, letter.{v} i t ⊗ₜ[K.{u}] letter.{v} t j :=
  extend_letter _ _ _

@[simp] theorem E_letter (i j : I) : E.{u,v} (letter.{v} i j) = delta.{u} i j :=
  extend_letter _ _ _

local instance (priority := 2000) matBialgebra : Bialgebra K.{u} B.{v} :=
  Bialgebra.ofAlgHom D.{u,v} E.{u,v}
    (by
      apply alg_ext
      intro i j
      simp only [AlgHom.comp_apply, D_letter, map_sum, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      exact Finset.sum_comm)
    (by
      apply alg_ext
      intro i j
      fin_cases i <;> simp [delta])
    (by
      apply alg_ext
      intro i j
      fin_cases j <;> simp [delta])


theorem word_rep (w : W) : ∃ (n : ℕ) (a b : V n), w = word a b := by
  let l := FreeMonoid.toList w
  refine ⟨l.length, fun i => (l.get i).1, fun i => (l.get i).2, ?_⟩
  apply FreeMonoid.toList.injective
  change l = List.ofFn l.get
  exact (List.ofFn_get l).symm

@[simp] theorem word_len {n} (a b : V n) : (FreeMonoid.toList (word a b)).length = n := by
  simp [word]

@[simp] theorem word_inj {n} (a b c d : V n) :
    word a b = word c d ↔ a = c ∧ b = d := by
  simp only [word, Equiv.apply_eq_iff_eq, List.ofFn_inj, funext_iff, Prod.mk.injEq, forall_and]

@[simp] theorem word_zero (a b : V 0) : word a b = 1 := by
  rfl

theorem ofFn_append {α : Type*} {m n} (a : Fin m → α) (b : Fin n → α) :
    List.ofFn (Fin.append a b) = List.ofFn a ++ List.ofFn b := by
  rw [List.ofFn_add]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact Fin.append_left a b i
  · apply congrArg List.ofFn
    funext i
    exact Fin.append_right a b i

theorem word_append {m n} (a b : V m) (c d : V n) :
    word (Fin.append a c) (Fin.append b d) = word a b * word c d := by
  have hh : (fun i => (Fin.append a c i, Fin.append b d i)) =
      Fin.append (fun i => (a i,b i)) (fun i => (c i,d i)) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  simp only [word, hh, ofFn_append, FreeMonoid.ofList_append]

@[simp] theorem basis_mul (x y : W) : basis.{v} (x * y) = basis.{v} x * basis.{v} y := map_mul (MonoidAlgebra.of ℚ (ULift W)) (ULift.up x) (ULift.up y)

@[simp] theorem basis_one : basis.{v} (1 : W) = 1 := map_one (MonoidAlgebra.of ℚ (ULift W))

theorem mat_mul {m n} (a b : V m) (c d : V n) :
    mat.{v} a b * mat.{v} c d = mat.{v} (Fin.append a c) (Fin.append b d) := by
  change basis.{v} (word a b) * basis.{v} (word c d) = basis.{v} (word (Fin.append a c) (Fin.append b d))
  rw [word_append, basis_mul]

theorem mat_one (a b : V 0) : mat.{v} a b = 1 := by
  change basis.{v} (word a b) = 1
  simp

theorem mat_letter (a b : V 1) : mat.{v} a b = letter.{v} (a 0) (b 0) := by
  rfl

theorem D_mul_formula {m n} (a b : V m) (c d : V n)
    (h₁ : D.{u,v} (mat.{v} a b) = ∑ t : V m, mat.{v} a t ⊗ₜ[K.{u}] mat.{v} t b)
    (h₂ : D.{u,v} (mat.{v} c d) = ∑ t : V n, mat.{v} c t ⊗ₜ[K.{u}] mat.{v} t d) :
    D.{u,v} (mat.{v} (Fin.append a c) (Fin.append b d)) =
      ∑ t : V (m+n), mat.{v} (Fin.append a c) t ⊗ₜ[K.{u}] mat.{v} t (Fin.append b d) := by
  rw [← mat_mul, map_mul, h₁, h₂, Finset.sum_mul]
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  simp [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, mat_mul, Fin.appendEquiv]

theorem D_mat {n} (a b : V n) : D.{u,v} (mat.{v} a b) = ∑ t : V n, mat.{v} a t ⊗ₜ[K.{u}] mat.{v} t b := by
  induction n with
  | zero =>
    simp [mat_one, Algebra.TensorProduct.one_def]
  | succ n ih =>
    let e : V n × V 1 ≃ V (n+1) := Fin.appendEquiv n 1
    obtain ⟨⟨a,c⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨b,d⟩, rfl⟩ := e.surjective b
    apply D_mul_formula _ _ _ _ (ih _ _)
    simp only [mat_letter, D_letter]
    exact ((Equiv.funUnique (Fin 1) I).sum_comp _).symm

theorem E_mat {n} (a b : V n) : E.{u,v} (mat.{v} a b) = if a = b then 1 else 0 := by
  classical
  induction n with
  | zero =>
    rw [mat_one, map_one, if_pos (Subsingleton.elim _ _)]
  | succ n ih =>
    let e : V n × V 1 ≃ V (n+1) := Fin.appendEquiv n 1
    obtain ⟨⟨a,c⟩, rfl⟩ := e.surjective a
    obtain ⟨⟨b,d⟩, rfl⟩ := e.surjective b
    change E.{u,v} (mat.{v} (Fin.append a c) (Fin.append b d)) = if e (a,c) = e (b,d) then 1 else 0
    rw [← mat_mul, map_mul, ih, mat_letter, E_letter]
    have hcd : c 0 = d 0 ↔ c = d := by
      constructor
      · intro h
        funext i
        fin_cases i
        exact h
      · rintro rfl
        rfl
    simp only [Equiv.apply_eq_iff_eq, Prod.mk.injEq, delta, hcd]
    split <;> split <;> simp_all

local instance (priority := 2000) : Coalgebra K.{u} B.{v} := matBialgebra.toCoalgebra

local instance (priority := 2000) : CoalgebraStruct K.{u} B.{v} := matBialgebra.toCoalgebra.toCoalgebraStruct

@[simp] theorem comul_mat {n} (a b : V n) :
    Coalgebra.comul (R := K.{u}) (mat.{v} a b) = ∑ t : V n, mat.{v} a t ⊗ₜ[K.{u}] mat.{v} t b :=
  D_mat _ _

@[simp] theorem counit_mat {n} (a b : V n) :
    Coalgebra.counit (R := K.{u}) (mat.{v} a b) = if a = b then 1 else 0 :=
  E_mat _ _


theorem basis_ext {A : Type*} [AddCommMonoid A] [Module K.{u} A] {f g : B.{v} →ₗ[K.{u}] A}
    (h : ∀ w, f (basis.{v} w) = g (basis.{v} w)) : f = g := by
  apply matBasis.{u,v}.ext
  simpa only [matBasis_apply] using h

theorem tens_ext {A : Type*} [AddCommMonoid A] [Module K.{u} A]
    {f g : B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] A}
    (h : ∀ w x, f (basis.{v} w ⊗ₜ[K.{u}] basis.{v} x) = g (basis.{v} w ⊗ₜ[K.{u}] basis.{v} x)) : f = g := by
  apply TensorProduct.ext
  apply basis_ext
  intro w
  apply basis_ext
  exact h w

theorem triple_ext {A : Type*} [AddCommMonoid A] [Module K.{u} A]
    {f g : (B.{v} ⊗[K.{u}] B.{v}) ⊗[K.{u}] B.{v} →ₗ[K.{u}] A}
    (h : ∀ w x y, f ((basis.{v} w ⊗ₜ[K.{u}] basis.{v} x) ⊗ₜ[K.{u}] basis.{v} y) =
      g ((basis.{v} w ⊗ₜ[K.{u}] basis.{v} x) ⊗ₜ[K.{u}] basis.{v} y)) : f = g := by
  apply TensorProduct.ext
  apply tens_ext
  intro w x
  apply basis_ext
  exact h w x

def onBasis {A : Type*} [AddCommMonoid A] [Module K.{u} A] (f : W → A) : B.{v} →ₗ[K.{u}] A :=
  matBasis.{u,v}.constr K.{u} f

@[simp] theorem onBasis_apply {A : Type*} [AddCommMonoid A] [Module K.{u} A]
    (f : W → A) (w : W) : onBasis f (basis.{v} w) = f w :=
  by rw [← matBasis_apply]; exact matBasis.{u,v}.constr_basis K.{u} f w

def bil {A : Type*} [AddCommMonoid A] [Module K.{u} A] (f : W → W → A) :
    B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] A :=
  TensorProduct.lift (onBasis fun w => onBasis (f w))

@[simp] theorem bil_apply {A : Type*} [AddCommMonoid A] [Module K.{u} A]
    (f : W → W → A) (w x : W) : bil f (basis.{v} w ⊗ₜ[K.{u}] basis.{v} x) = f w x := by
  simp [bil]

def rows (w : W) : List I := (FreeMonoid.toList w).map Prod.fst

def cols (w : W) : List I := (FreeMonoid.toList w).map Prod.snd

@[simp] theorem rows_word {n : ℕ} (a b : V n) : rows (word a b) = List.ofFn a := by
  simp [rows, word, List.map_ofFn, Function.comp_def]

@[simp] theorem cols_word {n : ℕ} (a b : V n) : cols (word a b) = List.ofFn b := by
  simp [cols, word, List.map_ofFn, Function.comp_def]

def cat {m n} (a : V m) (b : V n) : List I := List.ofFn a ++ List.ofFn b

theorem cat_len {m n} (a : V m) (b : V n) : (cat a b).length = m + n := by simp [cat]

theorem cat_exists {m n} (l : List I) (h : l.length = m+n) :
    ∃ (a : V m) (b : V n), cat a b = l := by
  obtain ⟨⟨a,b⟩, hab⟩ := (Fin.appendEquiv m n).surjective (fun i => l.get (Fin.cast h.symm i))
  refine ⟨a,b,?_⟩
  rw [cat, ← ofFn_append]
  change List.ofFn ((Fin.appendEquiv m n) (a,b)) = l
  rw [hab]
  have aux (k : ℕ) (hk : l.length = k) :
      (List.ofFn fun i : Fin k => l.get (Fin.cast hk.symm i)) = l := by
    subst k
    exact List.ofFn_get l
  exact aux _ h

@[simp] theorem cat_inj {m n} (a c : V m) (b d : V n) :
    cat a b = cat c d ↔ a = c ∧ b = d := by
  change List.ofFn a ++ List.ofFn b = List.ofFn c ++ List.ofFn d ↔ _
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := List.append_inj h (by simp)
    exact ⟨List.ofFn_inj.mp h₁, List.ofFn_inj.mp h₂⟩
  · rintro ⟨rfl,rfl⟩
    rfl

-- The form permutes the row and column blocks, forgetting their boundary.
def r : B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] K.{u} :=
  bil fun x y => if rows y ++ rows x = cols x ++ cols y then 1 else 0

def s : B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] K.{u} :=
  bil fun x y => if rows x ++ rows y = cols y ++ cols x then 1 else 0

@[simp] theorem r_mat {m n} (a b : V m) (c d : V n) :
    r.{u,v} (mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) = if cat c a = cat b d then 1 else 0 := by
  simp only [r, bil_apply, rows_word, cols_word]
  unfold cat
  split <;> simp_all

@[simp] theorem s_mat {m n} (a b : V m) (c d : V n) :
    s.{u,v} (mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) = if cat a c = cat d b then 1 else 0 := by
  simp only [s, bil_apply, rows_word, cols_word]
  unfold cat
  split <;> simp_all

theorem comul_pair {m n} (a b : V m) (c d : V n) :
    Coalgebra.comul (R := K.{u}) (mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) =
      ∑ i : V m, ∑ j : V n,
        (mat.{v} a i ⊗ₜ[K.{u}] mat.{v} c j) ⊗ₜ[K.{u}] (mat.{v} i b ⊗ₜ[K.{u}] mat.{v} j d) := by
  simp only [TensorProduct.comul_tmul, comul_mat, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    map_sum, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
  exact Finset.sum_comm

theorem comul_triple {m n p} (a b : V m) (c d : V n) (e f : V p) :
    Coalgebra.comul (R := K.{u}) ((mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) ⊗ₜ[K.{u}] mat.{v} e f) =
      ∑ i : V m, ∑ j : V n, ∑ k : V p,
        ((mat.{v} a i ⊗ₜ[K.{u}] mat.{v} c j) ⊗ₜ[K.{u}] mat.{v} e k) ⊗ₜ[K.{u}]
          ((mat.{v} i b ⊗ₜ[K.{u}] mat.{v} j d) ⊗ₜ[K.{u}] mat.{v} k f) := by
  rw [TensorProduct.comul_tmul, comul_pair, comul_mat]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    map_sum, TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_comm

theorem conv_pair {A : Type*} [Semiring A] [Algebra K.{u} A]
    (F G : B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] A) {m n} (a b : V m) (c d : V n) :
    (toConv F * toConv G).ofConv (mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) =
      ∑ i : V m, ∑ j : V n,
        F (mat.{v} a i ⊗ₜ[K.{u}] mat.{v} c j) * G (mat.{v} i b ⊗ₜ[K.{u}] mat.{v} j d) := by
  simp only [LinearMap.convMul_apply, comul_pair, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]

theorem conv_triple (F G : (B.{v} ⊗[K.{u}] B.{v}) ⊗[K.{u}] B.{v} →ₗ[K.{u}] K.{u})
    {m n p} (a b : V m) (c d : V n) (e f : V p) :
    (toConv F * toConv G).ofConv ((mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) ⊗ₜ[K.{u}] mat.{v} e f) =
      ∑ i : V m, ∑ j : V n, ∑ k : V p,
        F ((mat.{v} a i ⊗ₜ[K.{u}] mat.{v} c j) ⊗ₜ[K.{u}] mat.{v} e k) *
          G ((mat.{v} i b ⊗ₜ[K.{u}] mat.{v} j d) ⊗ₜ[K.{u}] mat.{v} k f) := by
  simp only [LinearMap.convMul_apply, comul_triple, map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]

theorem unit_pair {m n} (a b : V m) (c d : V n) :
    (1 : WithConv (B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] K.{u})).ofConv (mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) =
      if a = b ∧ c = d then 1 else 0 := by
  simp only [LinearMap.convOne_apply, Algebra.algebraMap_self, RingHom.id_apply,
    TensorProduct.counit_tmul, counit_mat, smul_eq_mul]
  split_ifs <;> simp_all

theorem sum_cat {A : Type*} [AddCommMonoid A] {m n} (a : V m) (b : V n)
    (F : V m → V n → A) :
    (∑ i : V m, ∑ j : V n, if cat a b = cat i j then F i j else 0) = F a b := by
  simp only [cat_inj, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem inv_left : toConv r.{u,v} * toConv s.{u,v} = 1 := by
  apply WithConv.ofConv_injective
  apply tens_ext
  intro w x
  obtain ⟨m,a,b,rfl⟩ := word_rep w
  obtain ⟨n,c,d,rfl⟩ := word_rep x
  obtain ⟨i,j,hij⟩ := cat_exists (m := m) (n := n) (cat c a) (by rw [cat_len, Nat.add_comm])
  change (toConv r.{u,v} * toConv s.{u,v}).ofConv (mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) = _
  rw [conv_pair, unit_pair]
  simp only [r_mat, s_mat, ite_mul, one_mul, zero_mul, ← hij]
  rw [sum_cat]
  simp only [hij, cat_inj, and_comm]

theorem inv_right : toConv s.{u,v} * toConv r.{u,v} = 1 := by
  apply WithConv.ofConv_injective
  apply tens_ext
  intro w x
  obtain ⟨m,a,b,rfl⟩ := word_rep w
  obtain ⟨n,c,d,rfl⟩ := word_rep x
  obtain ⟨j,i,hji⟩ := cat_exists (m := n) (n := m) (cat a c) (by rw [cat_len, Nat.add_comm])
  change (toConv s.{u,v} * toConv r.{u,v}).ofConv (mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) = _
  rw [conv_pair, unit_pair]
  simp only [s_mat, r_mat, ite_mul, one_mul, zero_mul, ← hji]
  rw [Finset.sum_comm, sum_cat]
  simp only [hji, cat_inj]

theorem word_eq_of_coord {m n} (a b : V m) (c d : V n)
    (h₁ : List.ofFn a = List.ofFn c) (h₂ : List.ofFn b = List.ofFn d) :
    word a b = word c d := by
  have h : m = n := by simpa using congrArg List.length h₁
  subst n
  exact (word_inj _ _ _ _).mpr ⟨List.ofFn_inj.mp h₁, List.ofFn_inj.mp h₂⟩

abbrev mu : B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] B.{v} := LinearMap.mul' K.{u} B.{v}

abbrev inB (F : B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] K.{u}) : B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] B.{v} :=
  Algebra.linearMap K.{u} B.{v} ∘ₗ F

theorem algebra_ite (p : Prop) [Decidable p] :
    Algebra.linearMap K.{u} B.{v} (if p then 1 else 0) = if p then 1 else 0 := by
  by_cases hp : p
  · simp only [if_pos hp, Algebra.linearMap_apply, map_one]
  · simp only [if_neg hp, map_zero]

theorem quasi :
    mu.{u,v} ∘ₗ (TensorProduct.comm K.{u} B.{v} B.{v}).toLinearMap =
      (toConv (inB.{u,v} r.{u,v}) * toConv mu.{u,v} * toConv (inB.{u,v} s.{u,v})).ofConv := by
  apply tens_ext
  intro w x
  obtain ⟨m,a,b,rfl⟩ := word_rep w
  obtain ⟨n,c,d,rfl⟩ := word_rep x
  obtain ⟨i,j,hij⟩ := cat_exists (m := m) (n := n) (cat c a) (by rw [cat_len, Nat.add_comm])
  obtain ⟨k,l,hkl⟩ := cat_exists (m := m) (n := n) (cat d b) (by rw [cat_len, Nat.add_comm])
  let F := (toConv (inB.{u,v} r.{u,v}) * toConv mu.{u,v}).ofConv
  change _ = (toConv F * toConv (inB.{u,v} s.{u,v})).ofConv (mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d)
  have hF (x : V m) (y : V n) : F (mat.{v} a x ⊗ₜ[K.{u}] mat.{v} c y) = mat.{v} i x * mat.{v} j y := by
    change (toConv (inB.{u,v} r.{u,v}) * toConv mu.{u,v}).ofConv (mat.{v} a x ⊗ₜ[K.{u}] mat.{v} c y) = _
    rw [conv_pair]
    simp only [LinearMap.comp_apply, r_mat, algebra_ite, ite_mul,
      one_mul, zero_mul, LinearMap.mul'_apply, ← hij, sum_cat]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, LinearMap.mul'_apply]
  rw [conv_pair]
  simp only [hF, LinearMap.comp_apply, s_mat, algebra_ite, mul_ite, mul_one, mul_zero,
    ← hkl]
  have hswap (u : V m) (v : V n) :
      (if cat u v = cat k l then mat.{v} i u * mat.{v} j v else 0) =
        (if cat k l = cat u v then mat.{v} i u * mat.{v} j v else 0) := by
    by_cases h : cat u v = cat k l
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  simp only [hswap]
  rw [sum_cat]
  rw [mat_mul, mat_mul]
  apply congrArg basis.{v}
  apply word_eq_of_coord
  · simpa only [ofFn_append, cat] using hij.symm
  · simpa only [ofFn_append, cat] using hkl.symm

abbrev T := (B.{v} ⊗[K.{u}] B.{v}) ⊗[K.{u}] B.{v}

abbrev counitB : B.{v} →ₗ[K.{u}] K.{u} := Coalgebra.counit

def r12 : T.{u,v} →ₗ[K.{u}] K.{u} :=
  (TensorProduct.rid K.{u} K.{u}).toLinearMap ∘ₗ TensorProduct.map r.{u,v} counitB.{u,v}

def r23 : T.{u,v} →ₗ[K.{u}] K.{u} :=
  (TensorProduct.lid K.{u} K.{u}).toLinearMap ∘ₗ TensorProduct.map counitB.{u,v} r.{u,v} ∘ₗ
    (TensorProduct.assoc K.{u} B.{v} B.{v} B.{v}).toLinearMap

def r13 : T.{u,v} →ₗ[K.{u}] K.{u} :=
  r23.{u,v} ∘ₗ TensorProduct.map (TensorProduct.comm K.{u} B.{v} B.{v}).toLinearMap LinearMap.id

@[simp] theorem r12_apply (x y z : B.{v}) :
    r12.{u,v} ((x ⊗ₜ[K.{u}] y) ⊗ₜ[K.{u}] z) = counitB.{u,v} z * r.{u,v} (x ⊗ₜ[K.{u}] y) := by
  simp [r12, smul_eq_mul]

@[simp] theorem r23_apply (x y z : B.{v}) :
    r23.{u,v} ((x ⊗ₜ[K.{u}] y) ⊗ₜ[K.{u}] z) = counitB.{u,v} x * r.{u,v} (y ⊗ₜ[K.{u}] z) := by
  simp [r23, smul_eq_mul]

@[simp] theorem r13_apply (x y z : B.{v}) :
    r13.{u,v} ((x ⊗ₜ[K.{u}] y) ⊗ₜ[K.{u}] z) = counitB.{u,v} y * r.{u,v} (x ⊗ₜ[K.{u}] z) := by
  simp [r13]

theorem append_eq_iff {a b c d : List I} (h : a.length = c.length) :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro he
    exact List.append_inj he h
  · rintro ⟨rfl,rfl⟩
    rfl

theorem mult_first :
    r.{u,v} ∘ₗ TensorProduct.map mu.{u,v} LinearMap.id = (toConv r13.{u,v} * toConv r23.{u,v}).ofConv := by
  apply triple_ext
  intro w x y
  obtain ⟨m,a,b,rfl⟩ := word_rep w
  obtain ⟨n,c,d,rfl⟩ := word_rep x
  obtain ⟨p,e,f,rfl⟩ := word_rep y
  obtain ⟨i₀,k₀,hik⟩ := cat_exists (m := m) (n := p) (cat e a) (by rw [cat_len, Nat.add_comm])
  change (r.{u,v} ∘ₗ TensorProduct.map mu.{u,v} LinearMap.id) ((mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) ⊗ₜ[K.{u}] mat.{v} e f) =
    (toConv r13.{u,v} * toConv r23.{u,v}).ofConv ((mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) ⊗ₜ[K.{u}] mat.{v} e f)
  rw [conv_triple]
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply,
    mat_mul, r_mat, r13_apply, r23_apply, counit_mat, ← hik, cat_inj, ite_and, ite_mul,
    one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  have hh : cat e (Fin.append a c) = cat (Fin.append b d) f ↔ i₀ = b ∧ cat k₀ c = cat d f := by
    simp only [cat, ofFn_append] at *
    rw [← List.append_assoc (List.ofFn e), ← hik, List.append_assoc, List.append_assoc]
    rw [append_eq_iff (by simp)]
    simp only [List.ofFn_inj]
  simp only [hh, ite_and]

theorem mult_second :
    r.{u,v} ∘ₗ TensorProduct.map LinearMap.id mu.{u,v} ∘ₗ (TensorProduct.assoc K.{u} B.{v} B.{v} B.{v}).toLinearMap =
      (toConv r13.{u,v} * toConv r12.{u,v}).ofConv := by
  apply triple_ext
  intro w x y
  obtain ⟨m,a,b,rfl⟩ := word_rep w
  obtain ⟨n,c,d,rfl⟩ := word_rep x
  obtain ⟨p,e,f,rfl⟩ := word_rep y
  obtain ⟨i₀,k₀,hik⟩ := cat_exists (m := m) (n := p) (cat e a) (by rw [cat_len, Nat.add_comm])
  change (r.{u,v} ∘ₗ TensorProduct.map LinearMap.id mu.{u,v} ∘ₗ (TensorProduct.assoc K.{u} B.{v} B.{v} B.{v}).toLinearMap)
      ((mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) ⊗ₜ[K.{u}] mat.{v} e f) =
    (toConv r13.{u,v} * toConv r12.{u,v}).ofConv ((mat.{v} a b ⊗ₜ[K.{u}] mat.{v} c d) ⊗ₜ[K.{u}] mat.{v} e f)
  rw [conv_triple]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.mul'_apply, mat_mul, r_mat, r13_apply,
    r12_apply, counit_mat, ← hik, cat_inj, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hh : cat (Fin.append c e) a = cat b (Fin.append d f) ↔ k₀ = f ∧ cat c i₀ = cat b d := by
    simp only [cat, ofFn_append] at *
    rw [List.append_assoc (List.ofFn c), ← hik, ← List.append_assoc (List.ofFn c),
      ← List.append_assoc (List.ofFn b)]
    have hl := cat_len c i₀
    have hr := cat_len b d
    unfold cat at hl hr
    rw [append_eq_iff (hl.trans ((Nat.add_comm n m).trans hr.symm)), List.ofFn_inj, and_comm]
  simp only [hh, ite_and]

theorem coquasi : OMA.S_mo_88119.IsCoquasitriangular K.{u} B.{v} r.{u,v} :=
  ⟨s.{u,v}, ⟨inv_left, inv_right⟩, quasi, mult_first, mult_second⟩

def coord (q : W) : B.{v} →ₗ[K.{u}] K.{u} :=
  Finsupp.lapply q ∘ₗ matBasis.{u,v}.repr.toLinearMap

theorem coord_basis (q w : W) :
    coord.{u,v} q (basis.{v} w) = if q = w then 1 else 0 := by
  change (reprK.{u,v} (basis.{v} w)) q = _
  rw [reprK_basis, Finsupp.single_apply]
  by_cases h : q = w
  · simp only [if_pos h, if_pos h.symm]
  · simp only [if_neg h, if_neg (Ne.symm h)]

def pick (q w : W) : B.{v} ⊗[K.{u}] B.{v} →ₗ[K.{u}] K.{u} :=
  TensorProduct.lift ((LinearMap.mul K.{u} K.{u}).compl₁₂ (coord.{u,v} q) (coord.{u,v} w))

@[simp] theorem pick_tmul (q w : W) (x y : B.{v}) :
    pick.{u,v} q w (x ⊗ₜ[K.{u}] y) = coord.{u,v} q x * coord.{u,v} w y := by
  rfl

theorem diff_length {m n} (a b : V m) (c d : V n) (h : m ≠ n) : word a b ≠ word c d := by
  intro hw
  apply h
  simpa only [word_len] using congrArg (fun w : W => (FreeMonoid.toList w).length) hw

theorem lin_ite_apply (p : Prop) [Decidable p] (f : B.{v} →ₗ[K.{u}] K.{u}) (x : B.{v}) :
    (if p then f else 0) x = if p then f x else 0 := by
  by_cases hp : p <;> simp [hp]

theorem pick_comul {n} (a b i j : V n) :
    pick.{u,v} (word a i) (word j b) ∘ₗ Coalgebra.comul =
      if i = j then coord.{u,v} (word a b) else 0 := by
  apply basis_ext
  intro w
  obtain ⟨m,c,d,rfl⟩ := word_rep w
  change (pick.{u,v} (word a i) (word j b) ∘ₗ Coalgebra.comul) (mat.{v} c d) = _
  simp only [LinearMap.comp_apply, comul_mat, map_sum, pick_tmul]
  by_cases hn : n = m
  · subst m
    simp only [coord_basis, word_inj, lin_ite_apply, LinearMap.zero_apply]
    by_cases hac : a = c
    · by_cases hbd : b = d
      · simp only [hac, hbd, true_and, and_true, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true]
        by_cases hij : i = j
        · subst j
          simp
        · simp [hij, Ne.symm hij]
      · simp [hac, hbd]
    · simp [hac]
  · have hne (t : V m) : word a i ≠ word c t := diff_length a i c t hn
    simp only [lin_ite_apply, LinearMap.zero_apply, coord_basis, if_neg (diff_length a b c d hn),
      if_neg (hne _), zero_mul, Finset.sum_const_zero, ite_self]

theorem group_coord {g : B.{v}} (hg : Coalgebra.comul (R := K.{u}) g = g ⊗ₜ[K.{u}] g)
    {n} (a b i j : V n) :
    coord.{u,v} (word a i) g * coord.{u,v} (word j b) g = if i = j then coord.{u,v} (word a b) g else 0 := by
  have he := LinearMap.congr_fun (pick_comul.{u,v} a b i j) g
  simpa only [LinearMap.comp_apply, hg, pick_tmul, lin_ite_apply, LinearMap.zero_apply] using he

-- A nonzero matrix coefficient would force two nonzero factors in an off-diagonal entry.
theorem positive_coord {g : B.{v}} (hg : Coalgebra.comul (R := K.{u}) g = g ⊗ₜ[K.{u}] g)
    {n} (a b : V (n+1)) : coord.{u,v} (word a b) g = 0 := by
  let i : V (n+1) := fun _ => 0
  let j : V (n+1) := fun _ => 1
  have hij : i ≠ j := by
    intro he
    have hh := congrFun he 0
    exact (by decide : (0 : I) ≠ 1) hh
  by_contra hn
  have hi := group_coord.{u,v} hg a b i i
  have hj := group_coord.{u,v} hg a b j j
  have hi₀ : coord.{u,v} (word a i) g ≠ 0 := by
    intro hz
    exact hn (by simpa [hz] using hi.symm)
  have hj₀ : coord.{u,v} (word j b) g ≠ 0 := by
    intro hz
    exact hn (by simpa [hz] using hj.symm)
  exact (mul_ne_zero hi₀ hj₀) (by simpa only [if_neg hij] using group_coord.{u,v} hg a b i j)

theorem all_group_units (g : B.{v})
    (hg : g ≠ 0 ∧ Coalgebra.comul (R := K.{u}) g = g ⊗ₜ[K.{u}] g) : IsUnit g := by
  let t := coord.{u,v} 1 g
  have he : g = t • basis.{v} 1 := by
    apply matBasis.{u,v}.repr.injective
    ext w
    change coord.{u,v} w g = coord.{u,v} w (t • basis.{v} 1)
    rw [map_smul, coord_basis]
    by_cases hw : w = 1
    · subst w
      rw [if_pos rfl, smul_eq_mul, mul_one]
    · rw [if_neg hw, smul_zero]
      obtain ⟨n,a,b,rfl⟩ := word_rep w
      cases n with
      | zero => exact (hw (word_zero a b)).elim
      | succ n => exact positive_coord hg.2 a b
  have ht : t ≠ 0 := by
    intro hz
    exact hg.1 (by rw [he, hz, zero_smul])
  let a : V 0 := fun i => Fin.elim0 i
  have hmul : t * t = 1 * t := by
    simpa only [word_zero, if_true, one_mul, t] using group_coord.{u,v} hg.2 a a a a
  have h1 := mul_right_cancel₀ ht hmul
  rw [he, h1, one_smul, basis_one]
  exact isUnit_one

-- The degree-zero projection kills all the generators.
def aug : B.{v} →ₐ[K.{u}] K.{u} := extend fun _ => 0

@[simp] theorem aug_letter (i j : I) : aug.{u,v} (letter.{v} i j) = 0 :=
  extend_letter _ _ _

theorem no_antipode :
    ¬ ∃ S : B.{v} →ₗ[K.{u}] B.{v},
      toConv S * toConv LinearMap.id = 1 ∧ toConv LinearMap.id * toConv S = 1 := by
  rintro ⟨S,hS,_⟩
  have h := congrArg (fun f : WithConv (B.{v} →ₗ[K.{u}] B.{v}) => aug.{u,v} (f.ofConv (letter.{v} 0 0))) hS
  have hc : Coalgebra.comul (R := K.{u}) (letter.{v} 0 0) = ∑ t : I, letter.{v} 0 t ⊗ₜ[K.{u}] letter.{v} t 0 :=
    D_letter _ _
  have he : Coalgebra.counit (R := K.{u}) (letter.{v} 0 0) = 1 := by
    change E.{u,v} (letter.{v} 0 0) = 1
    simp [delta]
  simp only [LinearMap.convMul_apply, hc, map_sum, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.mul'_apply, map_mul, aug_letter, mul_zero,
    Finset.sum_const_zero, LinearMap.convOne_apply, he, map_one] at h
  exact zero_ne_one h

end MO88119

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88119.main) := by
  intro h
  exact MO88119.no_antipode
    (@h MO88119.K inferInstance MO88119.B inferInstance MO88119.matBialgebra
      MO88119.r MO88119.coquasi MO88119.all_group_units)
