import OMAStatements.S_mo_342872

open OMA.S_mo_342872
open scoped BigOperators
universe u v w a
namespace OMA.MagnitudeCounterexample
noncomputable section

abbrev Vert := Fin 3
abbrev Leg := Fin 2
abbrev Edge := Leg × Fin 5

def tail (p : Edge) : Vert := p.1.castSucc
def head (p : Edge) : Vert := p.1.succ

abbrev Diag := Vert → ℚ
abbrev Off := Edge → ℚ

def leftHom : Diag →+* Off where
  toFun r p := r (tail p)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def rightHom : Diagᵐᵒᵖ →+* Off where
  toFun r p := r.unop (head p)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' r s := funext fun p => mul_comm (s.unop (head p)) (r.unop (head p))

instance : Module Diag Off := Module.compHom Off leftHom
instance : Module Diagᵐᵒᵖ Off := Module.compHom Off rightHom

@[simp] theorem left_apply (r : Diag) (m : Off) (p : Edge) :
    (r • m) p = r (tail p) * m p := rfl

@[simp] theorem right_apply (r : Diagᵐᵒᵖ) (m : Off) (p : Edge) :
    (r • m) p = r.unop (head p) * m p := rfl

instance : SMulCommClass Diag Diagᵐᵒᵖ Off where
  smul_comm r s m := by
    funext p
    simp only [left_apply, right_apply]
    ring

instance : IsScalarTower ℚ Diag Off where
  smul_assoc k r m := by
    funext p
    change (k * r (tail p)) * m p = k * (r (tail p) * m p)
    exact mul_assoc _ _ _

instance : IsScalarTower ℚ Diagᵐᵒᵖ Off where
  smul_assoc k r m := by
    funext p
    change (k * r.unop (head p)) * m p = k * (r.unop (head p) * m p)
    exact mul_assoc _ _ _

abbrev Base := TrivSqZeroExt Diag Off
abbrev Alg := ULift.{a} Base
def K := ULift.{u} ℚ

instance fieldK : Field K.{u} := inferInstanceAs (Field (ULift.{u} ℚ))

def K.down (x : K.{u}) : ℚ := (show ULift.{u} ℚ from x).down
def K.up (x : ℚ) : K.{u} := ULift.up x

@[simp] theorem K.up_down (x : K.{u}) : K.up x.down = x := rfl
abbrev V := ULift.{v} Vert

instance algebraAlg : Algebra K.{u} Alg.{a} :=
  Algebra.compHom _ (show K.{u} →+* ℚ from ULift.ringEquiv.toRingHom)

def Alg.fst (x : Alg.{a}) : Diag := x.down.fst
def Alg.snd (x : Alg.{a}) : Off := x.down.snd

theorem Alg.ext {x y : Alg.{a}} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  congrArg ULift.up (TrivSqZeroExt.ext h₁ h₂)

@[simp] theorem fst_add (x y : Alg.{a}) : (x + y).fst = x.fst + y.fst := rfl
@[simp] theorem snd_add (x y : Alg.{a}) : (x + y).snd = x.snd + y.snd := rfl
@[simp] theorem fst_zero : (0 : Alg.{a}).fst = 0 := rfl
@[simp] theorem snd_zero : (0 : Alg.{a}).snd = 0 := rfl
@[simp] theorem fst_one : (1 : Alg.{a}).fst = 1 := rfl
@[simp] theorem snd_one : (1 : Alg.{a}).snd = 0 := rfl

@[simp] theorem K_smul_fst (c : K.{u}) (x : Alg.{a}) (i : Vert) :
    (c • x).fst i = c.down * x.fst i := rfl

@[simp] theorem K_smul_snd (c : K.{u}) (x : Alg.{a}) (p : Edge) :
    (c • x).snd p = c.down * x.snd p := rfl

def coord : Alg.{a} ≃ₗ[K.{u}] (Sum Vert Edge → K.{u}) where
  toFun x s := K.up (Sum.elim x.fst x.snd s)
  invFun f := ⟨⟨fun i => (f (.inl i)).down, fun p => (f (.inr p)).down⟩⟩
  left_inv x := Alg.ext rfl rfl
  right_inv f := by funext s; cases s <;> rfl
  map_add' x y := by funext s; cases s <;> rfl
  map_smul' k x := by funext s; cases s <;> rfl

instance finiteAlg : FiniteDimensional K.{u} Alg.{a} :=
  FiniteDimensional.of_injective coord.toLinearMap coord.injective

def diagonal (i : Vert) : Alg →ₗ[ℚ] ℚ where
  toFun x := x.fst i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def arrowCoord (p : Edge) : Alg →ₗ[ℚ] ℚ where
  toFun x := x.snd p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem fst_sum {ι : Type*} (s : Finset ι) (f : ι → Alg) (i : Vert) :
    (∑ j ∈ s, f j).fst i = ∑ j ∈ s, (f j).fst i :=
  map_sum (diagonal i) f s

@[simp] theorem snd_sum {ι : Type*} (s : Finset ι) (f : ι → Alg) (p : Edge) :
    (∑ j ∈ s, f j).snd p = ∑ j ∈ s, (f j).snd p :=
  map_sum (arrowCoord p) f s

def e (i : Vert) : Alg.{a} := ⟨TrivSqZeroExt.inl (Pi.single i 1)⟩
def b (p : Edge) : Alg.{a} := ⟨TrivSqZeroExt.inr (Pi.single p 1)⟩

@[simp] theorem e_fst (i j : Vert) :
    (e i).fst j = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [e, Alg.fst, h]

@[simp] theorem e_snd (i : Vert) (p : Edge) : (e i).snd p = 0 := rfl

@[simp] theorem b_fst (p : Edge) (i : Vert) : (b p).fst i = 0 := rfl

@[simp] theorem b_snd (p q : Edge) :
    (b p).snd q = if q = p then 1 else 0 := by
  by_cases h : q = p <;> simp [b, Alg.snd, h]

@[simp] theorem mul_fst (x y : Alg) (i : Vert) :
    (x * y).fst i = x.fst i * y.fst i := rfl

@[simp] theorem mul_snd (x y : Alg) (p : Edge) :
    (x * y).snd p = x.fst (tail p) * y.snd p + y.fst (head p) * x.snd p := rfl

@[simp] theorem sum_e : (∑ i, e.{a} i) = 1 := by
  apply Alg.ext
  · funext j
    simp
  · funext p
    simp

@[simp] theorem e_mul_e (i j : Vert) : e i * e j = if i = j then e i else 0 := by
  apply Alg.ext
  · funext k
    by_cases h : i = j
    · subst j
      by_cases hk : k = i <;> simp [hk]
    · by_cases hk : k = i
      · subst k
        simp [h]
      · simp [h, hk]
  · funext p
    by_cases h : i = j <;> simp [h]

@[simp] theorem e_mul_b (i : Vert) (p : Edge) : e i * b p = if tail p = i then b p else 0 := by
  apply Alg.ext
  · funext j
    by_cases h : tail p = i <;> simp [h]
  · funext q
    by_cases hq : q = p
    · subst q
      by_cases h : tail p = i <;> simp [h]
    · by_cases h : tail p = i <;> simp [h, hq]

@[simp] theorem b_mul_e (p : Edge) (i : Vert) : b p * e i = if head p = i then b p else 0 := by
  apply Alg.ext
  · funext j
    by_cases h : head p = i <;> simp [h]
  · funext q
    by_cases hq : q = p
    · subst q
      by_cases h : head p = i <;> simp [h]
    · by_cases h : head p = i <;> simp [h, hq]

@[simp] theorem b_mul_b (p q : Edge) : b p * b q = 0 := by
  apply Alg.ext <;> funext i <;> simp

@[simp] theorem alg_smul_fst (k : ℚ) (x : Alg) (i : Vert) :
    (k • x).fst i = k * x.fst i := rfl

@[simp] theorem alg_smul_snd (k : ℚ) (x : Alg) (p : Edge) :
    (k • x).snd p = k * x.snd p := rfl

theorem coordinates (x : Alg.{a}) : (∑ i, x.fst i • e i) + (∑ p, x.snd p • b p) = x := by
  apply Alg.ext
  · funext i
    simp [mul_ite]
  · funext p
    simp [mul_ite]

theorem tail_lt_head (p : Edge) : (tail p).val < (head p).val := Nat.lt_succ_self _

theorem upper_corner (i j : Vert) (x : Alg) (h : j.val ≤ i.val) :
    e i * x * e j = if i = j then x.fst i • e i else 0 := by
  apply Alg.ext
  · funext l
    by_cases hij : i = j
    · subst j
      by_cases hl : l = i <;> simp [hl]
    · by_cases hl : l = i
      · subst l
        simp [hij]
      · simp [hij, hl]
  · funext p
    have hp : ¬ (tail p = i ∧ head p = j) := by
      rintro ⟨h₁, h₂⟩
      have hh := tail_lt_head p
      rw [h₁, h₂] at hh
      omega
    by_cases h₁ : tail p = i <;> by_cases h₂ : head p = j <;> by_cases hij : i = j <;>
      simp_all

theorem coordinatesV (x : Alg.{a}) :
    (∑ i : V.{v}, (K.up (x.fst i.down) : K.{u}) • e i.down) +
      (∑ p, (K.up (x.snd p) : K.{u}) • b p) = x := by
  have hh (r : ℚ) (y : Alg.{a}) : (K.up r : K.{u}) • y = r • y := rfl
  simp only [hh]
  have hh' : (∑ i : V.{v}, x.fst i.down • e.{a} i.down) = ∑ i : Vert, x.fst i • e.{a} i :=
    Equiv.sum_comp (Equiv.ulift : V.{v} ≃ Vert) (fun i => x.fst i • e i)
  rw [hh']
  exact coordinates x

theorem sum_eV : (∑ i : V.{v}, e.{a} i.down) = 1 := by
  calc
    (∑ i : V.{v}, e.{a} i.down) = ∑ i : Vert, e.{a} i :=
      Equiv.sum_comp (Equiv.ulift : V.{v} ≃ Vert) e
    _ = 1 := sum_e

instance quiver : Quiver.{w} V.{v} where
  Hom i j := ULift.{w} {p : Edge // tail p = i.down ∧ head p = j.down}

abbrev AV := @Arrow V.{v} quiver.{v,w}

def toArrow (p : Edge) : AV.{v,w} :=
  ⟨ULift.up (tail p), ULift.up (head p), ⟨⟨p, rfl, rfl⟩⟩⟩

def toEdge (a : AV.{v,w}) : Edge := a.2.2.down.val

@[simp] theorem toEdge_toArrow (p : Edge) : toEdge (toArrow.{v,w} p) = p := rfl

@[simp] theorem toArrow_toEdge (a : AV.{v,w}) : toArrow (toEdge a) = a := by
  rcases a with ⟨⟨i⟩, ⟨j⟩, ⟨⟨p, hi, hj⟩⟩⟩
  change tail p = i at hi
  change head p = j at hj
  subst i
  subst j
  rfl

instance finiteArrow : Finite AV.{v,w} :=
  Finite.of_injective toEdge (fun x y h => by
    calc
      x = toArrow (toEdge x) := (toArrow_toEdge x).symm
      _ = toArrow (toEdge y) := congrArg (toArrow.{v,w}) h
      _ = y := toArrow_toEdge y)

abbrev FA := FreeAlgebra K.{u} (V.{v} ⊕ AV.{v,w})

def φ : FA.{u,v,w} →ₐ[K.{u}] Alg.{a} :=
  FreeAlgebra.lift K.{u} (Sum.elim (fun i : V.{v} => e i.down) (b ∘ toEdge))

@[simp] theorem φ_vertex (i : V.{v}) : φ.{u,v,w,a} (vertexGenerator K.{u} i) = e.{a} i.down := by
  simp [φ, vertexGenerator]

@[simp] theorem φ_arrow (a' : AV.{v,w}) : φ.{u,v,w,a} (arrowGenerator K.{u} a') = b.{a} (toEdge a') := by
  simp [φ, arrowGenerator]

@[simp] theorem liftZero : (K.up (0 : ℚ) : K.{u}) = 0 := rfl
@[simp] theorem liftOne : (K.up (1 : ℚ) : K.{u}) = 1 := rfl
theorem liftAdd (x y : ℚ) : (K.up (x + y) : K.{u}) = K.up x + K.up y := rfl
theorem liftMul (x y : ℚ) : (K.up (x * y) : K.{u}) = K.up x * K.up y := rfl

def normal : Alg.{a} →ₗ[K.{u}] FA.{u,v,w} where
  toFun x := (∑ i : V.{v}, (K.up (x.fst i.down) : K.{u}) • vertexGenerator K.{u} i) +
    ∑ p, (K.up (x.snd p) : K.{u}) • arrowGenerator K.{u} (toArrow p)
  map_add' x y := by
    simp only [fst_add, snd_add, Pi.add_apply, liftAdd, add_smul,
      Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [K_smul_fst, K_smul_snd, liftMul, K.up_down, mul_smul, smul_add, Finset.smul_sum,
      RingHom.id_apply]

@[simp] theorem normal_e (i : V.{v}) : normal (e.{a} i.down) = (vertexGenerator K.{u} i : FA.{u,v,w}) := by
  change (∑ j : V.{v}, (K.up ((e.{a} i.down).fst j.down) : K.{u}) • vertexGenerator K.{u} j) +
    (∑ p, (K.up ((e.{a} i.down).snd p) : K.{u}) • arrowGenerator K.{u} (toArrow p)) = _
  simp [apply_ite (K.up : ℚ → K.{u}), ← ULift.ext_iff, ite_smul]

@[simp] theorem normal_b (p : Edge) : normal (b.{a} p) = (arrowGenerator K.{u} (toArrow p) : FA.{u,v,w}) := by
  change (∑ j : V.{v}, (K.up ((b.{a} p).fst j.down) : K.{u}) • vertexGenerator K.{u} j) +
    (∑ q, (K.up ((b.{a} p).snd q) : K.{u}) • arrowGenerator K.{u} (toArrow q)) = _
  simp [apply_ite (K.up : ℚ → K.{u}), ite_smul]

theorem φ_normal (x : Alg.{a}) : φ.{u,v,w,a} (normal x) = x := by
  change φ.{u,v,w,a} ((∑ i : V.{v}, (K.up (x.fst i.down) : K.{u}) • vertexGenerator K.{u} i) +
    ∑ p, (K.up (x.snd p) : K.{u}) • arrowGenerator K.{u} (toArrow p)) = _
  simpa only [map_add, map_sum, map_smul, φ_vertex, φ_arrow, toEdge_toArrow]
    using coordinatesV.{u,v,a} x

def J : TwoSidedIdeal FA.{u,v,w} := pathRelations K.{u} V.{v} ⊔ arrowWordIdeal K.{u} V.{v} 2

theorem words_two (a : Fin 2 → AV.{v,w}) :
    (List.ofFn (fun i => arrowGenerator K.{u} (a i))).prod =
      arrowGenerator K.{u} (a 0) * arrowGenerator K.{u} (a 1) := by
  simp [List.ofFn_succ]

theorem J_lower : J.{u,v,w} ≤ TwoSidedIdeal.ker φ.{u,v,w,a} := by
  apply sup_le
  · apply TwoSidedIdeal.span_le.mpr
    rintro x (((hx | ⟨⟨i, j⟩, rfl⟩) | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · have h : x = (∑ i : V.{v}, vertexGenerator K.{u} i) - 1 := hx
      subst x
      simp [TwoSidedIdeal.mem_ker, sum_eV]
    · by_cases h : i = j <;> simp [TwoSidedIdeal.mem_ker, h, ← ULift.ext_iff]
    · have h : tail (toEdge a) = a.1.down := a.2.2.down.property.1
      simp [TwoSidedIdeal.mem_ker, h]
    · have h : head (toEdge a) = a.2.1.down := a.2.2.down.property.2
      simp [TwoSidedIdeal.mem_ker, h]
  · apply TwoSidedIdeal.span_le.mpr
    rintro _ ⟨a, rfl⟩
    simp [TwoSidedIdeal.mem_ker]

abbrev QA := J.{u,v,w}.ringCon.Quotient
def qRing : FA.{u,v,w} →+* QA.{u,v,w} := J.ringCon.mk'

instance : Algebra K.{u} QA.{u,v,w} where
  smul r x := qRing (algebraMap K.{u} FA.{u,v,w} r) * x
  algebraMap := qRing.comp (algebraMap K.{u} FA.{u,v,w})
  commutes' r x := by
    obtain ⟨y, rfl⟩ := J.ringCon.mk'_surjective x
    change qRing (algebraMap K.{u} FA.{u,v,w} r) * qRing y = qRing y * qRing (algebraMap K.{u} FA.{u,v,w} r)
    rw [← map_mul, ← map_mul, Algebra.commutes]
  smul_def' _ _ := rfl

def q : FA.{u,v,w} →ₐ[K.{u}] QA.{u,v,w} where
  toRingHom := qRing
  commutes' _ := rfl

theorem q_rel (x y : FA.{u,v,w}) (h : x - y ∈ J) : q x = q y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  change ((↑(x - y)) : QA.{u,v,w}) = ↑(0 : FA.{u,v,w})
  exact (RingCon.eq _).mpr ((TwoSidedIdeal.mem_iff _ _).mp h)

theorem q_sum : (∑ i : V.{v}, q.{u,v,w} (vertexGenerator K.{u} i)) = 1 := by
  rw [← map_sum, ← map_one q]
  apply q_rel
  refine (show pathRelations K.{u} V.{v} ≤ J from le_sup_left) ?_
  apply TwoSidedIdeal.subset_span
  exact Or.inl (Or.inl (Or.inl rfl))

theorem q_ee (i j : V.{v}) :
    q.{u,v,w} (vertexGenerator K.{u} i) * q.{u,v,w} (vertexGenerator K.{u} j) =
      if i = j then q.{u,v,w} (vertexGenerator K.{u} i) else 0 := by
  rw [← map_mul]
  have h : q (if i = j then vertexGenerator K.{u} i else 0) =
      if i = j then q.{u,v,w} (vertexGenerator K.{u} i) else 0 := by
    split <;> simp_all
  rw [← h]
  apply q_rel
  refine (show pathRelations K.{u} V.{v} ≤ J from le_sup_left) ?_
  apply TwoSidedIdeal.subset_span
  exact Or.inl (Or.inl (Or.inr ⟨(i, j), rfl⟩))

theorem q_eb_self (p : Edge) :
    q.{u,v,w} (vertexGenerator K.{u} (ULift.up (tail p) : V.{v})) * q.{u,v,w} (arrowGenerator K.{u} (toArrow p)) =
      q.{u,v,w} (arrowGenerator K.{u} (toArrow p)) := by
  rw [← map_mul]
  apply q_rel
  refine (show pathRelations K.{u} V.{v} ≤ J from le_sup_left) ?_
  apply TwoSidedIdeal.subset_span
  exact Or.inl (Or.inr ⟨toArrow p, rfl⟩)

theorem q_be_self (p : Edge) :
    q.{u,v,w} (arrowGenerator K.{u} (toArrow p)) * q.{u,v,w} (vertexGenerator K.{u} (ULift.up (head p) : V.{v})) =
      q.{u,v,w} (arrowGenerator K.{u} (toArrow p)) := by
  rw [← map_mul]
  apply q_rel
  refine (show pathRelations K.{u} V.{v} ≤ J from le_sup_left) ?_
  apply TwoSidedIdeal.subset_span
  exact Or.inr ⟨toArrow p, rfl⟩

theorem q_eb (i : V.{v}) (p : Edge) :
    q.{u,v,w} (vertexGenerator K.{u} i) * q.{u,v,w} (arrowGenerator K.{u} (toArrow p)) =
      if (ULift.up (tail p) : V.{v}) = i then q.{u,v,w} (arrowGenerator K.{u} (toArrow p)) else 0 := by
  by_cases h : (ULift.up (tail p) : V.{v}) = i
  · rw [if_pos h, ← h, q_eb_self]
  · rw [if_neg h]
    conv_lhs => arg 2; rw [← q_eb_self p]
    rw [← mul_assoc, q_ee, if_neg (Ne.symm h), zero_mul]

theorem q_be (p : Edge) (i : V.{v}) :
    q.{u,v,w} (arrowGenerator K.{u} (toArrow p)) * q.{u,v,w} (vertexGenerator K.{u} i) =
      if (ULift.up (head p) : V.{v}) = i then q.{u,v,w} (arrowGenerator K.{u} (toArrow p)) else 0 := by
  by_cases h : (ULift.up (head p) : V.{v}) = i
  · rw [if_pos h, ← h, q_be_self]
  · rw [if_neg h]
    conv_lhs => arg 1; rw [← q_be_self p]
    rw [mul_assoc, q_ee, if_neg h, mul_zero]

theorem q_bb (p s : Edge) :
    q.{u,v,w} (arrowGenerator K.{u} (toArrow p)) * q.{u,v,w} (arrowGenerator K.{u} (toArrow s)) = 0 := by
  rw [← map_mul, ← map_zero q]
  apply q_rel
  rw [sub_zero]
  refine (show arrowWordIdeal K.{u} V.{v} 2 ≤ J from le_sup_right) ?_
  apply TwoSidedIdeal.subset_span
  refine ⟨![toArrow p, toArrow s], ?_⟩
  exact words_two ![toArrow p, toArrow s]

theorem linear_ext {X : Type*} [AddCommMonoid X] [Module K.{u} X]
    (l r : Alg.{a} →ₗ[K.{u}] X) (he : ∀ i : V.{v}, l (e i.down) = r (e i.down))
    (hb : ∀ p, l (b p) = r (b p)) : l = r := by
  apply LinearMap.ext
  intro x
  have hx : (∑ i : V.{v}, (K.up (x.fst i.down) : K.{u}) • e i.down) +
      (∑ p, (K.up (x.snd p) : K.{u}) • b p) = x := coordinatesV.{u,v,a} x
  rw [← hx]
  simp only [map_add, map_sum, map_smul, he, hb]

theorem q_normal_mul (x y : Alg.{a}) :
    q.{u,v,w} (normal (x * y)) = q.{u,v,w} (normal x) * q.{u,v,w} (normal y) := by
  let s : Alg.{a} →ₗ[K.{u}] QA.{u,v,w} := q.{u,v,w}.toLinearMap.comp normal
  have right (a : Alg.{a})
      (he : ∀ i : V.{v}, s (a * e i.down) = s a * s (e i.down))
      (hb : ∀ p, s (a * b p) = s a * s (b p)) (z : Alg.{a}) :
      s (a * z) = s a * s z :=
    LinearMap.congr_fun (linear_ext (s.comp (LinearMap.mulLeft K.{u} a))
      ((LinearMap.mulLeft K.{u} (s a)).comp s) he hb) z
  have le (i : V.{v}) : s (e i.down * y) = s (e i.down) * s y := by
    apply right
    · intro j
      change q.{u,v,w} (normal (e i.down * e j.down)) = q.{u,v,w} (normal (e i.down)) * q.{u,v,w} (normal (e j.down))
      by_cases h : i = j <;> simp [q_ee, h, ← ULift.ext_iff]
    · intro p
      change q.{u,v,w} (normal (e i.down * b p)) = q.{u,v,w} (normal (e i.down)) * q.{u,v,w} (normal (b.{a} p))
      by_cases h : tail p = i.down
      · have hh : (ULift.up (tail p) : V.{v}) = i := ULift.down_injective h
        simp [q_eb, h, hh]
      · have hh : (ULift.up (tail p) : V.{v}) ≠ i := fun hh => h (congrArg ULift.down hh)
        simp [q_eb, h, hh]
  have lb (p : Edge) : s (b p * y) = s (b p) * s y := by
    apply right
    · intro i
      change q.{u,v,w} (normal (b p * e i.down)) = q.{u,v,w} (normal (b.{a} p)) * q.{u,v,w} (normal (e i.down))
      by_cases h : head p = i.down
      · have hh : (ULift.up (head p) : V.{v}) = i := ULift.down_injective h
        simp [q_be, h, hh]
      · have hh : (ULift.up (head p) : V.{v}) ≠ i := fun hh => h (congrArg ULift.down hh)
        simp [q_be, h, hh]
    · intro j
      change q.{u,v,w} (normal (b p * b j)) = q.{u,v,w} (normal (b.{a} p)) * q.{u,v,w} (normal (b j))
      simp [q_bb]
  exact LinearMap.congr_fun (linear_ext (s.comp (LinearMap.mulRight K.{u} y))
    ((LinearMap.mulRight K.{u} (s y)).comp s) le lb) x

theorem quotient_normal (x : FA.{u,v,w}) : q.{u,v,w} (normal (φ.{u,v,w,a} x)) = q x := by
  induction x using FreeAlgebra.induction K.{u} (V.{v} ⊕ AV.{v,w}) with
  | grade0 r =>
    rw [AlgHom.commutes φ]
    have h : q.{u,v,w} (normal (1 : Alg.{a})) = 1 := by
      have he : q.{u,v,w} (normal (∑ i : V.{v}, e.{a} i.down)) =
          q.{u,v,w} (normal (1 : Alg.{a})) :=
        congrArg (fun x : Alg.{a} => q.{u,v,w} (normal x)) sum_eV
      simpa only [map_sum, normal_e, q_sum] using he.symm
    calc
      q.{u,v,w} (normal (algebraMap K.{u} Alg.{a} r)) = q.{u,v,w} (normal (r • (1 : Alg.{a}))) := by
        rw [Algebra.algebraMap_eq_smul_one]
      _ = r • q.{u,v,w} (normal 1) := by rw [map_smul, map_smul]
      _ = q.{u,v,w} (algebraMap K.{u} FA.{u,v,w} r) := by
        rw [h, AlgHom.commutes q.{u,v,w}]
        exact (Algebra.algebraMap_eq_smul_one r).symm
  | grade1 g =>
    cases g with
    | inl i => change q.{u,v,w} (normal (φ.{u,v,w,a} (vertexGenerator K.{u} i))) = q.{u,v,w} (vertexGenerator K.{u} i); simp
    | inr a => change q.{u,v,w} (normal (φ.{u,v,w,a} (arrowGenerator K.{u} a))) = q.{u,v,w} (arrowGenerator K.{u} a); simp
  | mul x y hx hy => rw [map_mul, q_normal_mul, hx, hy, map_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]

theorem presentation : IsBoundQuiverPresentation φ.{u,v,w,a} := by
  refine ⟨fun x => ⟨normal x, φ_normal x⟩, 2, le_rfl, J_lower, ?_⟩
  intro x hx
  have hφ := (TwoSidedIdeal.mem_ker φ).mp hx
  have hq := quotient_normal x
  rw [hφ, map_zero, map_zero] at hq
  exact (TwoSidedIdeal.mem_iff J x).mpr ((RingCon.eq _).mp hq.symm)

def keep (i j : Vert) : Sum Vert Edge → Prop
  | .inl l => l = i ∧ l = j
  | .inr p => tail p = i ∧ head p = j

instance (i j : Vert) (s : Sum Vert Edge) : Decidable (keep i j s) := by
  cases s <;> unfold keep <;> infer_instance

def corner (i j : Vert) : Alg.{a} →ₗ[K.{u}] Alg.{a} :=
  (LinearMap.mulLeft K.{u} (e i)).comp (LinearMap.mulRight K.{u} (e j))

theorem corner_coord (i j : Vert) (x : Alg.{a}) (s : Sum Vert Edge) :
    (coord : Alg.{a} ≃ₗ[K.{u}] (Sum Vert Edge → K.{u})) (corner.{u,a} i j x) s =
      if keep i j s then coord x s else (0 : K.{u}) := by
  cases s with
  | inl l =>
    change (K.up ((e i * (x * e j)).fst l) : K.{u}) =
      if l = i ∧ l = j then K.up (x.fst l) else 0
    by_cases h : l = i <;> by_cases h' : l = j <;> simp [h, h', apply_ite (K.up : ℚ → K.{u})]
  | inr p =>
    change (K.up ((e i * (x * e j)).snd p) : K.{u}) =
      if tail p = i ∧ head p = j then K.up (x.snd p) else 0
    by_cases h : tail p = i <;> by_cases h' : head p = j <;> simp [h, h', apply_ite (K.up : ℚ → K.{u})]

theorem corner_rank (i j : Vert) :
    Module.finrank K.{u} (corner i j : Alg.{a} →ₗ[K.{u}] Alg.{a}).range = Fintype.card {s // keep i j s} := by
  let trim : (corner i j : Alg.{a} →ₗ[K.{u}] Alg.{a}).range →ₗ[K.{u}] ({s // keep i j s} → K.{u}) :=
    { toFun := fun x s => coord (x : Alg.{a}) s.val
      map_add' := by
        intro x y
        funext s
        change coord ((x : Alg.{a}) + (y : Alg.{a})) s.val = _
        rw [map_add]
        rfl
      map_smul' := by
        intro c x
        funext s
        change coord (c • (x : Alg.{a})) s.val = _
        rw [map_smul]
        rfl }
  have bij : Function.Bijective trim := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply coord.injective
      funext s
      by_cases hs : keep i j s
      · exact congrFun h ⟨s, hs⟩
      · obtain ⟨a, ha⟩ := x.property
        obtain ⟨b, hb⟩ := y.property
        change corner.{u,a} i j a = (x : Alg.{a}) at ha
        change corner.{u,a} i j b = (y : Alg.{a}) at hb
        change coord (x : Alg.{a}) s = coord (y : Alg.{a}) s
        rw [← ha, ← hb, corner_coord, corner_coord, if_neg hs, if_neg hs]
    · intro f
      let g : Sum Vert Edge → K.{u} := fun s => if hs : keep i j s then f ⟨s, hs⟩ else 0
      let a := coord.symm g
      refine ⟨⟨corner.{u,a} i j a, a, rfl⟩, ?_⟩
      funext s
      change coord (corner.{u,a} i j a) s.val = f s
      rw [corner_coord, if_pos s.property]
      simp [a, g, s.property]
  rw [(LinearEquiv.ofBijective trim bij).finrank_eq, Module.finrank_pi_fintype]
  simp

def C : Matrix Vert Vert ℚ :=
  fun i j => if i.val = j.val then 1 else if i.val + 1 = j.val then 5 else 0

def D : Matrix Vert Vert ℚ :=
  fun i j => if i.val = j.val then 1 else if i.val + 1 = j.val then -5
    else if i.val + 2 = j.val then 25 else 0

theorem cartan_eq : cartanMatrix K.{u} e.{a} = C := by
  ext i j
  change (Module.finrank K.{u} (corner i j : Alg.{a} →ₗ[K.{u}] Alg.{a}).range : ℚ) = C i j
  rw [corner_rank]
  fin_cases i <;> fin_cases j <;> norm_num [C] <;> congr 1 <;> decide

theorem dimension_eq : Module.finrank K.{u} Alg.{a} = 13 := by
  rw [(coord : Alg.{a} ≃ₗ[K.{u}] (Sum Vert Edge → K.{u})).finrank_eq, Module.finrank_pi_fintype]
  simp

theorem inverse_left : D * C = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, C, D] <;> decide

theorem inverse_entries : entrySum D = 18 := by
  norm_num [entrySum, Fin.sum_univ_three, D]
  split
  · rename_i h
    exact False.elim ((by decide : (2 : Fin 3) ≠ 0) h)
  · rename_i h
    norm_num [h]

def liftMatrix : Matrix Vert Vert ℚ ≃ₐ[ℚ] Matrix V.{v} V.{v} ℚ :=
  Matrix.reindexAlgEquiv ℚ ℚ (Equiv.ulift : V.{v} ≃ Vert).symm

theorem cartan_lifted : cartanMatrix K.{u} (fun i : V.{v} => e.{a} i.down) = liftMatrix C := by
  funext i j
  exact congrFun (congrFun cartan_eq i.down) j.down

theorem lift_inverse_left : liftMatrix.{v} D * liftMatrix.{v} C = 1 := by
  rw [← map_mul, inverse_left, map_one]

theorem lift_inverse_entries : entrySum (liftMatrix.{v} D) = 18 := by
  calc
    entrySum (liftMatrix.{v} D) = ∑ i : V.{v}, ∑ j : Vert, D i.down j := by
      change (∑ i : V.{v}, ∑ j : V.{v}, D i.down j.down) = _
      exact Finset.sum_congr rfl fun i _ =>
        Equiv.sum_comp (Equiv.ulift : V.{v} ≃ Vert) (D i.down)
    _ = entrySum D := Equiv.sum_comp (Equiv.ulift : V.{v} ≃ Vert) (fun i => ∑ j, D i j)
    _ = 18 := inverse_entries

open CategoryTheory

theorem transported_index_ne {I J : Type*} {B : J → Type*}
    (f : I → J) (hf : Function.Injective f) {s t : Σ i : I, B (f i)} {j : J}
    (hs : f s.1 = j) (ht : f t.1 = j) (hne : s ≠ t) :
    (hs ▸ s.2 : B j) ≠ (ht ▸ t.2 : B j) := by
  intro he
  have h := hf (hs.trans ht.symm)
  rcases s with ⟨i, x⟩
  rcases t with ⟨l, y⟩
  dsimp at h
  subst l
  cases hs
  exact hne (congrArg (fun z => Sigma.mk i z) he)

theorem apply_transported_index {J X : Type*} {B : J → Type*}
    (g : ∀ j, B j → X) {i j : J} (h : i = j) (x : B i) :
    g i x = g j (h ▸ x) := by
  cases h
  rfl

set_option maxHeartbeats 650000 in
theorem projectiveCover (k : ℕ) (M : ModuleCat.{a} Alg.{a})
    (hs : ∀ i : Vert, k + 1 ≤ i.val → ∀ x : M, e.{a} i • x = 0) :
    ∃ (P : ModuleCat.{a} Alg.{a}) (f : P →ₗ[Alg.{a}] M), Projective P ∧ Function.Surjective f ∧
      ∀ i : Vert, k ≤ i.val → ∀ x : f.ker, e.{a} i • x = 0 := by
  classical
  letI : Module ℚ M := Module.compHom M (algebraMap ℚ Alg.{a})
  have scalar (r : ℚ) (x : M) : (algebraMap ℚ Alg.{a}) r • x = r • x := rfl
  let act (i : Vert) : M →ₗ[ℚ] M :=
    { toFun := fun x => e.{a} i • x
      map_add' := smul_add (e.{a} i)
      map_smul' := fun r x => by
        change e.{a} i • (r • x) = r • (e.{a} i • x)
        rw [← scalar, ← scalar, ← mul_smul, ← mul_smul, Algebra.commutes] }
  let B (i : Vert) := Module.Free.chooseBasis ℚ (act i).range
  let I := {i : Vert // i.val < k + 1}
  let T := Σ i : I, Module.Free.ChooseBasisIndex ℚ (act i.val).range
  let vi (t : T) : Vert := t.1.val
  let y (t : T) : M := (B (vi t) t.2 : M)
  let F := T →₀ Alg.{a}
  have single_same (t : T) (c : Alg.{a}) : (Finsupp.single t c : F) t = c :=
    Finsupp.single_eq_same
  have single_other (s t : T) (c : Alg.{a}) (h : s ≠ t) :
      (Finsupp.single s c : F) t = 0 := Finsupp.single_eq_of_ne' h
  let right (i : Vert) : Alg.{a} →ₗ[Alg.{a}] Alg.{a} :=
    { toFun := fun a => a * e.{a} i
      map_add' := fun a b => add_mul a b (e.{a} i)
      map_smul' := fun a b => mul_assoc a b (e.{a} i) }
  let proj : F →ₗ[Alg.{a}] F :=
    Finsupp.lsum ℕ fun t => (Finsupp.lsingle t).comp (right (vi t))
  have proj_single (t : T) (a : Alg.{a}) :
      proj (Finsupp.single t a) = Finsupp.single t (a * e.{a} (vi t)) :=
    Finsupp.lsum_single ℕ _ _ _
  have proj_apply (p : F) (t : T) : proj p t = p t * e.{a} (vi t) := by
    induction p using Finsupp.induction_linear with
    | zero =>
      rw [map_zero]
      change (0 : Alg.{a}) = (0 : Alg.{a}) * e.{a} (vi t)
      rw [zero_mul]
    | add p q hp hq =>
      rw [map_add, Finsupp.add_apply, hp, hq, Finsupp.add_apply, add_mul]
    | single s a =>
      rw [proj_single]
      by_cases h : s = t
      · subst s
        rw [single_same, single_same]
      · rw [single_other _ _ _ h, single_other _ _ _ h, zero_mul]
  let P := ModuleCat.of Alg.{a} proj.range
  have split : proj.rangeRestrict.comp proj.range.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    obtain ⟨p, hp⟩ := x.property
    apply Subtype.ext
    apply Finsupp.ext
    intro t
    change proj (x : F) t = (x : F) t
    rw [← hp, proj_apply, proj_apply, mul_assoc, e_mul_e, if_pos rfl]
  letI : Module.Projective Alg.{a} proj.range :=
    Module.Projective.of_split proj.range.subtype proj.rangeRestrict split
  have pP : Projective P := by
    exact (IsProjective.iff_projective proj.range).mp inferInstance
  let total : F →ₗ[Alg.{a}] M :=
    Finsupp.lsum ℕ fun t => LinearMap.toSpanSingleton Alg.{a} M (y t)
  have total_single (t : T) (a : Alg.{a}) :
      total (Finsupp.single t a) = a • y t := Finsupp.lsum_single ℕ _ _ _
  let f : P →ₗ[Alg.{a}] M := total.comp proj.range.subtype
  have efixed (i : Vert) (z : (act i).range) : e.{a} i • (z : M) = (z : M) := by
    obtain ⟨x, hx⟩ := z.property
    change e.{a} i • x = (z : M) at hx
    rw [← hx, ← mul_smul, e_mul_e, if_pos rfl]
  have lift_basis (t : T) : y t ∈ f.range := by
    refine ⟨proj.rangeRestrict (Finsupp.single t 1), ?_⟩
    change total (proj (Finsupp.single t 1)) = y t
    rw [proj_single, one_mul, total_single]
    exact efixed (vi t) _
  have lift_vertex (i : Vert) (x : M) : e.{a} i • x ∈ f.range := by
    by_cases hi : i.val < k + 1
    · let j : I := ⟨i, hi⟩
      let z : (act i).range := ⟨e.{a} i • x, x, rfl⟩
      have hz := congrArg Subtype.val ((B i).linearCombination_repr z)
      change ((Finsupp.sum ((B i).repr z) (fun t c => c • B i t) : (act i).range) : M) =
        e.{a} i • x at hz
      rw [← hz]
      change (act i).range.subtype _ ∈ f.range
      rw [Finsupp.sum, map_sum]
      apply Submodule.sum_mem
      intro t ht
      change ((B i).repr z t) • y ⟨j, t⟩ ∈ f.range
      rw [← scalar]
      exact f.range.smul_mem _ (lift_basis ⟨j, t⟩)
    · rw [hs i (by omega) x]
      exact f.range.zero_mem
  have surj : Function.Surjective f := by
    intro x
    have hsum : (∑ i, e.{a} i • x) = x := by
      rw [← Finset.sum_smul, sum_e, one_smul]
    have hx : x ∈ f.range := by
      rw [← hsum]
      exact Submodule.sum_mem _ (fun i _ => lift_vertex i x)
    exact hx
  refine ⟨P, f, pP, surj, ?_⟩
  intro i hi x
  have hfx : f (x : P) = 0 := x.property
  obtain ⟨p, hp⟩ := (x : P).property
  change proj p = ((x : P) : F) at hp
  change total ((x : P) : F) = 0 at hfx
  rw [← hp] at hfx
  have hvi (t : T) : (vi t).val ≤ i.val := by
    have ht := t.1.property
    change (vi t).val < k + 1 at ht
    omega
  let move (t : T) (ht : vi t = i) : Module.Free.ChooseBasisIndex ℚ (act i).range :=
    ht ▸ t.2
  let extract (t : T) (ht : vi t = i) (z : (act i).range) : ℚ :=
    (B i).repr z (move t ht)
  have coefficient (t : T) (ht : vi t = i) (w : F) :
      extract t ht ((act i).rangeRestrict (total (proj w))) = (w t).fst i := by
    induction w using Finsupp.induction_linear with
    | zero =>
      simp only [map_zero, extract, Finsupp.zero_apply] <;> rfl
    | add a b ha hb =>
      simp only [map_add]
      change _ = (a t).fst i + (b t).fst i
      have hsum (u v : (act i).range) :
          extract t ht (u + v) = extract t ht u + extract t ht v := by
        simp [extract]
      rw [hsum, ha, hb]
    | single s a =>
      rw [proj_single, total_single]
      have hzero (z : M) (hz : e.{a} i • z = 0) : (act i).rangeRestrict z = 0 :=
        Subtype.ext hz
      have ha : e.{a} i • ((a * e.{a} (vi s)) • y s) =
          (if i = vi s then a.fst i • e.{a} i else 0) • y s := by
        rw [← mul_smul, ← mul_assoc, upper_corner i (vi s) a (hvi s)]
      by_cases hs' : vi s = i
      · have hb : (act i).rangeRestrict ((a * e.{a} (vi s)) • y s) =
            a.fst i • B i (move s hs') := by
          apply Subtype.ext
          change e.{a} i • ((a * e.{a} (vi s)) • y s) = _
          rw [ha, if_pos hs'.symm]
          have he : e.{a} i • y s = y s := hs' ▸ efixed (vi s) _
          have hy : y s = (B i (move s hs') : M) :=
            apply_transported_index (fun j z => (B j z : M)) hs' s.2
          rw [Algebra.smul_def, mul_smul, he, scalar, hy]
          rfl
        rw [hb]
        by_cases hst : s = t
        · subst s
          rw [single_same]
          simp [extract, Module.Basis.repr_self]
        · have hne : move s hs' ≠ move t ht :=
            transported_index_ne (B := fun j => Module.Free.ChooseBasisIndex ℚ (act j).range)
              (fun j : I => j.val) Subtype.val_injective (s := s) (t := t) hs' ht hst
          rw [single_other _ _ _ hst]
          simp [extract, Module.Basis.repr_self, Finsupp.single_eq_of_ne' hne]
      · rw [if_neg (Ne.symm hs'), zero_smul] at ha
        rw [hzero _ ha]
        have hst : s ≠ t := fun h => hs' (h ▸ ht)
        rw [single_other _ _ _ hst]
        simp [extract]
  apply Subtype.ext
  change e.{a} i • (x : P) = 0
  apply Subtype.ext
  change e.{a} i • ((x : P) : F) = 0
  rw [← hp]
  apply Finsupp.ext
  intro t
  change e.{a} i * proj p t = 0
  rw [proj_apply, ← mul_assoc, upper_corner i (vi t) (p t) (hvi t)]
  by_cases ht : i = vi t
  · have hc := coefficient t ht.symm p
    rw [hfx] at hc
    have hd : (p t).fst i = 0 := by simpa [extract] using hc.symm
    rw [if_pos ht, hd, zero_smul]
  · simp [ht]

theorem shortExactLinear {P M : ModuleCat.{a} Alg.{a}} (f : P →ₗ[Alg.{a}] M)
    (surj : Function.Surjective f) :
    ∃ S : ShortComplex (ModuleCat.{a} Alg.{a}), S.X₁ = ModuleCat.of Alg.{a} f.ker ∧
      S.X₂ = P ∧ S.X₃ = M ∧ S.ShortExact := by
  let S := ShortComplex.mk (ModuleCat.ofHom f.ker.subtype) (ModuleCat.ofHom f) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact x.property)
  refine ⟨S, rfl, rfl, rfl, ShortComplex.ShortExact.mk' ?_ ?_ ?_⟩
  · apply (ShortComplex.moduleCat_exact_iff S).mpr
    intro x hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · exact (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
  · exact (ModuleCat.epi_iff_surjective _).mpr surj

theorem projectiveDimension (k : ℕ) (M : ModuleCat.{a} Alg.{a})
    (hs : ∀ i : Vert, k ≤ i.val → ∀ x : M, e.{a} i • x = 0) :
    HasProjectiveDimensionLE M k := by
  induction k generalizing M with
  | zero =>
    apply (projective_iff_hasProjectiveDimensionLE_zero M).mp
    have hz (x : M) : x = 0 := by
      calc
        x = (∑ i, e.{a} i) • x := by rw [sum_e, one_smul]
        _ = 0 := by
          rw [Finset.sum_smul]
          exact Finset.sum_eq_zero (fun i _ => hs i (Nat.zero_le _) x)
    have h : (0 : Alg.{a} →ₗ[Alg.{a}] M).comp (0 : M →ₗ[Alg.{a}] Alg.{a}) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact (hz x).symm
    exact (IsProjective.iff_projective M).mp (Module.Projective.of_split _ _ h)
  | succ k ih =>
    obtain ⟨P, f, hp, surj, hk⟩ := projectiveCover k M hs
    obtain ⟨S, h₁, h₂, h₃, hex⟩ := shortExactLinear f surj
    have dimK : HasProjectiveDimensionLE S.X₁ k := h₁ ▸ ih (ModuleCat.of Alg.{a} f.ker) hk
    have dimP : HasProjectiveDimensionLE S.X₂ 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp (h₂ ▸ hp)
    have dimP' : HasProjectiveDimensionLT S.X₂ (k + 1 + 1) := by
      change HasProjectiveDimensionLT S.X₂ 1 at dimP
      rw [hasProjectiveDimensionLT_iff] at dimP ⊢
      intro i hi Y x
      exact dimP i (by omega) x
    exact h₃ ▸ hex.hasProjectiveDimensionLT_X₃ (k + 1) dimK dimP'

theorem globalDimension : ∃ d : ℕ, ∀ M : ModuleCat.{a} Alg.{a}, HasProjectiveDimensionLE M d :=
  ⟨3, fun M => projectiveDimension 3 M (fun i hi => (Nat.not_le_of_lt i.isLt hi).elim)⟩

end

end OMA.MagnitudeCounterexample

open OMA.S_mo_342872 OMA.MagnitudeCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342872.main) := by
  intro h
  obtain ⟨E, hCE, _, hbound⟩ := @h K fieldK V quiver inferInstance inferInstance finiteArrow
    Alg inferInstance algebraAlg finiteAlg φ presentation globalDimension
  have hc : cartanMatrix K (fun i : V => φ (vertexGenerator K i)) = liftMatrix C := by
    simpa only [φ_vertex] using cartan_lifted
  change cartanMatrix K (fun i : V => φ (vertexGenerator K i)) * E = 1 at hCE
  rw [hc] at hCE
  have he : E = liftMatrix D := calc
    E = 1 * E := (one_mul E).symm
    _ = (liftMatrix D * liftMatrix C) * E := by rw [lift_inverse_left]
    _ = liftMatrix D := by rw [mul_assoc, hCE, mul_one]
  rw [he, lift_inverse_entries, dimension_eq] at hbound
  norm_num at hbound
