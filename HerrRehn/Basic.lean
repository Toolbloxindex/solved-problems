module

public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic

@[expose] public section

namespace HerrRehn

open scoped BigOperators Matrix

section Definitions

variable {n : ℕ}

/-- Left permutation action on coordinate vectors `(g · v)_i = v_{g⁻¹ i}`.
With this convention, `permAct g (Pi.single a 1) = Pi.single (g a) 1`. -/
def permAct {R : Type*} (g : Equiv.Perm (Fin n)) (v : Fin n → R) : Fin n → R :=
  fun i => v (g⁻¹ i)

/-- Permutation matrix associated to `g : Equiv.Perm (Fin n)` with `(permMat R g) i j = [g j = i]`. -/
def permMat (R : Type*) [Zero R] [One R] (g : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if g j = i then 1 else 0

/-- Embed an integer vector into `Fin n → ℝ`. -/
def intCastVec (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

/-- Embed a rational vector into `Fin n → ℝ`. -/
def ratCastVec (q : Fin n → ℚ) : Fin n → ℝ := fun i => (q i : ℝ)

/-- Embed an integer vector into `Fin n → ℚ`. -/
def intCastRat (z : Fin n → ℤ) : Fin n → ℚ := fun i => (z i : ℚ)

/-- The all-ones integer vector. -/
def onesInt (n : ℕ) : Fin n → ℤ := fun _ => 1

/-- The all-ones real vector. -/
def onesReal (n : ℕ) : Fin n → ℝ := fun _ => 1

/-- The all-ones rational vector. -/
def onesRat (n : ℕ) : Fin n → ℚ := fun _ => 1

/-- Standard coordinate basis vector in `ℤ^n`. -/
def stdBasisInt (a : Fin n) : Fin n → ℤ := Pi.single a 1

/-- Standard coordinate basis vector in `ℝ^n`. -/
def stdBasisReal (a : Fin n) : Fin n → ℝ := Pi.single a 1

/-- Standard coordinate basis vector in `ℚ^n`. -/
def stdBasisRat (a : Fin n) : Fin n → ℚ := Pi.single a 1

/-- Standard Euclidean inner product on `Fin n → ℝ`. -/
def dot (u v : Fin n → ℝ) : ℝ := ∑ i : Fin n, u i * v i

/-- Standard inner product on `Fin n → ℚ`. -/
def dotQ (u v : Fin n → ℚ) : ℚ := ∑ i : Fin n, u i * v i

/-- Squared Euclidean norm on `Fin n → ℝ`. -/
def normSq (u : Fin n → ℝ) : ℝ := dot u u

/-- The layer-one integer hyperplane `L = {u ∈ ℤ^n : ∑ u_i = 1}`. -/
def layerOne (n : ℕ) : Set (Fin n → ℤ) := {u | ∑ i : Fin n, u i = 1}

/-- The real sum-zero hyperplane `1^⊥ ⊆ ℝ^n`. -/
def sumZeroSubspace (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {v | ∑ i : Fin n, v i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by
    change ∑ _ : Fin n, (0 : ℝ) = 0
    simp
  smul_mem' c {x} hx := by
    change ∑ i, c * x i = 0
    rw [← Finset.mul_sum, hx, mul_zero]

/-- The rational sum-zero hyperplane `1^⊥ ⊆ ℚ^n`. -/
def sumZeroSubspaceQ (n : ℕ) : Submodule ℚ (Fin n → ℚ) where
  carrier := {v | ∑ i : Fin n, v i = 0}
  add_mem' {a b} ha hb := by
    change ∑ i, (a i + b i) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by
    change ∑ _ : Fin n, (0 : ℚ) = 0
    simp
  smul_mem' c {x} hx := by
    change ∑ i, c * x i = 0
    rw [← Finset.mul_sum, hx, mul_zero]

/-- Orbit of an integer vector under `G ≤ S_n`. -/
def orbitInt (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) : Set (Fin n → ℤ) :=
  {v | ∃ g ∈ G, permAct g u = v}

/-- Orbit of a real vector under `G ≤ S_n`. -/
def orbitVec (G : Subgroup (Equiv.Perm (Fin n))) (v : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {w | ∃ g ∈ G, permAct g v = w}

/-- Real embedding of the integer orbit `G · u`. -/
def orbitReal (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) : Set (Fin n → ℝ) :=
  intCastVec '' orbitInt G u

/-- An integral vector `u ∈ ℤ^n` is a `G`-core point if `conv(G · u) ∩ ℤ^n ⊆ G · u`. -/
def IsCorePoint (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) : Prop :=
  ∀ y : Fin n → ℤ, intCastVec y ∈ convexHull ℝ (orbitReal G u) → y ∈ orbitInt G u

/-- Equivalence relation of integer vectors modulo `ℤ · 1`. -/
def modOnesRel (u v : Fin n → ℤ) : Prop := ∃ t : ℤ, u = v + t • onesInt n

/-- Setoid on `ℤ^n` modulo `ℤ · 1`. -/
def modOnesSetoid (n : ℕ) : Setoid (Fin n → ℤ) where
  r := modOnesRel
  iseqv :=
    { refl := fun u => ⟨0, by simp⟩
      symm := fun {u v} ⟨t, ht⟩ => ⟨-t, by
        ext i
        have := congrFun ht i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith⟩
      trans := fun {u v w} ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₁ + t₂, by
        ext i
        have h1 := congrFun h₁ i
        have h2 := congrFun h₂ i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
        linarith⟩ }

/-- There are finitely many `G`-core points in `ℤ^n` modulo `ℤ · 1`. -/
def FiniteCorePointsModOnes (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  Set.Finite (Quotient.mk (modOnesSetoid n) '' {u : Fin n → ℤ | IsCorePoint G u})

/-- `G ≤ S_n` acts transitively on `Fin n`. -/
def IsTransitive (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ x y : Fin n, ∃ g ∈ G, g x = y

/-- `G ≤ S_n` is 2-homogeneous: transitive on unordered pairs of distinct coordinates. -/
def IsTwoHomogeneous (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → c ≠ d →
    ∃ g ∈ G, ({g a, g b} : Finset (Fin n)) = {c, d}

/-- `r` is a `G`-invariant equivalence relation on `Fin n`. -/
def IsGInvariantEquiv (G : Subgroup (Equiv.Perm (Fin n))) (r : Fin n → Fin n → Prop) : Prop :=
  Equivalence r ∧ ∀ g ∈ G, ∀ x y : Fin n, r x y → r (g x) (g y)

/-- `G ≤ S_n` is primitive: transitive and preserving only trivial equivalence relations. -/
def IsPrimitive (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  IsTransitive G ∧ ∀ r : Fin n → Fin n → Prop,
    IsGInvariantEquiv G r → (∀ x y, r x y ↔ x = y) ∨ (∀ x y, r x y)

/-- A real subspace `V ⊆ ℝ^n` is `G`-invariant. -/
def IsInvariantSubspace (G : Subgroup (Equiv.Perm (Fin n))) (V : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ g ∈ G, ∀ v ∈ V, permAct g v ∈ V

/-- A real subspace `V ⊆ ℝ^n` is rational if it is the real span of a `ℚ`-subspace of `ℚ^n`. -/
def IsRationalSubspace (V : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ VQ : Submodule ℚ (Fin n → ℚ),
    V = Submodule.span ℝ (ratCastVec '' (VQ : Set (Fin n → ℚ)))

/-- `1^⊥` is `ℝ`-irreducible under `G`. -/
def IsIrreducibleOnSumZero (G : Subgroup (Equiv.Perm (Fin n))) : Prop :=
  ∀ V : Submodule ℝ (Fin n → ℝ),
    V ≤ sumZeroSubspace n → IsInvariantSubspace G V → V = ⊥ ∨ V = sumZeroSubspace n

end Definitions

section BasicLemmas

variable {n : ℕ}

@[simp] theorem permAct_one {R : Type*} (v : Fin n → R) : permAct 1 v = v := by
  ext i; simp [permAct]

theorem permAct_mul {R : Type*} (g h : Equiv.Perm (Fin n)) (v : Fin n → R) :
    permAct (g * h) v = permAct g (permAct h v) := by
  ext i; simp [permAct]

theorem permAct_add {R : Type*} [Add R] (g : Equiv.Perm (Fin n)) (u v : Fin n → R) :
    permAct g (u + v) = permAct g u + permAct g v := by
  ext i; rfl

theorem permAct_sub {R : Type*} [Sub R] (g : Equiv.Perm (Fin n)) (u v : Fin n → R) :
    permAct g (u - v) = permAct g u - permAct g v := by
  ext i; rfl

theorem permAct_neg {R : Type*} [Neg R] (g : Equiv.Perm (Fin n)) (v : Fin n → R) :
    permAct g (-v) = -permAct g v := by
  ext i; rfl

theorem permAct_smul {α R : Type*} [SMul α R] (g : Equiv.Perm (Fin n)) (c : α) (v : Fin n → R) :
    permAct g (c • v) = c • permAct g v := by
  ext i; rfl

theorem permAct_zero {R : Type*} [Zero R] (g : Equiv.Perm (Fin n)) :
    permAct g (0 : Fin n → R) = 0 := by
  ext i; rfl

theorem permAct_sum {ι R : Type*} [AddCommMonoid R] (g : Equiv.Perm (Fin n))
    (s : Finset ι) (f : ι → Fin n → R) :
    permAct g (∑ k ∈ s, f k) = ∑ k ∈ s, permAct g (f k) := by
  ext i; simp [permAct]

theorem permAct_stdBasis {R : Type*} [Zero R] [One R] (g : Equiv.Perm (Fin n)) (a : Fin n) :
    permAct g (Pi.single a (1 : R)) = Pi.single (g a) (1 : R) := by
  ext i
  by_cases h : i = g a
  · subst h; simp [permAct]
  · have h' : g.symm i ≠ a := fun hc => h (by simpa using congrArg g hc)
    simp [permAct, Equiv.Perm.inv_def, h, h']

theorem permAct_stdBasisInt (g : Equiv.Perm (Fin n)) (a : Fin n) :
    permAct g (stdBasisInt a) = stdBasisInt (g a) :=
  permAct_stdBasis g a

theorem permAct_stdBasisReal (g : Equiv.Perm (Fin n)) (a : Fin n) :
    permAct g (stdBasisReal a) = stdBasisReal (g a) :=
  permAct_stdBasis g a

theorem permAct_onesInt (g : Equiv.Perm (Fin n)) : permAct g (onesInt n) = onesInt n := by
  ext i; rfl

theorem permAct_onesReal (g : Equiv.Perm (Fin n)) : permAct g (onesReal n) = onesReal n := by
  ext i; rfl

theorem permAct_onesRat (g : Equiv.Perm (Fin n)) : permAct g (onesRat n) = onesRat n := by
  ext i; rfl

theorem permAct_intCastVec (g : Equiv.Perm (Fin n)) (z : Fin n → ℤ) :
    intCastVec (permAct g z) = permAct g (intCastVec z) := rfl

theorem permAct_ratCastVec (g : Equiv.Perm (Fin n)) (q : Fin n → ℚ) :
    ratCastVec (permAct g q) = permAct g (ratCastVec q) := rfl

theorem permAct_intCastRat (g : Equiv.Perm (Fin n)) (z : Fin n → ℤ) :
    intCastRat (permAct g z) = permAct g (intCastRat z) := rfl

theorem intCastVec_injective : Function.Injective (intCastVec (n := n)) := by
  intro a b h
  ext i
  have hi : (a i : ℝ) = (b i : ℝ) := congrFun h i
  exact_mod_cast hi

theorem ratCastVec_injective : Function.Injective (ratCastVec (n := n)) := by
  intro a b h
  ext i
  have hi : (a i : ℝ) = (b i : ℝ) := congrFun h i
  exact_mod_cast hi

theorem intCastVec_add (a b : Fin n → ℤ) :
    intCastVec (a + b) = intCastVec a + intCastVec b := by
  ext i; simp [intCastVec]

theorem intCastVec_sub (a b : Fin n → ℤ) :
    intCastVec (a - b) = intCastVec a - intCastVec b := by
  ext i; simp [intCastVec]

theorem intCastVec_smul_int (t : ℤ) (a : Fin n → ℤ) :
    intCastVec (t • a) = (t : ℝ) • intCastVec a := by
  ext i; simp [intCastVec]

theorem intCastVec_smul_nat (m : ℕ) (a : Fin n → ℤ) :
    intCastVec (m • a) = (m : ℝ) • intCastVec a := by
  ext i; simp [intCastVec]

theorem intCastVec_stdBasisInt (a : Fin n) :
    intCastVec (stdBasisInt a) = stdBasisReal a := by
  ext i
  by_cases h : i = a
  · subst h; simp [intCastVec, stdBasisInt, stdBasisReal]
  · simp [intCastVec, stdBasisInt, stdBasisReal, h]

theorem intCastVec_onesInt : intCastVec (onesInt n) = onesReal n := by
  ext i; simp [intCastVec, onesInt, onesReal]

theorem ratCastVec_intCastRat (z : Fin n → ℤ) :
    ratCastVec (intCastRat z) = intCastVec z := by
  ext i; simp [ratCastVec, intCastRat, intCastVec]

theorem ratCastVec_add (a b : Fin n → ℚ) :
    ratCastVec (a + b) = ratCastVec a + ratCastVec b := by
  ext i; simp [ratCastVec]

theorem ratCastVec_sub (a b : Fin n → ℚ) :
    ratCastVec (a - b) = ratCastVec a - ratCastVec b := by
  ext i; simp [ratCastVec]

theorem ratCastVec_smul (c : ℚ) (a : Fin n → ℚ) :
    ratCastVec (c • a) = (c : ℝ) • ratCastVec a := by
  ext i; simp [ratCastVec]

theorem ratCastVec_zero : ratCastVec (0 : Fin n → ℚ) = 0 := by
  ext i; simp [ratCastVec]

theorem permMat_mulVec {R : Type*} [CommSemiring R] (g : Equiv.Perm (Fin n)) (v : Fin n → R) :
    (permMat R g).mulVec v = permAct g v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply, permAct]
  rw [Finset.sum_eq_single (g⁻¹ i)]
  · simp
  · intro j _ hj
    have hne : g j ≠ i := fun h => hj (by
      have := congrArg (fun x => (g⁻¹ : Equiv.Perm (Fin n)) x) h
      simpa using this)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem permMat_mul {R : Type*} [CommSemiring R] (g h : Equiv.Perm (Fin n)) :
    permMat R (g * h) = permMat R g * permMat R h := by
  ext i j
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (h j)]
  · by_cases hc : g (h j) = i <;> simp [Equiv.Perm.mul_apply, hc]
  · intro k _ hk
    have : h j ≠ k := Ne.symm hk
    simp [this]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem permMat_transpose {R : Type*} [CommSemiring R] (g : Equiv.Perm (Fin n)) :
    (permMat R g)ᵀ = permMat R g⁻¹ := by
  ext i j
  simp only [Matrix.transpose_apply, permMat, Matrix.of_apply, Equiv.Perm.inv_def]
  by_cases h : g i = j
  · have h' : g.symm j = i := by simpa using congrArg g.symm h.symm
    simp [h, h']
  · have h' : g.symm j ≠ i := fun hc => h (by simpa using congrArg g hc.symm)
    simp [h, h']

theorem sum_permAct {R : Type*} [AddCommMonoid R] (g : Equiv.Perm (Fin n)) (v : Fin n → R) :
    ∑ i : Fin n, permAct g v i = ∑ i : Fin n, v i := by
  simpa [permAct] using Equiv.sum_comp g⁻¹ v

theorem stdBasisInt_mem_layerOne (a : Fin n) : stdBasisInt a ∈ layerOne n := by
  simp [layerOne, stdBasisInt]

theorem orbitReal_eq_orbitVec (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) :
    orbitReal G u = orbitVec G (intCastVec u) := by
  ext x
  simp only [orbitReal, orbitInt, orbitVec, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨permAct g u, ⟨g, hg, rfl⟩, rfl⟩

theorem mem_orbitInt_self (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) :
    u ∈ orbitInt G u :=
  ⟨1, G.one_mem, permAct_one u⟩

theorem mem_orbitReal_self (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) :
    intCastVec u ∈ orbitReal G u :=
  ⟨u, mem_orbitInt_self G u, rfl⟩

theorem mem_orbitInt_of_mem {G : Subgroup (Equiv.Perm (Fin n))} {u : Fin n → ℤ} {g : Equiv.Perm (Fin n)}
    (hg : g ∈ G) : permAct g u ∈ orbitInt G u :=
  ⟨g, hg, rfl⟩

theorem permAct_mem_orbitInt {G : Subgroup (Equiv.Perm (Fin n))} {u v : Fin n → ℤ}
    {g : Equiv.Perm (Fin n)} (hg : g ∈ G) (hv : v ∈ orbitInt G u) :
    permAct g v ∈ orbitInt G u := by
  rcases hv with ⟨h, hh, rfl⟩
  exact ⟨g * h, G.mul_mem hg hh, (permAct_mul g h u).symm⟩

theorem dot_comm (u v : Fin n → ℝ) : dot u v = dot v u := by
  simp only [dot, mul_comm]

theorem dot_add_left (u v w : Fin n → ℝ) : dot (u + v) w = dot u w + dot v w := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot_add_right (u v w : Fin n → ℝ) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot_sub_left (u v w : Fin n → ℝ) : dot (u - v) w = dot u w - dot v w := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot_sub_right (u v w : Fin n → ℝ) : dot u (v - w) = dot u v - dot u w := by
  simp only [dot, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot_smul_left (c : ℝ) (u v : Fin n → ℝ) : dot (c • u) v = c * dot u v := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem dot_smul_right (c : ℝ) (u v : Fin n → ℝ) : dot u (c • v) = c * dot u v := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) (v : Fin n → ℝ) :
    dot (∑ k ∈ s, f k) v = ∑ k ∈ s, dot (f k) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

theorem dot_sum_right {ι : Type*} (s : Finset ι) (u : Fin n → ℝ) (f : ι → Fin n → ℝ) :
    dot u (∑ k ∈ s, f k) = ∑ k ∈ s, dot u (f k) := by
  rw [dot_comm, dot_sum_left]
  exact Finset.sum_congr rfl fun k _ => dot_comm _ _

theorem dot_permAct (g : Equiv.Perm (Fin n)) (u v : Fin n → ℝ) :
    dot (permAct g u) (permAct g v) = dot u v := by
  simpa [dot, permAct] using Equiv.sum_comp g⁻¹ (fun i => u i * v i)

theorem dot_permAct_left (g : Equiv.Perm (Fin n)) (u v : Fin n → ℝ) :
    dot (permAct g u) v = dot u (permAct g⁻¹ v) := by
  rw [← dot_permAct g⁻¹ (permAct g u) v, ← permAct_mul, inv_mul_cancel, permAct_one]

theorem dot_onesReal (u : Fin n → ℝ) : dot u (onesReal n) = ∑ i : Fin n, u i := by
  simp [dot, onesReal]

theorem normSq_nonneg (u : Fin n → ℝ) : 0 ≤ normSq u := by
  unfold normSq dot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

theorem normSq_eq_zero_iff (u : Fin n → ℝ) : normSq u = 0 ↔ u = 0 := by
  constructor
  · intro h
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ u j * u j :=
      fun j _ => mul_self_nonneg (u j)
    have hi : u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp [normSq, dot]

theorem normSq_pos_iff (u : Fin n → ℝ) : 0 < normSq u ↔ u ≠ 0 := by
  rw [lt_iff_le_and_ne]
  constructor
  · rintro ⟨_, hne⟩ hu
    exact hne ((normSq_eq_zero_iff u).mpr hu).symm
  · intro hne
    exact ⟨normSq_nonneg u, fun h => hne ((normSq_eq_zero_iff u).mp h.symm)⟩

theorem normSq_permAct (g : Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    normSq (permAct g u) = normSq u :=
  dot_permAct g u u

theorem normSq_sub (u v : Fin n → ℝ) :
    normSq (u - v) = normSq u - 2 * dot u v + normSq v := by
  unfold normSq
  rw [dot_sub_left, dot_sub_right, dot_sub_right, dot_comm v u]
  ring

theorem normSq_add (u v : Fin n → ℝ) :
    normSq (u + v) = normSq u + 2 * dot u v + normSq v := by
  unfold normSq
  rw [dot_add_left, dot_add_right, dot_add_right, dot_comm v u]
  ring

theorem normSq_smul (c : ℝ) (u : Fin n → ℝ) :
    normSq (c • u) = c ^ 2 * normSq u := by
  unfold normSq
  rw [dot_smul_left, dot_smul_right]
  ring

theorem dot_mulVec_transpose (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    dot (M.mulVec u) v = dot u (Mᵀ.mulVec v) := by
  simp only [dot, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  trans ∑ i : Fin n, ∑ j : Fin n, M i j * u j * v i
  · exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem dot_mulVec_symm {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = M) (u v : Fin n → ℝ) :
    dot (M.mulVec u) v = dot u (M.mulVec v) := by
  rw [dot_mulVec_transpose, hM]

/-- Variance identity for any affine combination `m = ∑ w_k v_k` with `∑ w_k = 1`. -/
theorem variance_convex_comb {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → Fin n → ℝ)
    (hw1 : ∑ k : ι, w k = 1) :
    let m := ∑ k : ι, w k • v k
    ∑ k : ι, w k * normSq (v k - m) = (∑ k : ι, w k * normSq (v k)) - normSq m := by
  intro m
  have h1 : ∀ k, w k * normSq (v k - m) =
      w k * normSq (v k) - 2 * (w k * dot (v k) m) + w k * normSq m := by
    intro k; rw [normSq_sub]; ring
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hw1,
    one_mul]
  have hdot : ∑ k : ι, w k * dot (v k) m = normSq m := by
    have : ∑ k : ι, w k * dot (v k) m = ∑ k : ι, dot (w k • v k) m :=
      Finset.sum_congr rfl fun k _ => (dot_smul_left _ _ _).symm
    rw [this, ← dot_sum_left]
    rfl
  rw [hdot]
  ring

/-- Strict convexity of `normSq`: if all `v_k` have squared norm `R` and their convex
combination `m` has `normSq m ≥ R`, then every `v_k` with `w_k > 0` equals `m`. -/
theorem strict_convexity_normSq {ι : Type*} [Fintype ι] (w : ι → ℝ) (v : ι → Fin n → ℝ)
    (R : ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k : ι, w k = 1)
    (hv : ∀ k, normSq (v k) = R) (hm : R ≤ normSq (∑ k : ι, w k • v k)) :
    ∀ k, 0 < w k → v k = ∑ j : ι, w j • v j := by
  set m := ∑ j : ι, w j • v j
  have hvar := variance_convex_comb w v hw1
  simp only at hvar
  have hsum_R : ∑ k : ι, w k * normSq (v k) = R := by
    simp_rw [hv]
    rw [← Finset.sum_mul, hw1, one_mul]
  rw [hsum_R] at hvar
  have hle : ∑ k : ι, w k * normSq (v k - m) ≤ 0 := by linarith
  have hnonneg : ∀ k ∈ (Finset.univ : Finset ι), 0 ≤ w k * normSq (v k - m) :=
    fun k _ => mul_nonneg (hw0 k) (normSq_nonneg _)
  have hge : 0 ≤ ∑ k : ι, w k * normSq (v k - m) := Finset.sum_nonneg hnonneg
  have hzero : ∑ k : ι, w k * normSq (v k - m) = 0 := le_antisymm hle hge
  intro k hk
  have hk0 : w k * normSq (v k - m) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero k (Finset.mem_univ k)
  have hns0 : normSq (v k - m) = 0 := (mul_eq_zero.mp hk0).resolve_left (ne_of_gt hk)
  exact sub_eq_zero.mp ((normSq_eq_zero_iff _).mp hns0)

/-- Convex hull of the `G`-orbit of `v ∈ ℝ^n` is the set of `G`-indexed convex combinations. -/
theorem mem_convexHull_orbitVec_iff (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    (v y : Fin n → ℝ) :
    y ∈ convexHull ℝ (orbitVec G v) ↔
      ∃ w : G → ℝ, (∀ g : G, 0 ≤ w g) ∧ (∑ g : G, w g = 1) ∧
        y = ∑ g : G, w g • permAct g.1 v := by
  classical
  have hrange : orbitVec G v = Set.range (fun g : G => permAct g.1 v) := by
    ext x
    simp [orbitVec]
  rw [hrange, convexHull_range_eq_exists_affineCombination]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨s, w, hw0, hw1, rfl⟩
    refine ⟨fun g => if g ∈ s then w g else 0, ?_, ?_, ?_⟩
    · intro g
      by_cases hg : g ∈ s
      · simp [hg, hw0 g hg]
      · simp [hg]
    · rw [Finset.sum_ite_mem, Finset.univ_inter]; exact hw1
    · rw [Finset.affineCombination_eq_linear_combination s (fun g : G => permAct g.1 v) w hw1]
      symm
      calc
        ∑ g : G, (if g ∈ s then w g else 0) • permAct g.1 v
            = ∑ g : G, if g ∈ s then w g • permAct g.1 v else 0 :=
              Finset.sum_congr rfl fun g _ => by by_cases hg : g ∈ s <;> simp [hg]
        _ = ∑ g ∈ s, w g • permAct g.1 v := by
              rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rintro ⟨w, hw0, hw1, rfl⟩
    refine ⟨Finset.univ, w, fun g _ => hw0 g, hw1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination Finset.univ _ w hw1]

/-- Convex hull of `orbitReal G u` is the set of `G`-indexed convex combinations of `g · u`. -/
theorem mem_convexHull_orbitReal_iff (G : Subgroup (Equiv.Perm (Fin n))) [Fintype G]
    (u : Fin n → ℤ) (y : Fin n → ℝ) :
    y ∈ convexHull ℝ (orbitReal G u) ↔
      ∃ w : G → ℝ, (∀ g : G, 0 ≤ w g) ∧ (∑ g : G, w g = 1) ∧
        y = ∑ g : G, w g • permAct g.1 (intCastVec u) := by
  rw [orbitReal_eq_orbitVec, mem_convexHull_orbitVec_iff]

/-- Every point of `conv(G · u)` has the same coordinate sum as `u`. -/
theorem sum_eq_of_mem_convexHull_orbitReal {G : Subgroup (Equiv.Perm (Fin n))} {u : Fin n → ℤ}
    {y : Fin n → ℝ} (hy : y ∈ convexHull ℝ (orbitReal G u)) :
    ∑ i : Fin n, y i = ∑ i : Fin n, (u i : ℝ) := by
  classical
  rcases (mem_convexHull_orbitReal_iff G u y).mp hy with ⟨w, _, hw1, rfl⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ g : G, ∑ i : Fin n, w g * permAct g.1 (intCastVec u) i =
      w g * ∑ i : Fin n, (u i : ℝ) := by
    intro g
    rw [← Finset.mul_sum, sum_permAct]
    rfl
  simp_rw [h1, ← Finset.sum_mul, hw1, one_mul]

/-- Every integral point of `conv(G · u)` for `u ∈ layerOne n` lies in `layerOne n`. -/
theorem mem_layerOne_of_mem_convexHull {G : Subgroup (Equiv.Perm (Fin n))} {u y : Fin n → ℤ}
    (hu : u ∈ layerOne n) (hy : intCastVec y ∈ convexHull ℝ (orbitReal G u)) :
    y ∈ layerOne n := by
  have hsum := sum_eq_of_mem_convexHull_orbitReal hy
  have hu' : (∑ i : Fin n, (u i : ℝ)) = 1 := by
    exact_mod_cast hu
  have hy' : (∑ i : Fin n, (y i : ℝ)) = 1 := by
    simpa [intCastVec] using hsum.trans hu'
  change ∑ i : Fin n, y i = 1
  exact_mod_cast hy'

/-- Every point in `conv(G · u)` has squared norm at most `normSq (intCastVec u)`. -/
theorem normSq_le_of_mem_convexHull_orbitVec {G : Subgroup (Equiv.Perm (Fin n))} {v y : Fin n → ℝ}
    (hy : y ∈ convexHull ℝ (orbitVec G v)) : normSq y ≤ normSq v := by
  classical
  rcases (mem_convexHull_orbitVec_iff G v y).mp hy with ⟨w, hw0, hw1, rfl⟩
  have hvar := variance_convex_comb w (fun g : G => permAct g.1 v) hw1
  simp only at hvar
  have hnonneg : 0 ≤ ∑ g : G, w g * normSq (permAct g.1 v - ∑ j : G, w j • permAct j.1 v) :=
    Finset.sum_nonneg fun g _ => mul_nonneg (hw0 g) (normSq_nonneg _)
  have hsum : ∑ g : G, w g * normSq (permAct g.1 v) = normSq v := by
    simp_rw [normSq_permAct]
    rw [← Finset.sum_mul, hw1, one_mul]
  linarith

/-- Equivalence between `IsCorePoint G u` and `conv(G · u) ∩ ℤ^n = G · u`. -/
theorem isCorePoint_iff_inter_eq (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) :
    IsCorePoint G u ↔ convexHull ℝ (orbitReal G u) ∩ Set.range intCastVec = orbitReal G u := by
  constructor
  · intro hcore
    apply Set.Subset.antisymm
    · rintro x ⟨hx, ⟨y, rfl⟩⟩
      exact ⟨y, hcore y hx, rfl⟩
    · intro x hx
      refine ⟨subset_convexHull ℝ _ hx, ?_⟩
      rcases hx with ⟨y, _, rfl⟩
      exact ⟨y, rfl⟩
  · intro heq y hy
    have hmem : intCastVec y ∈ orbitReal G u := by
      rw [← heq]
      exact ⟨hy, ⟨y, rfl⟩⟩
    rcases hmem with ⟨z, hz, hzy⟩
    rwa [← intCastVec_injective hzy]

/-- Translation by a `G`-fixed integer vector preserves being a `G`-core point. -/
theorem isCorePoint_translate_fixed {G : Subgroup (Equiv.Perm (Fin n))} {u w : Fin n → ℤ}
    (hw : ∀ g ∈ G, permAct g w = w) (hu : IsCorePoint G u) :
    IsCorePoint G (u + w) := by
  classical
  intro y hy
  rcases (mem_convexHull_orbitReal_iff G (u + w) (intCastVec y)).mp hy with ⟨c, hc0, hc1, hyc⟩
  have hy_sub : intCastVec (y - w) ∈ convexHull ℝ (orbitReal G u) := by
    rw [mem_convexHull_orbitReal_iff]
    refine ⟨c, hc0, hc1, ?_⟩
    rw [intCastVec_sub, hyc]
    have h1 : ∀ g : G, permAct g.1 (intCastVec (u + w)) =
        permAct g.1 (intCastVec u) + intCastVec w := by
      intro g
      rw [intCastVec_add, permAct_add]
      have hwg : permAct g.1 (intCastVec w) = intCastVec w := by
        rw [← permAct_intCastVec, hw g.1 g.2]
      rw [hwg]
    simp_rw [h1, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc1, one_smul]
    abel
  rcases hu (y - w) hy_sub with ⟨g, hg, hgu⟩
  refine ⟨g, hg, ?_⟩
  rw [permAct_add, hgu, hw g hg, sub_add_cancel]

/-- Core-point property is invariant under integer translations by `ℤ · 1`. -/
theorem isCorePoint_iff_add_ones (G : Subgroup (Equiv.Perm (Fin n))) (u : Fin n → ℤ) (t : ℤ) :
    IsCorePoint G u ↔ IsCorePoint G (u + t • onesInt n) := by
  constructor
  · intro hu
    exact isCorePoint_translate_fixed
      (fun g _ => by rw [permAct_smul, permAct_onesInt]) hu
  · intro hu
    have h := isCorePoint_translate_fixed
      (w := (-t) • onesInt n) (fun g _ => by rw [permAct_smul, permAct_onesInt]) hu
    convert h using 1
    ext i
    simp [onesInt]

/-- For `n ≥ 2`, distinct vectors in layer one represent distinct classes modulo `ℤ · 1`. -/
theorem layerOne_injective_modOnes (hn : 2 ≤ n) {u v : Fin n → ℤ}
    (hu : u ∈ layerOne n) (hv : v ∈ layerOne n) (hrel : modOnesRel u v) : u = v := by
  rcases hrel with ⟨t, rfl⟩
  have hsum : ∑ i : Fin n, (v + t • onesInt n) i = ∑ i : Fin n, v i + t * n := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, onesInt, mul_one,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  rw [hu, hv] at hsum
  have htn : t * (n : ℤ) = 0 := by linarith
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have ht0 : t = 0 := (mul_eq_zero.mp htn).resolve_right hn0
  simp [ht0]

/-- Infinitely many layer-one core points imply infinitely many core-point classes mod `ℤ · 1`. -/
theorem not_finiteCorePointsModOnes_of_infinite_layerOne {G : Subgroup (Equiv.Perm (Fin n))}
    (hn : 2 ≤ n) (hinf : Set.Infinite {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u}) :
    ¬ FiniteCorePointsModOnes G := by
  intro hfin
  have hsub : Quotient.mk (modOnesSetoid n) '' {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u} ⊆
      Quotient.mk (modOnesSetoid n) '' {u : Fin n → ℤ | IsCorePoint G u} :=
    Set.image_mono fun _ hu => hu.2
  have hfin_im : Set.Finite (Quotient.mk (modOnesSetoid n) ''
      {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u}) := hfin.subset hsub
  have hinj : Set.InjOn (Quotient.mk (modOnesSetoid n))
      {u : Fin n → ℤ | u ∈ layerOne n ∧ IsCorePoint G u} := by
    intro u hu v hv heq
    exact layerOne_injective_modOnes hn hu.1 hv.1 (Quotient.exact heq)
  exact hinf (hfin_im.of_finite_image hinj)

/-- Every bounded Euclidean ball contains only finitely many integer vectors. -/
theorem finite_int_normSq_le (R : ℝ) :
    {z : Fin n → ℤ | normSq (intCastVec z) ≤ R}.Finite := by
  let M : ℤ := ⌈max R 0⌉ + 1
  have hsub : {z : Fin n → ℤ | normSq (intCastVec z) ≤ R} ⊆
      Set.pi Set.univ (fun _ : Fin n => Set.Icc (-M) M) := by
    intro z hz i _
    have hsq : ((z i : ℝ) * (z i : ℝ)) ≤ normSq (intCastVec z) := by
      unfold normSq dot intCastVec
      exact Finset.single_le_sum (fun j _ => mul_self_nonneg (z j : ℝ)) (Finset.mem_univ i)
    have hzR : normSq (intCastVec z) ≤ R := hz
    have hle : ((z i : ℝ) ^ 2) ≤ max R 0 := by nlinarith [le_max_left R 0]
    have hM_ge : max R 0 ≤ (⌈max R 0⌉ : ℝ) := Int.le_ceil _
    have hM_real : (M : ℝ) = (⌈max R 0⌉ : ℝ) + 1 := by simp [M]
    have hM_pos : 1 ≤ (M : ℝ) := by
      have : (0 : ℝ) ≤ (⌈max R 0⌉ : ℝ) := le_trans (le_max_right R 0) hM_ge
      linarith
    have habs : |(z i : ℝ)| ≤ (M : ℝ) := by
      have hsqM : (z i : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_abs (z i : ℝ)]
    have h1 : -(M : ℝ) ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ (M : ℝ) := abs_le.mp habs
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  exact (Set.Finite.pi fun _ => Set.finite_Icc (-M) M).subset hsub

/-- Every nonempty subset of `ℤ^n` has an element of minimum Euclidean squared norm. -/
theorem exists_min_normSq_int {S : Set (Fin n → ℤ)} (hS : S.Nonempty) :
    ∃ z ∈ S, ∀ x ∈ S, normSq (intCastVec z) ≤ normSq (intCastVec x) := by
  rcases hS with ⟨z₀, hz₀⟩
  let B : Set (Fin n → ℤ) := S ∩ {x | normSq (intCastVec x) ≤ normSq (intCastVec z₀)}
  have hBfin : B.Finite := (finite_int_normSq_le (normSq (intCastVec z₀))).subset Set.inter_subset_right
  have hBne : hBfin.toFinset.Nonempty :=
    ⟨z₀, hBfin.mem_toFinset.mpr ⟨hz₀, le_rfl (a := normSq (intCastVec z₀))⟩⟩
  obtain ⟨z, hzB, hzmin⟩ := Finset.exists_min_image hBfin.toFinset (fun x => normSq (intCastVec x)) hBne
  have hzmem : z ∈ B := hBfin.mem_toFinset.mp hzB
  refine ⟨z, hzmem.1, fun x hx => ?_⟩
  by_cases hxle : normSq (intCastVec x) ≤ normSq (intCastVec z₀)
  · exact hzmin x (hBfin.mem_toFinset.mpr ⟨hx, hxle⟩)
  · exact le_trans hzmem.2 (le_of_not_ge hxle)

/-- Every nonempty subset of `(1/c) · ℤ^n` (`c > 0`) has an element of minimum squared norm. -/
theorem exists_min_normSq_scaled_int {c : ℕ} (hc : 0 < c) {S : Set (Fin n → ℝ)}
    (hS : S.Nonempty) (hscaled : ∀ p ∈ S, ∃ z : Fin n → ℤ, (c : ℝ) • p = intCastVec z) :
    ∃ p ∈ S, ∀ q ∈ S, normSq p ≤ normSq q := by
  let T : Set (Fin n → ℤ) := {z | ∃ p ∈ S, (c : ℝ) • p = intCastVec z}
  rcases hS with ⟨p₀, hp₀⟩
  rcases hscaled p₀ hp₀ with ⟨z₀, hz₀⟩
  obtain ⟨z, ⟨p, hpS, hpz⟩, hzmin⟩ := exists_min_normSq_int (S := T) ⟨z₀, p₀, hp₀, hz₀⟩
  refine ⟨p, hpS, fun q hqS => ?_⟩
  rcases hscaled q hqS with ⟨zq, hqz⟩
  have hle : normSq (intCastVec z) ≤ normSq (intCastVec zq) := hzmin zq ⟨q, hqS, hqz⟩
  rw [← hpz, ← hqz, normSq_smul, normSq_smul] at hle
  have hcpos : (0 : ℝ) < (c : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hc)
  exact le_of_mul_le_mul_left hle hcpos

/-- For `n ≥ 1` and a transitive group `G`, any `G`-fixed vector in `1^⊥` is zero. -/
theorem eq_zero_of_fixed_of_mem_sumZero {G : Subgroup (Equiv.Perm (Fin n))}
    (htrans : IsTransitive G) {v : Fin n → ℝ} (hv0 : v ∈ sumZeroSubspace n)
    (hfix : ∀ g ∈ G, permAct g v = v) : v = 0 := by
  by_cases hn : n = 0
  · subst hn; ext i; exact Fin.elim0 i
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let i₀ : Fin n := ⟨0, hpos⟩
    have hconst : ∀ i : Fin n, v i = v i₀ := by
      intro i
      rcases htrans i i₀ with ⟨g, hg, hgi⟩
      have := congrFun (hfix g hg) i₀
      simpa [permAct, ← hgi] using this
    have hsum : ∑ i : Fin n, v i = (n : ℝ) * v i₀ := by
      simp_rw [hconst]
      simp [Finset.sum_const, nsmul_eq_mul]
    have hvsum : ∑ i : Fin n, v i = 0 := hv0
    rw [hsum] at hvsum
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hvi0 : v i₀ = 0 := (mul_eq_zero.mp hvsum).resolve_left hn0
    ext i
    rw [hconst i, hvi0]
    rfl

end BasicLemmas

end HerrRehn
