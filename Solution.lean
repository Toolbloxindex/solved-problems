module

public import Mathlib

/-!
# Dense normal subgroups of directly indecomposable profinite groups

There is an infinite profinite group with a dense normal subgroup containing no nontrivial closed normal subgroup. Every open subgroup of the ambient group is directly indecomposable and has no nontrivial abelian normal subgroup.

Mathematical source: https://mathoverflow.net/questions/106312
-/

@[expose] public section

namespace OMA.S_mo_106312

universe u

/-- A group is directly indecomposable if each pair of complementary normal subgroups has a
trivial factor. -/
def DirectlyIndecomposable (G : Type*) [Group G] : Prop :=
  ∀ A B : Subgroup G, (A.Normal ∧ B.Normal ∧ IsCompl A B → A = ⊥ ∨ B = ⊥)

/-- The proposition from the audited LeftToSolve statement. -/
abbrev claim : Prop :=
    ∃ (G : ProfiniteGrp.{u}) (_ : Infinite G) (N : Subgroup G),
      Dense (N : Set G) ∧ N.Normal ∧
      (∀ K : Subgroup G, (K.Normal ∧ IsClosed (K : Set G) ∧ K ≤ N → K = ⊥)) ∧
      (∀ U : OpenSubgroup G,
        DirectlyIndecomposable U ∧
        (∀ A : Subgroup U, (A.Normal ∧ IsMulCommutative A → A = ⊥)))

end OMA.S_mo_106312

open scoped BigOperators
open Filter Set
namespace OMA.Mo106312

universe u v

-- The two vectors record the off-diagonal blocks of a unitriangular matrix.
structure Block (d : ℕ) where
  left : Fin d → ZMod 2
  right : Fin d → ZMod 2
  entry : Fin d → Fin d → ZMod 2

theorem Block.ext' {d : ℕ} {a b : Block d}
    (hl : a.left = b.left) (hr : a.right = b.right) (he : a.entry = b.entry) :
    a = b := by cases a; cases b; cases hl; cases hr; cases he; rfl

instance blockGroup (d : ℕ) : Group (Block d) where
  mul a b := ⟨a.left + b.left, a.right + b.right,
    fun i j => a.entry i j + b.entry i j + a.left i * b.right j⟩
  one := ⟨0, 0, 0⟩
  inv a := ⟨-a.left, -a.right, fun i j => -a.entry i j + a.left i * a.right j⟩
  mul_assoc a b c := by
    apply Block.ext'
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · funext i j
      change (a.entry i j + b.entry i j + a.left i * b.right j) + c.entry i j +
          (a.left i + b.left i) * c.right j =
        a.entry i j + (b.entry i j + c.entry i j + b.left i * c.right j) +
          a.left i * (b.right j + c.right j)
      ring
  one_mul a := by
    apply Block.ext'
    · exact zero_add _
    · exact zero_add _
    · funext i j
      change 0 + a.entry i j + 0 * a.right j = _
      simp
  mul_one a := by
    apply Block.ext'
    · exact add_zero _
    · exact add_zero _
    · funext i j
      change a.entry i j + 0 + a.left i * 0 = _
      simp
  inv_mul_cancel a := by
    apply Block.ext'
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · funext i j
      change -a.entry i j + a.left i * a.right j + a.entry i j +
        (-a.left i) * a.right j = 0
      ring

instance blockFinite (d : ℕ) : Finite (Block d) :=
  Finite.of_injective (fun a => (a.left, a.right, a.entry)) (by
    intro a b h
    exact Block.ext' (congrArg Prod.fst h) (congrArg (fun x => x.2.1) h)
      (congrArg (fun x => x.2.2) h))

structure Wreath (H : Type u) (L : Type v) where
  base : H → L
  head : H

theorem Wreath.ext' {H : Type u} {L : Type v} {a b : Wreath H L}
    (hb : a.base = b.base) (hh : a.head = b.head) :
    a = b := by cases a; cases b; cases hb; cases hh; rfl

instance wreathGroup (H : Type u) (L : Type v) [Group H] [Group L] :
    Group (Wreath H L) where
  mul a b := ⟨fun i => a.base i * b.base (a.head⁻¹ * i), a.head * b.head⟩
  one := ⟨1, 1⟩
  inv a := ⟨fun i => (a.base (a.head * i))⁻¹, a.head⁻¹⟩
  mul_assoc a b c := by
    apply Wreath.ext'
    · funext i
      change (a.base i * b.base (a.head⁻¹ * i)) * c.base ((a.head * b.head)⁻¹ * i) =
        a.base i * (b.base (a.head⁻¹ * i) * c.base (b.head⁻¹ * (a.head⁻¹ * i)))
      simp [mul_assoc]
    · exact mul_assoc _ _ _
  one_mul a := by
    apply Wreath.ext'
    · funext i
      change 1 * a.base ((1 : H)⁻¹ * i) = _
      simp
    · exact one_mul _
  mul_one a := by
    apply Wreath.ext'
    · funext i
      exact mul_one _
    · exact mul_one _
  inv_mul_cancel a := by
    apply Wreath.ext'
    · funext i
      change (a.base (a.head * i))⁻¹ * a.base (a.head⁻¹⁻¹ * i) = 1
      simp
    · exact inv_mul_cancel _

instance wreathFinite (H : Type u) (L : Type v) [Finite H] [Finite L] :
    Finite (Wreath H L) :=
  Finite.of_injective (fun a => (a.base, a.head)) (by
    intro a b h
    exact Wreath.ext' (congrArg Prod.fst h) (congrArg Prod.snd h))

structure FiniteGroup where
  carrier : Type u
  group : Group carrier
  finite : Finite carrier

-- Each finite group acts by left translation on the coordinates of the next base group.
noncomputable def stages : ℕ → FiniteGroup.{u}
  | 0 => ⟨PUnit, inferInstance, inferInstance⟩
  | n+1 =>
    let s := stages n
    letI := s.group
    letI := s.finite
    ⟨Wreath s.carrier (Block (2 ^ (n * Nat.card s.carrier) + 1)),
      inferInstance, inferInstance⟩

abbrev Stage (n : ℕ) := (stages.{u} n).carrier
noncomputable instance stageGroup (n : ℕ) : Group (Stage.{u} n) := (stages n).group
instance stageFinite (n : ℕ) : Finite (Stage.{u} n) := (stages n).finite
noncomputable instance stageDecidableEq (n : ℕ) : DecidableEq (Stage.{u} n) :=
  Classical.decEq _

noncomputable abbrev Dim (n : ℕ) := 2 ^ (n * Nat.card (Stage.{u} n)) + 1
abbrev Base (n : ℕ) := Stage.{u} n → Block (Dim.{u} n)

def projection (n : ℕ) : Stage.{u} (n+1) →* Stage.{u} n where
  toFun x := x.head
  map_mul' _ _ := rfl
  map_one' := rfl

-- The inverse limit carries the subspace topology from the product of the finite stages.
def coherent : Subgroup (∀ n, Stage.{u} n) where
  carrier := {x | ∀ n, projection n (x (n+1)) = x n}
  one_mem' n := map_one (projection n)
  mul_mem' {x y} hx hy n := by
    change projection n (x (n+1) * y (n+1)) = x n * y n
    rw [map_mul, hx n, hy n]
  inv_mem' {x} hx n := by
    change projection n (x (n+1))⁻¹ = (x n)⁻¹
    rw [map_inv, hx n]

abbrev Limit := ↥(coherent.{u})

def atLevel (n : ℕ) : Limit.{u} →* Stage.{u} n where
  toFun x := x.val n
  map_mul' _ _ := rfl
  map_one' := rfl

noncomputable def assembled (f : ∀ n, Base.{u} n) : ∀ n, Stage.{u} n
  | 0 => 1
  | n+1 => ⟨f n, assembled f n⟩

noncomputable def assemble (f : ∀ n, Base.{u} n) : Limit.{u} :=
  ⟨assembled f, fun _ => rfl⟩

instance stageTopology (n : ℕ) : TopologicalSpace (Stage.{u} n) := ⊥
instance stageDiscrete (n : ℕ) : DiscreteTopology (Stage.{u} n) := discreteTopology_bot _
instance stageCompact (n : ℕ) : CompactSpace (Stage.{u} n) := inferInstance
instance stageTopGroup (n : ℕ) : IsTopologicalGroup (Stage.{u} n) := inferInstance

theorem coherent_closed : IsClosed (coherent.{u} : Set (∀ n, Stage.{u} n)) := by
  have h : (coherent.{u} : Set (∀ n, Stage.{u} n)) =
      ⋂ n, {x : ∀ n, Stage.{u} n | projection n (x (n+1)) = x n} := by
    ext x
    simp [coherent]
  rw [h]
  exact isClosed_iInter fun n =>
    isClosed_eq ((continuous_of_discreteTopology : Continuous (projection n)).comp
      (continuous_apply (n+1))) (continuous_apply n)

instance limitCompact : CompactSpace Limit.{u} := isCompact_iff_compactSpace.mp coherent_closed.isCompact

theorem continuous_atLevel (n : ℕ) : Continuous (atLevel.{u} n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem eventually_agree {x : Limit.{u}} {f : ℕ → Limit.{u}}
    (h : ∀ k, ∀ n ≥ k, atLevel k (f n) = atLevel k x) :
    Tendsto f atTop (nhds x) := by
  apply tendsto_subtype_rng.2
  apply tendsto_pi_nhds.2
  exact fun k => tendsto_atTop_of_eventually_const (h k)

noncomputable def trunc (x : Limit.{u}) (m : ℕ) : Limit.{u} :=
  assemble fun n => if n < m then (atLevel (n+1) x).base else 1

theorem trunc_agrees (x : Limit.{u}) (m k : ℕ) (h : k ≤ m) :
    atLevel k (trunc x m) = atLevel k x := by
  induction k with
  | zero =>
    change (_ : PUnit.{u+1}) = _
    exact Subsingleton.elim _ _
  | succ k ih =>
    apply Wreath.ext'
    · change (if k < m then (atLevel (k+1) x).base else 1) = _
      rw [if_pos (by omega)]
    · exact (ih (by omega)).trans (x.property k).symm

theorem level_step (x : Limit.{u}) (n : ℕ) :
    (atLevel (n+1) x).head = atLevel n x := x.property n

theorem level_one_down (x : Limit.{u}) {k n : ℕ} (h : k ≤ n)
    (hx : atLevel n x = 1) : atLevel k x = 1 := by
  induction n, h using Nat.le_induction with
  | base => exact hx
  | succ n _ ih =>
    apply ih
    rw [← level_step x n, hx]
    rfl

theorem exists_level_ne {x : Limit.{u}} (hx : x ≠ 1) :
    ∃ k, ∀ n ≥ k, atLevel n x ≠ 1 := by
  classical
  by_contra! h
  apply hx
  apply Subtype.ext
  funext k
  obtain ⟨n, hn, hn'⟩ := h k
  exact level_one_down x hn hn'

noncomputable def insertBase (n : ℕ) (f : Base.{u} n) : Limit.{u} :=
  assemble fun k => if h : n = k then h ▸ f else 1

theorem insert_down (n : ℕ) (f : Base.{u} n) (k : ℕ) (h : k ≤ n) :
    atLevel k (insertBase n f) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    apply Wreath.ext'
    · change (if e : n = k then e ▸ f else 1) = 1
      rw [dif_neg (by omega)]
    · exact ih (by omega)

theorem insert_here (n : ℕ) (f : Base.{u} n) :
    atLevel (n+1) (insertBase n f) = ⟨f, 1⟩ := by
  apply Wreath.ext'
  · change (if e : n = n then e ▸ f else 1) = f
    simp
  · exact insert_down n f n le_rfl

theorem open_has_insert (U : OpenSubgroup Limit.{u}) :
    ∃ k, ∀ n ≥ k, ∀ f : Base.{u} n, insertBase n f ∈ U := by
  classical
  by_contra! h
  choose n hn f hf using h
  have ht : Tendsto (fun k => insertBase (n k) (f k)) atTop (nhds 1) :=
    eventually_agree fun k j hkj => by
      rw [insert_down _ _ _ (hkj.trans (hn j)), map_one]
  have he : ∀ᶠ k in atTop, insertBase (n k) (f k) ∈ U :=
    ht (U.isOpen.mem_nhds U.one_mem)
  obtain ⟨k, hk⟩ := he.exists
  exact hf k hk

-- Truncations have trivial base coordinates from stage m onward.
def tame (m : ℕ) : Set Limit.{u} :=
  {x | ∀ n ≥ m, (atLevel (n+1) x).base = 1}

theorem tame_closed (m : ℕ) : IsClosed (tame.{u} m) := by
  have he : tame.{u} m =
      ⋂ n : ℕ, ⋂ _ : m ≤ n, atLevel (n+1) ⁻¹' {x : Stage.{u} (n+1) | x.base = 1} := by
    ext x
    simp [tame]
  rw [he]
  exact isClosed_iInter fun n => isClosed_iInter fun _ =>
    (isClosed_discrete _).preimage (continuous_atLevel _)

theorem trunc_tame (x : Limit.{u}) (m : ℕ) : trunc x m ∈ tame m := by
  intro n hn
  change (if n < m then (atLevel (n+1) x).base else 1) = 1
  rw [if_neg (not_lt.mpr hn)]

theorem tame_inv {m : ℕ} {a : Limit.{u}} (h : a ∈ tame m) : a⁻¹ ∈ tame m := by
  intro n hn
  rw [map_inv]
  funext i
  change ((atLevel (n+1) a).base ((atLevel (n+1) a).head * i))⁻¹ = 1
  rw [h n hn]
  exact inv_one

def conjugates (m : ℕ) : Set Limit.{u} :=
  {x | ∃ g a : Limit.{u}, a ∈ tame m ∧ g * a * g⁻¹ = x}

-- Words of bounded length in conjugates of elements with a fixed cutoff form compact sets.
noncomputable def ball (m : ℕ) : ℕ → Set Limit.{u}
  | 0 => {1}
  | r+1 => {x | ∃ a b, a ∈ conjugates m ∧ b ∈ ball m r ∧ a*b = x}

theorem ball_compact (m r : ℕ) : IsCompact (ball.{u} m r) := by
  have hc : IsCompact (conjugates.{u} m) := by
    have he : conjugates.{u} m = (fun p : Limit.{u} × Limit.{u} => p.1 * p.2 * p.1⁻¹) ''
        (Set.univ ×ˢ tame m) := by
      ext x
      constructor
      · rintro ⟨g, a, ha, rfl⟩
        exact ⟨(g,a), ⟨Set.mem_univ _, ha⟩, rfl⟩
      · rintro ⟨⟨g,a⟩, ⟨_, ha⟩, rfl⟩
        exact ⟨g, a, ha, rfl⟩
    rw [he]
    exact (isCompact_univ.prod (tame_closed m).isCompact).image (by fun_prop)
  induction r with
  | zero => exact isCompact_singleton
  | succ r ih =>
    have he : ball.{u} m (r+1) =
        (fun p : Limit.{u} × Limit.{u} => p.1 * p.2) '' (conjugates m ×ˢ ball m r) := by
      ext x
      constructor
      · rintro ⟨a, b, ha, hb, rfl⟩
        exact ⟨(a,b), ⟨ha,hb⟩, rfl⟩
      · rintro ⟨⟨a,b⟩, ⟨ha,hb⟩, rfl⟩
        exact ⟨a,b,ha,hb,rfl⟩
    rw [he]
    exact (hc.prod ih).image (by fun_prop)

theorem ball_mono {m M r : ℕ} (hm : m ≤ M) :
    ball.{u} m r ⊆ ball M r := by
  induction r with
  | zero => exact Subset.rfl
  | succ r ih =>
    rintro x ⟨a, b, ⟨g, t, ht, rfl⟩, hb, rfl⟩
    exact ⟨g * t * g⁻¹, b, ⟨g, t, fun n hn => ht n (hm.trans hn), rfl⟩, ih hb, rfl⟩

theorem ball_mul {m r s : ℕ} {x y : Limit.{u}}
    (hx : x ∈ ball m r) (hy : y ∈ ball m s) : x * y ∈ ball m (r+s) := by
  induction r generalizing x with
  | zero =>
    have : x = 1 := hx
    simpa [this] using hy
  | succ r ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := hx
    rw [Nat.succ_add, mul_assoc]
    exact ⟨a, b*y, ha, ih hb, rfl⟩

theorem ball_inv {m r : ℕ} {x : Limit.{u}}
    (hx : x ∈ ball m r) : x⁻¹ ∈ ball m r := by
  induction r generalizing x with
  | zero =>
    have : x = 1 := hx
    simpa [this] using hx
  | succ r ih =>
    obtain ⟨a, b, ⟨g, t, ht, rfl⟩, hb, rfl⟩ := hx
    rw [mul_inv_rev]
    apply ball_mul (ih hb)
    refine ⟨g*t⁻¹*g⁻¹, 1, ⟨g, t⁻¹, tame_inv ht, rfl⟩, rfl, ?_⟩
    simp [mul_inv_rev, mul_assoc]

theorem ball_conj {m r : ℕ} {x : Limit.{u}} (hx : x ∈ ball m r) (a : Limit.{u}) :
    a*x*a⁻¹ ∈ ball m r := by
  induction r generalizing x with
  | zero =>
    have : x = 1 := hx
    simp [ball, this]
  | succ r ih =>
    obtain ⟨b, c, ⟨g, t, ht, rfl⟩, hc, rfl⟩ := hx
    refine ⟨(a*g)*t*(a*g)⁻¹, a*c*a⁻¹, ⟨a*g, t, ht, rfl⟩, ih hc, ?_⟩
    simp [mul_assoc, mul_inv_rev]

def candidate : Subgroup Limit.{u} where
  carrier := {x | ∃ m r, x ∈ ball m r}
  one_mem' := ⟨0, 0, rfl⟩
  mul_mem' := by
    rintro a b ⟨m, r, ha⟩ ⟨M, s, hb⟩
    exact ⟨max m M, r+s, ball_mul (ball_mono (le_max_left _ _) ha)
      (ball_mono (le_max_right _ _) hb)⟩
  inv_mem' := by
    rintro a ⟨m, r, ha⟩
    exact ⟨m, r, ball_inv ha⟩

instance candidateNormal : (candidate.{u}).Normal where
  conj_mem := by
    rintro a ⟨m, r, ha⟩ g
    exact ⟨m, r, ball_conj ha g⟩

theorem candidate_dense : Dense (candidate.{u} : Set Limit.{u}) := by
  intro x
  apply mem_closure_of_tendsto
    (eventually_agree (f := trunc x) fun k n h => trunc_agrees x n k h)
  exact Filter.Eventually.of_forall fun m =>
    ⟨m, 1, trunc x m, 1, ⟨1, trunc x m, trunc_tame x m, by simp⟩, rfl, by simp⟩

def cm {G : Type*} [Group G] (a b : G) : G := a*b*a⁻¹*b⁻¹

theorem cm_mem {G : Type*} [Group G] {K : Subgroup G} (hK : K.Normal)
    (a : G) {b : G} (hb : b ∈ K) : cm a b ∈ K :=
  K.mul_mem (hK.conj_mem b hb a) (K.inv_mem hb)

@[simp] theorem wreath_mul_base {H L : Type*} [Group H] [Group L]
    (x y : Wreath H L) (i : H) :
    (x*y).base i = x.base i * y.base (x.head⁻¹*i) := rfl

@[simp] theorem wreath_mul_head {H L : Type*} [Group H] [Group L]
    (x y : Wreath H L) : (x*y).head = x.head*y.head := rfl

@[simp] theorem wreath_inv_base {H L : Type*} [Group H] [Group L]
    (x : Wreath H L) (i : H) : (x⁻¹).base i = (x.base (x.head*i))⁻¹ := rfl

@[simp] theorem wreath_inv_head {H L : Type*} [Group H] [Group L]
    (x : Wreath H L) : (x⁻¹).head = x.head⁻¹ := rfl

def pureBase {H L : Type*} [Group H] [Group L] : (H → L) →* Wreath H L where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by
    apply Wreath.ext'
    · funext i
      change f i * g i = f i * g ((1 : H)⁻¹ * i)
      simp
    · exact (one_mul 1).symm

@[simp] theorem pure_base {H L : Type*} [Group H] [Group L]
    (f : H → L) : (pureBase f).base = f := rfl

@[simp] theorem pure_head {H L : Type*} [Group H] [Group L]
    (f : H → L) : (pureBase f).head = 1 := rfl

def delta {H L : Type*} [DecidableEq H] [One L] (j : H) (a : L) (i : H) : L :=
  if i = j then a else 1

@[simp] theorem delta_same {H L : Type*} [DecidableEq H] [One L] (j : H) (a : L) :
    delta j a j = a := by simp [delta]

@[simp] theorem delta_else {H L : Type*} [DecidableEq H] [One L] {i j : H}
    (h : i ≠ j) (a : L) : delta j a i = 1 := by simp [delta, h]

theorem conj_pure {H L : Type*} [Group H] [Group L]
    (b : Wreath H L) (f : H → L) :
    b * pureBase f * b⁻¹ =
      pureBase (fun i => b.base i * f (b.head⁻¹*i) * (b.base i)⁻¹) := by
  apply Wreath.ext'
  · funext i
    simp [mul_assoc]
  · simp

-- The first commutator moves a single-coordinate element to two coordinates.
-- The second commutator isolates their contribution at the original coordinate.
theorem double_cm {H L : Type*} [Group H] [Group L] [DecidableEq H]
    (b : Wreath H L) (hb : b.head ≠ 1) (j : H) (a c : L) :
    cm (pureBase (delta j a)) (cm (pureBase (delta j c)) b) =
      pureBase (delta j (cm a c)) := by
  have hoff : b.head⁻¹ * j ≠ j := by
    intro h
    apply hb
    have hh := congrArg (b.head * ·) h
    have h' : (1 : H) * j = b.head * j := by simpa [mul_assoc] using hh
    exact (mul_right_cancel h').symm
  have he (f : H → L) : cm (pureBase f) b =
      pureBase (f * (fun i => b.base i * (f (b.head⁻¹*i))⁻¹ * (b.base i)⁻¹)) := by
    unfold cm
    calc
      _ = pureBase f * (b * (pureBase f)⁻¹ * b⁻¹) := by simp only [mul_assoc]
      _ = _ := by rw [← map_inv, conj_pure, ← map_mul]; rfl
  rw [he]
  simp only [cm, ← map_mul, ← map_inv]
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    simp [hoff]
  · simp [hi]

theorem localized {U : Subgroup Limit.{u}} {K : Subgroup U}
    (hK : K.Normal) {b : U} (hb : b ∈ K) {n : ℕ}
    (hn : atLevel n b.val ≠ 1) (hU : ∀ f : Base.{u} n, insertBase n f ∈ U)
    (j : Stage.{u} n) (a c : Block (Dim.{u} n)) :
    ∃ z : U, z ∈ K ∧ (∀ k ≤ n, atLevel k z.val = 1) ∧
      atLevel (n+1) z.val = pureBase (delta j (cm a c)) := by
  classical
  let x : U := ⟨insertBase n (delta j a), hU _⟩
  let y : U := ⟨insertBase n (delta j c), hU _⟩
  refine ⟨cm x (cm y b), cm_mem hK x (cm_mem hK y hb), ?_, ?_⟩
  · intro k hk
    have hx : atLevel k x.val = 1 := insert_down _ _ _ hk
    change atLevel k (cm x.val (cm y.val b.val)) = 1
    simp [cm, hx]
  · change atLevel (n+1) (cm x.val (cm y.val b.val)) = _
    have hx : atLevel (n+1) x.val = pureBase (delta j a) := insert_here _ _
    have hy : atLevel (n+1) y.val = pureBase (delta j c) := insert_here _ _
    have hm (r s : Limit.{u}) : atLevel (n+1) (cm r s) =
        cm (atLevel (n+1) r) (atLevel (n+1) s) := by simp [cm]
    rw [hm, hm, hx, hy]
    exact double_cm _ (by rwa [level_step]) _ _ _

def leftBlock {d : ℕ} (f : Fin d → ZMod 2) : Block d := ⟨f, 0, 0⟩
def rightBlock {d : ℕ} (f : Fin d → ZMod 2) : Block d := ⟨0, f, 0⟩

def centralBlock {d : ℕ} : Multiplicative (Fin d → Fin d → ZMod 2) →* Block d where
  toFun f := ⟨0, 0, f.toAdd⟩
  map_one' := rfl
  map_mul' f g := by
    apply Block.ext'
    · exact (zero_add 0).symm
    · exact (zero_add 0).symm
    · funext i j
      change f.toAdd i j + g.toAdd i j = f.toAdd i j + g.toAdd i j + 0 * 0
      simp

theorem block_cm {d : ℕ} (a b : Fin d → ZMod 2) :
    cm (leftBlock a) (rightBlock b) =
      centralBlock (Multiplicative.ofAdd (fun i j => a i * b j)) := by
  apply Block.ext'
  · funext i
    change a i + 0 + -a i + -0 = 0
    ring
  · funext j
    change 0 + b j + -0 + -b j = 0
    ring
  · funext i j
    change (0 + 0 + a i * b j) + (-0 + a i * 0) + (a i + 0) * (-0) +
      (-0 + 0 * b j) + (a i + 0 + -a i) * (-b j) = a i * b j
    ring

theorem block_cm_nontriv (n : ℕ) :
    cm (leftBlock (d := Dim.{u} n) (fun _ => 1))
      (rightBlock (fun _ => 1)) ≠ 1 := by
  rw [block_cm]
  intro h
  have hh := congrArg (fun x : Block (Dim.{u} n) => x.entry ⟨0, Nat.zero_lt_succ _⟩
    ⟨0, Nat.zero_lt_succ _⟩) h
  change (1 : ZMod 2) * 1 = 0 at hh
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) (by rwa [one_mul] at hh)

theorem stage_noncommute {U : OpenSubgroup Limit.{u}} {K : Subgroup U}
    (hK : K.Normal) {a b : U} (ha : a ≠ 1) (hb : b ≠ 1) (hbK : b ∈ K) :
    ∃ z ∈ K, ¬ Commute a z := by
  classical
  obtain ⟨ka, hka⟩ := exists_level_ne (x := a.val) (by exact fun h => ha (Subtype.ext h))
  obtain ⟨kb, hkb⟩ := exists_level_ne (x := b.val) (by exact fun h => hb (Subtype.ext h))
  obtain ⟨ku, hku⟩ := open_has_insert U
  let n := max (max ka kb) ku
  have hnA := hka n (by dsimp [n]; omega)
  have hnB := hkb n (by dsimp [n]; omega)
  obtain ⟨z, hz, -, hproj⟩ := localized (U := U.toSubgroup) hK hbK hnB
    (hku n (by dsimp [n]; omega)) 1 (leftBlock (fun _ => 1)) (rightBlock (fun _ => 1))
  refine ⟨z, hz, fun hc => ?_⟩
  have he : a.val * z.val * a.val⁻¹ = z.val := by
    rw [show a.val * z.val = z.val * a.val from congrArg Subtype.val hc.eq,
      mul_inv_cancel_right]
  have h := congrArg (atLevel (n+1)) he
  simp only [map_mul, map_inv, hproj] at h
  let q : Wreath (Stage.{u} n) (Block (Dim.{u} n)) := atLevel (n+1) a.val
  let f : Base.{u} n := delta 1 (cm (leftBlock (fun _ => 1)) (rightBlock (fun _ => 1)))
  change q * pureBase f * q⁻¹ = pureBase f at h
  rw [conj_pure] at h
  have hne : q.head⁻¹ ≠ 1 := by
    change (atLevel (n+1) a.val).head⁻¹ ≠ 1
    simpa [level_step] using hnA
  have hs := congrArg (fun w : Wreath (Stage.{u} n) (Block (Dim.{u} n)) => w.base 1) h
  change q.base 1 * f (q.head⁻¹ * 1) * (q.base 1)⁻¹ = f 1 at hs
  simp only [f, delta_else hne, delta_same, mul_one, mul_inv_cancel] at hs
  exact block_cm_nontriv n hs.symm

theorem exists_mem_ne {G : Type*} [Group G] {K : Subgroup G} (h : K ≠ ⊥) :
    ∃ a : G, a ∈ K ∧ a ≠ 1 := by
  classical
  by_contra! hh
  exact h ((Subgroup.eq_bot_iff_forall K).2 hh)

theorem hereditary (U : OpenSubgroup Limit.{u}) :
    OMA.S_mo_106312.DirectlyIndecomposable U ∧
      (∀ A : Subgroup U, A.Normal ∧ IsMulCommutative A → A = ⊥) := by
  classical
  constructor
  · intro A B ⟨hA, hB, hAB⟩
    by_contra! h
    obtain ⟨a, haA, ha⟩ := exists_mem_ne h.1
    obtain ⟨b, hbB, hb⟩ := exists_mem_ne h.2
    obtain ⟨z, hz, hnc⟩ := stage_noncommute hB (by simpa using ha) (by simpa using hb)
      (by simpa using hbB)
    exact hnc (Subgroup.commute_of_normal_of_disjoint A B hA hB hAB.disjoint a z
      (by simpa using haA) hz)
  · intro A ⟨hA, hcomm⟩
    by_contra! h
    obtain ⟨a, haA, ha⟩ := exists_mem_ne h
    obtain ⟨z, hz, hnc⟩ := stage_noncommute hA (by simpa using ha) (by simpa using ha)
      (by simpa using haA)
    exact hnc (congrArg Subtype.val (hcomm.is_comm.comm (⟨a, haA⟩ : A) (⟨z, hz⟩ : A)))

theorem limit_infinite : Infinite Limit.{u} := by
  classical
  let t (n : ℕ) : Block (Dim.{u} n) :=
    cm (leftBlock (fun _ => 1)) (rightBlock (fun _ => 1))
  let f (n : ℕ) := insertBase n (fun _ => t n)
  refine Infinite.of_injective f (Function.Injective.of_lt_imp_ne fun n m hnm => ?_)
  intro h
  have he := congrArg (atLevel (n+1)) h
  change atLevel (n+1) (insertBase n (fun _ => t n)) =
    atLevel (n+1) (insertBase m (fun _ => t m)) at he
  rw [insert_here, insert_down _ _ _ hnm] at he
  exact block_cm_nontriv n (congrArg (fun w : Stage.{u} (n+1) => w.base 1) he)

noncomputable instance stageFintype (n : ℕ) : Fintype (Stage.{u} n) :=
  Fintype.ofFinite _

def equalRows {n : ℕ} (i j : Fin (Dim.{u} n)) (x : Stage.{u} (n+1)) : Prop :=
  ∀ t, (x.base t).left i = (x.base t).left j

-- If the two left-vector entries agree at every coordinate, summing the matrix row
-- difference over the base removes both the cross term and the coordinate permutation.
noncomputable def rowTest {n : ℕ} (i j k : Fin (Dim.{u} n))
    (x : Stage.{u} (n+1)) : ZMod 2 :=
  ∑ t : Stage.{u} n, ((x.base t).entry i k - (x.base t).entry j k)

theorem rows_one {n : ℕ} (i j : Fin (Dim.{u} n)) :
    equalRows i j (1 : Stage.{u} (n+1)) := fun _ => rfl

theorem rows_mul {n : ℕ} {i j : Fin (Dim.{u} n)} {x y : Stage.{u} (n+1)}
    (hx : equalRows i j x) (hy : equalRows i j y) : equalRows i j (x*y) := by
  intro t
  change (x.base t).left i + (y.base (x.head⁻¹*t)).left i =
    (x.base t).left j + (y.base (x.head⁻¹*t)).left j
  rw [hx t, hy (x.head⁻¹*t)]

theorem rows_inv {n : ℕ} {i j : Fin (Dim.{u} n)} {x : Stage.{u} (n+1)}
    (hx : equalRows i j x) : equalRows i j x⁻¹ := by
  intro t
  change -(x.base (x.head*t)).left i = -(x.base (x.head*t)).left j
  rw [hx (x.head*t)]

theorem test_one {n : ℕ} (i j k : Fin (Dim.{u} n)) :
    rowTest i j k (1 : Stage.{u} (n+1)) = 0 := by
  unfold rowTest
  exact Finset.sum_eq_zero fun _ _ => sub_self 0

theorem test_mul {n : ℕ} {i j k : Fin (Dim.{u} n)} {x y : Stage.{u} (n+1)}
    (hx : equalRows i j x) :
    rowTest i j k (x*y) = rowTest i j k x + rowTest i j k y := by
  unfold rowTest
  calc
    _ = ∑ t : Stage.{u} n, (((x.base t).entry i k - (x.base t).entry j k) +
        ((y.base (x.head⁻¹*t)).entry i k - (y.base (x.head⁻¹*t)).entry j k)) := by
      apply Finset.sum_congr rfl
      intro t _
      change (x.base t).entry i k + (y.base (x.head⁻¹*t)).entry i k +
          (x.base t).left i * (y.base (x.head⁻¹*t)).right k -
        ((x.base t).entry j k + (y.base (x.head⁻¹*t)).entry j k +
          (x.base t).left j * (y.base (x.head⁻¹*t)).right k) = _
      rw [hx t]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      exact Equiv.sum_comp (Equiv.mulLeft x.head⁻¹)
        (fun t => (y.base t).entry i k - (y.base t).entry j k)

def rowKernel {n : ℕ} (i j k : Fin (Dim.{u} n)) : Subgroup (Stage.{u} (n+1)) where
  carrier := {x | equalRows i j x ∧ rowTest i j k x = 0}
  one_mem' := ⟨rows_one _ _, test_one _ _ _⟩
  mul_mem' {x y} hx hy := by
    obtain ⟨hx, hx'⟩ := hx
    obtain ⟨hy, hy'⟩ := hy
    exact ⟨rows_mul hx hy, by rw [test_mul hx, hx', hy', add_zero]⟩
  inv_mem' {x} hx := by
    obtain ⟨hx, hx'⟩ := hx
    refine ⟨rows_inv hx, ?_⟩
    have h := test_mul (k := k) (y := x⁻¹) hx
    rw [mul_inv_cancel, test_one, hx', zero_add] at h
    exact h.symm

theorem test_conjugate {n : ℕ} {i j k : Fin (Dim.{u} n)} {x a : Stage.{u} (n+1)}
    (hx : equalRows i j x) (ha : a.base = 1) : x*a*x⁻¹ ∈ rowKernel i j k := by
  have ha' : equalRows i j a := fun t => by rw [ha]; rfl
  have ht : rowTest i j k a = 0 := by
    unfold rowTest
    rw [ha]
    exact Finset.sum_eq_zero fun _ _ => sub_self 0
  refine ⟨rows_mul (rows_mul hx ha') (rows_inv hx), ?_⟩
  rw [test_mul (rows_mul hx ha'), test_mul hx, ht, add_zero]
  rw [← test_mul hx, mul_inv_cancel, test_one]

theorem ball_factors {m r : ℕ} {x : Limit.{u}} (hx : x ∈ ball m r) (n : ℕ) :
    ∃ g : Fin r → Limit.{u}, ∀ P : Subgroup (Stage.{u} (n+1)),
      (∀ i : Fin r, ∀ a ∈ tame m, atLevel (n+1) (g i * a * (g i)⁻¹) ∈ P) →
        atLevel (n+1) x ∈ P := by
  induction r generalizing x with
  | zero =>
    have he : x = 1 := hx
    exact ⟨Fin.elim0, fun P _ => by rw [he, map_one]; exact P.one_mem⟩
  | succ r ih =>
    obtain ⟨a, b, ⟨g, t, ht, rfl⟩, hb, rfl⟩ := hx
    obtain ⟨l, hl⟩ := ih hb
    refine ⟨Fin.cons g l, fun P hP => ?_⟩
    rw [map_mul]
    exact P.mul_mem (by simpa using hP 0 t ht) (hl P fun i a ha => by
      simpa using hP i.succ a ha)

-- The number of rows exceeds the number of patterns across all conjugators.
theorem ball_has_equal_test {m r n : ℕ} (hm : m ≤ n) (hr : r ≤ n)
    {x : Limit.{u}} (hx : x ∈ ball m r) :
    ∃ i j : Fin (Dim.{u} n), i ≠ j ∧ rowTest i j i (atLevel (n+1) x) = 0 := by
  classical
  obtain ⟨g, hg⟩ := ball_factors hx n
  let f (i : Fin (Dim.{u} n)) (s : Fin r) (t : Stage.{u} n) :=
    ((atLevel (n+1) (g s)).base t).left i
  have hn : ¬ Function.Injective f := by
    intro hi
    have hc : Fintype.card (Fin (Dim.{u} n)) ≤
        Fintype.card (Fin r → Stage.{u} n → ZMod 2) := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin, Fintype.card_fun, ZMod.card, ← pow_mul] at hc
    rw [← Nat.card_eq_fintype_card] at hc
    unfold Dim at hc
    have hbound : 2 ^ (Nat.card (Stage.{u} n) * r) ≤
        2 ^ (n * Nat.card (Stage.{u} n)) := by
      rw [Nat.mul_comm n]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hr)
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, h, hij⟩ := hn
  refine ⟨i, j, hij, (hg (rowKernel i j i) fun s a ha => ?_).2⟩
  simp only [map_mul, map_inv]
  exact test_conjugate (fun t => congrFun (congrFun h s) t) (ha n hm)

def cutKernel (n : ℕ) : Subgroup Limit.{u} where
  carrier := {z | ∀ k ≤ n, atLevel k z = 1}
  one_mem' _ _ := map_one _
  mul_mem' hz hw k hk := by rw [map_mul, hz k hk, hw k hk, one_mul]
  inv_mem' hz k hk := by rw [map_inv, hz k hk, inv_one]

theorem localized_global {K : Subgroup Limit.{u}} (hK : K.Normal)
    {b : Limit.{u}} (hb : b ∈ K) {n : ℕ} (hn : atLevel n b ≠ 1)
    (j : Stage.{u} n) (a c : Block (Dim.{u} n)) :
    ∃ z ∈ K ⊓ cutKernel n, atLevel (n+1) z = pureBase (delta j (cm a c)) := by
  classical
  let T : Subgroup Limit.{u} := ⊤
  let S := K.comap T.subtype
  have hS : S.Normal := hK.comap T.subtype
  let b' : T := ⟨b, trivial⟩
  obtain ⟨z, hz, hl, hh⟩ := localized (U := T) hS (b := b') hb hn
    (fun _ => trivial) j a c
  exact ⟨z.val, ⟨hz, hl⟩, hh⟩

def coordinate {H L : Type*} [DecidableEq H] [Group L] (j : H) :
    L →* (H → L) where
  toFun := delta j
  map_one' := by funext i; by_cases h : i = j <;> simp [delta, h]
  map_mul' a b := by funext i; by_cases h : i = j <;> simp [delta, h]

def basisBit {d : ℕ} (i j : Fin d) : ZMod 2 := if j = i then 1 else 0
def diagonalTerm {d : ℕ} (s : Fin d) : Fin d → Fin d → ZMod 2 :=
  fun i j => basisBit s i * basisBit s j

def identityEntries (d : ℕ) : Fin d → Fin d → ZMod 2 :=
  fun i j => if i = j then 1 else 0

theorem sum_diagonalTerm (d : ℕ) : ∑ s : Fin d, diagonalTerm s = identityEntries d := by
  funext i j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp [diagonalTerm, basisBit, identityEntries, eq_comm]
  · intro s _ hs
    simp [diagonalTerm, basisBit, Ne.symm hs]
  · simp

-- The identity matrix is a sum of the diagonal matrices produced by local commutators.
theorem localized_identity {K : Subgroup Limit.{u}} (hK : K.Normal)
    {b : Limit.{u}} (hb : b ∈ K) {n : ℕ} (hn : atLevel n b ≠ 1) :
    ∃ z ∈ K ⊓ cutKernel n, atLevel (n+1) z =
      pureBase (delta (1 : Stage.{u} n)
        (centralBlock (Multiplicative.ofAdd (identityEntries (Dim.{u} n))))) := by
  classical
  let P := (K ⊓ cutKernel n).map (atLevel (n+1))
  let C : Multiplicative (Fin (Dim.{u} n) → Fin (Dim.{u} n) → ZMod 2) →*
      Stage.{u} (n+1) :=
    pureBase.comp ((coordinate (1 : Stage.{u} n)).comp centralBlock)
  let Q := P.comap C
  have hterm (i : Fin (Dim.{u} n)) : Multiplicative.ofAdd (diagonalTerm i) ∈ Q := by
    obtain ⟨z,hz,hz'⟩ := localized_global hK hb hn 1
      (leftBlock (basisBit i)) (rightBlock (basisBit i))
    rw [block_cm] at hz'
    exact ⟨z,hz,hz'⟩
  have hsum (s : Finset (Fin (Dim.{u} n))) :
      Multiplicative.ofAdd (∑ i ∈ s, diagonalTerm i) ∈ Q := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact Q.one_mem
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact Q.mul_mem (hterm i) ih
  have h := hsum Finset.univ
  rw [sum_diagonalTerm] at h
  exact h

theorem identity_test {n : ℕ} {i j : Fin (Dim.{u} n)} (hij : i ≠ j) :
    rowTest i j i (pureBase (delta (1 : Stage.{u} n)
      (centralBlock (Multiplicative.ofAdd (identityEntries (Dim.{u} n)))))) = 1 := by
  classical
  unfold rowTest
  simp only [pure_base]
  rw [Finset.sum_eq_single 1]
  · simp only [delta_same]
    change (if i = i then 1 else 0) - (if j = i then 1 else 0) = (1 : ZMod 2)
    simp [hij.symm]
  · intro s _ hs
    simp only [delta_else hs]
    exact sub_self 0
  · simp

theorem far_out {K : Subgroup Limit.{u}} (hK : K.Normal)
    {b : Limit.{u}} (hb : b ∈ K) {m r n : ℕ}
    (hm : m ≤ n) (hr : r ≤ n) (hn : atLevel n b ≠ 1) :
    ∃ z ∈ K ⊓ cutKernel n, z ∉ ball m r := by
  classical
  obtain ⟨z, hz, hp⟩ := localized_identity hK hb hn
  refine ⟨z, hz, fun hz' => ?_⟩
  obtain ⟨i,j,hij,ht⟩ := ball_has_equal_test hm hr hz'
  rw [hp, identity_test hij] at ht
  exact one_ne_zero ht

-- A deep localized element can move a point outside any fixed word set.
theorem dense_away {K : Subgroup Limit.{u}} (hK : K.Normal)
    {b : Limit.{u}} (hb : b ∈ K) (hb' : b ≠ 1) (m r : ℕ) :
    Dense {x : K | x.val ∉ ball m r} := by
  classical
  intro x
  by_cases hx : x.val ∈ ball m r
  · obtain ⟨k, hk⟩ := exists_level_ne hb'
    let l := max (max k m) (r+r)
    have hw (j : ℕ) :
        ∃ z : K, (∀ t ≤ j, atLevel t z.val = 1) ∧ z.val ∉ ball m (r+r) := by
      have hkl : k ≤ j+l := by dsimp [l]; omega
      have hml : m ≤ j+l := by dsimp [l]; omega
      have hrl : r+r ≤ j+l := by dsimp [l]; omega
      obtain ⟨z, hz, hz'⟩ := far_out hK hb hml hrl (hk (j+l) hkl)
      exact ⟨⟨z, hz.1⟩, fun t ht => hz.2 t (by omega), hz'⟩
    choose z hz hz' using hw
    have ht : Tendsto (fun j => x*z j) atTop (nhds x) := by
      apply tendsto_subtype_rng.2
      apply eventually_agree
      intro t j htj
      change atLevel t (x.val * (z j).val) = atLevel t x.val
      rw [map_mul, hz j t htj, mul_one]
    apply mem_closure_of_tendsto ht
    apply Filter.Eventually.of_forall
    intro j hj
    change x.val * (z j).val ∈ ball m r at hj
    apply hz' j
    simpa only [inv_mul_cancel_left] using ball_mul (ball_inv hx) hj
  · exact subset_closure hx

theorem candidate_excludes_closed (K : Subgroup Limit.{u}) (hK : K.Normal)
    (hc : IsClosed (K : Set Limit.{u})) (hbelow : K ≤ candidate) : K = ⊥ := by
  classical
  apply (Subgroup.eq_bot_iff_forall K).2
  intro b hb
  by_contra hb'
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc.isCompact
  let S (i : ℕ) : Set K := {x | x.val ∉ ball (Nat.unpair i).1 (Nat.unpair i).2}
  have hopen (i : ℕ) : IsOpen (S i) :=
    (ball_compact _ _).isClosed.isOpen_compl.preimage continuous_subtype_val
  have hdense (i : ℕ) : Dense (S i) := dense_away hK hb hb' _ _
  have h := BaireSpace.baire_property S hopen hdense
  obtain ⟨z, hz⟩ := h.nonempty
  obtain ⟨m, r, hr⟩ := hbelow z.property
  have hout := Set.mem_iInter.mp hz (Nat.pair m r)
  apply hout
  simpa only [Nat.unpair_pair] using hr

end OMA.Mo106312

open OMA.Mo106312

theorem OMA.solution : @OMA.S_mo_106312.claim := by
  let G := ProfiniteGrp.of Limit
  refine ⟨G, limit_infinite, candidate, candidate_dense, inferInstance, ?_, hereditary⟩
  intro K hK
  exact candidate_excludes_closed K hK.1 hK.2.1 hK.2.2
