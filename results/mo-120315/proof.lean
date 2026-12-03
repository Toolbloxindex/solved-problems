import OMAStatements.S_mo_120315

namespace OMA.Mo120315

open Multiplicative
open scoped BigOperators

instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def augmentation : Submodule ℤ (Fin 5 → ℤ) where
  carrier := {f | ∑ i, f i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change ∑ i, f i = 0 at hf
    change ∑ i, g i = 0 at hg
    change ∑ i, (f i + g i) = 0
    rw [Finset.sum_add_distrib, hf, hg, add_zero]
  smul_mem' := by
    intro c f hf
    change ∑ i, f i = 0 at hf
    change ∑ i, c * f i = 0
    rw [← Finset.mul_sum, hf, mul_zero]

abbrev Aug := ↥augmentation

def augCoordinates : Aug ≃ₗ[ℤ] (Fin 4 → ℤ) where
  toFun v i := v.val i.succ
  invFun u := ⟨Fin.cases (-∑ i, u i) u, by
    change ∑ i : Fin 5, Fin.cases (-∑ j, u j) u i = (0 : ℤ)
    rw [Fin.sum_univ_succ]
    simp⟩
  left_inv v := by
    have hv : ∑ i : Fin 5, v.val i = 0 := v.property
    rw [Fin.sum_univ_succ] at hv
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change -(∑ j : Fin 4, v.val j.succ) = v.val 0
    omega
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : Module.Free ℤ Aug := Module.Free.of_equiv augCoordinates.symm
instance : Module.Finite ℤ Aug := Module.Finite.equiv augCoordinates.symm

def shift (a : ZMod 5) (v : Aug) : Aug :=
  ⟨fun i => v.val ((show ZMod 5 from i) + a), by
    change ∑ i : ZMod 5, v.val (i + a) = 0
    exact (Equiv.sum_comp (Equiv.addRight a) v.val).trans v.property⟩

@[simp] theorem shift_zero (v : Aug) : shift 0 v = v := by
  apply Subtype.ext
  funext i
  change v.val ((show ZMod 5 from i) + (0 : ZMod 5)) = v.val i
  rw [add_zero]

@[simp] theorem shift_add_param (a b : ZMod 5) (v : Aug) :
    shift (a + b) v = shift a (shift b v) := by
  apply Subtype.ext
  funext i
  change v.val ((show ZMod 5 from i) + (a + b)) = v.val ((show ZMod 5 from i) + a + b)
  rw [add_assoc]

@[simp] theorem shift_add (a : ZMod 5) (v w : Aug) :
    shift a (v + w) = shift a v + shift a w := rfl

@[simp] theorem shift_zero_vec (a : ZMod 5) : shift a 0 = 0 := rfl

theorem shift_fixed_zero {a : ZMod 5} (ha : a ≠ 0) {v : Aug}
    (hv : shift a v = v) : v = 0 := by
  have step (i : ZMod 5) : v.val (i + a) = v.val i :=
    congrArg (fun w : Aug => w.val i) hv
  have repeatStep (i : ZMod 5) (n : ℕ) : v.val (i + (n : ZMod 5) * a) = v.val i := by
    induction n with
    | zero => simp
    | succ n ih =>
      simpa only [Nat.cast_succ, add_mul, one_mul, ← add_assoc] using
        (step (i + (n : ZMod 5) * a)).trans ih
  have const (i : ZMod 5) : v.val i = v.val (0 : ZMod 5) := by
    have h := repeatStep (0 : ZMod 5) (i / a).val
    rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha, zero_add] at h
    exact h
  have hsum : ∑ i : Fin 5, v.val i = 0 := v.property
  have hs : (∑ i : Fin 5, v.val i) = ∑ _i : Fin 5, v.val (0 : ZMod 5) :=
    Finset.sum_congr rfl (fun i _ => const i)
  rw [hs] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hsum
  have hzero : v.val (0 : ZMod 5) = 0 := by
    rw [nsmul_eq_mul] at hsum
    omega
  exact Subtype.ext (funext fun i => (const i).trans hzero)

abbrev Plane := ℤ × ℤ

-- The multiplicities distinguish the three character kernels by the ranks of
-- their fixed subgroups.
abbrev Lattice := (Fin 1 → Aug) × (Fin 2 → Aug) × (Fin 4 → Aug)

def firstChar (k : ZMod 5) (b : Plane) : ZMod 5 := k * (b.1 : ZMod 5)
def secondChar (b : Plane) : ZMod 5 := (b.2 : ZMod 5)
def thirdChar (k : ZMod 5) (b : Plane) : ZMod 5 := firstChar k b + secondChar b

def act (k : ZMod 5) (b : Plane) (v : Lattice) : Lattice :=
  (fun i => shift (firstChar k b) (v.1 i),
   fun i => shift (secondChar b) (v.2.1 i),
   fun i => shift (thirdChar k b) (v.2.2 i))

@[simp] theorem act_add (k : ZMod 5) (b : Plane) (v w : Lattice) :
    act k b (v + w) = act k b v + act k b w := rfl

@[simp] theorem act_zero_vec (k : ZMod 5) (b : Plane) : act k b 0 = 0 := rfl

@[simp] theorem act_zero (k : ZMod 5) (v : Lattice) : act k 0 v = v := by
  simp [act, firstChar, secondChar, thirdChar]

theorem act_add_base (k : ZMod 5) (b c : Plane) (v : Lattice) :
    act k (b + c) v = act k b (act k c v) := by
  have h₁ : firstChar k (b + c) = firstChar k b + firstChar k c := by
    change k * (((b.1 + c.1 : ℤ)) : ZMod 5) = _
    simp [firstChar, mul_add]
  have h₂ : secondChar (b + c) = secondChar b + secondChar c := Int.cast_add _ _
  have h₃ : thirdChar k (b + c) = thirdChar k b + thirdChar k c := by
    simp only [thirdChar, h₁, h₂]
    ring
  simp only [act, h₁, h₂, h₃, shift_add_param]

def action (k : ZMod 5) : Multiplicative Plane →* MulAut (Multiplicative Lattice) where
  toFun b :=
    { toFun := fun v => ofAdd (act k b.toAdd v.toAdd)
      invFun := fun v => ofAdd (act k (-b.toAdd) v.toAdd)
      left_inv := fun v => by
        change act k (-b.toAdd) (act k b.toAdd v.toAdd) = v.toAdd
        rw [← act_add_base, neg_add_cancel, act_zero]
      right_inv := fun v => by
        change act k b.toAdd (act k (-b.toAdd) v.toAdd) = v.toAdd
        rw [← act_add_base, add_neg_cancel, act_zero]
      map_mul' := fun _ _ => rfl }
  map_one' := by
    apply MulEquiv.ext
    intro v
    exact act_zero k v.toAdd
  map_mul' b c := by
    apply MulEquiv.ext
    intro v
    exact act_add_base k b.toAdd c.toAdd v.toAdd

abbrev ExampleGroup (k : ZMod 5) :=
  SemidirectProduct (Multiplicative Lattice) (Multiplicative Plane) (action k)

def pack {k : ZMod 5} (v : Lattice) (b : Plane) : ExampleGroup k :=
  ⟨ofAdd v, ofAdd b⟩

def vec {k : ZMod 5} (g : ExampleGroup k) : Lattice := g.left.toAdd
def base {k : ZMod 5} (g : ExampleGroup k) : Plane := g.right.toAdd

@[simp] theorem vec_pack {k : ZMod 5} (v : Lattice) (b : Plane) : vec (pack (k := k) v b) = v :=
  rfl
@[simp] theorem base_pack {k : ZMod 5} (v : Lattice) (b : Plane) : base (pack (k := k) v b) = b :=
  rfl

theorem group_ext {k : ZMod 5} {g h : ExampleGroup k} (hv : vec g = vec h)
    (hb : base g = base h) : g = h := SemidirectProduct.ext hv hb

@[simp] theorem vec_one (k : ZMod 5) : vec (1 : ExampleGroup k) = 0 := rfl
@[simp] theorem base_one (k : ZMod 5) : base (1 : ExampleGroup k) = 0 := rfl

@[simp] theorem vec_mul {k : ZMod 5} (g h : ExampleGroup k) :
    vec (g * h) = vec g + act k (base g) (vec h) := rfl

@[simp] theorem base_mul {k : ZMod 5} (g h : ExampleGroup k) :
    base (g * h) = base g + base h := rfl

@[simp] theorem base_pow {k : ZMod 5} (g : ExampleGroup k) (n : ℕ) :
    base (g ^ n) = n • base g := by
  induction n with
  | zero => simp
  | succ n ih => simp only [pow_succ, base_mul, ih, succ_nsmul]

theorem act_of_chars_zero {k : ZMod 5} {b : Plane} (h₁ : firstChar k b = 0)
    (h₂ : secondChar b = 0) (v : Lattice) : act k b v = v := by
  simp [act, thirdChar, h₁, h₂]

theorem act_five_nsmul (k : ZMod 5) (b : Plane) (v : Lattice) : act k (5 • b) v = v := by
  have h5 : (5 : ZMod 5) = 0 := by decide
  apply act_of_chars_zero
  · simp [firstChar, nsmul_eq_mul, h5]
  · simp [secondChar, nsmul_eq_mul, h5]

theorem act_fixed_zero {k : ZMod 5} {b : Plane} {v : Lattice}
    (h₁ : firstChar k b ≠ 0) (h₂ : secondChar b ≠ 0) (h₃ : thirdChar k b ≠ 0)
    (h : act k b v = v) : v = 0 := by
  exact Prod.ext (funext fun i => shift_fixed_zero h₁
      (congrArg (fun w : Lattice => w.1 i) h))
    (Prod.ext (funext fun i => shift_fixed_zero h₂
      (congrArg (fun w : Lattice => w.2.1 i) h))
      (funext fun i => shift_fixed_zero h₃
        (congrArg (fun w : Lattice => w.2.2 i) h)))


def putVector (k : ZMod 5) : Multiplicative Lattice →* ExampleGroup k where
  toFun v := pack v.toAdd 0
  map_one' := rfl
  map_mul' v w := group_ext (by simp) (by simp)

def putBase (k : ZMod 5) : Multiplicative Plane →* ExampleGroup k where
  toFun b := pack 0 b.toAdd
  map_one' := rfl
  map_mul' b c := group_ext (by simp) (by simp)

@[simp] theorem putVector_apply (k : ZMod 5) (v : Multiplicative Lattice) :
    putVector k v = pack v.toAdd 0 := rfl

@[simp] theorem putBase_apply (k : ZMod 5) (b : Multiplicative Plane) :
    putBase k b = pack 0 b.toAdd := rfl

def reduceBase (k : ZMod 5) : ExampleGroup k →* Multiplicative (ZMod 5 × ZMod 5) where
  toFun g := ofAdd ((base g).1, (base g).2)
  map_one' := by change (((0 : ℤ) : ZMod 5), ((0 : ℤ) : ZMod 5)) = (0, 0); simp
  map_mul' g h := by
    change (((base (g * h)).1 : ZMod 5), ((base (g * h)).2 : ZMod 5)) =
      (((base g).1 : ZMod 5) + ((base h).1 : ZMod 5),
        ((base g).2 : ZMod 5) + ((base h).2 : ZMod 5))
    rw [base_mul]
    exact Prod.ext (Int.cast_add ..) (Int.cast_add ..)

theorem virtuallyAbelian (k : ZMod 5) :
    OMA.S_mo_120315.IsVirtuallyAbelian (ExampleGroup k) := by
  refine ⟨(reduceBase k).ker, Subgroup.finiteIndex_ker _, ?_⟩
  intro g hg h hh
  have trivialAct {x : ExampleGroup k} (hx : x ∈ (reduceBase k).ker) (v : Lattice) :
      act k (base x) v = v := by
    change (((base x).1 : ZMod 5), ((base x).2 : ZMod 5)) = (0, 0) at hx
    apply act_of_chars_zero
    · have h₀ : ((base x).1 : ZMod 5) = 0 := congrArg Prod.fst hx
      rw [firstChar, h₀, mul_zero]
    · exact congrArg Prod.snd hx
  apply group_ext
  · rw [vec_mul, vec_mul, trivialAct hg, trivialAct hh, add_comm]
  · simp [add_comm]

theorem vec_pow_of_base_zero {k : ZMod 5} (g : ExampleGroup k) (hg : base g = 0)
    (n : ℕ) : vec (g ^ n) = n • vec g := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, hg, succ_nsmul]

theorem torsionFree (k : ZMod 5) : OMA.S_mo_120315.IsTorsionFree (ExampleGroup k) := by
  intro g hg hfin
  obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
  have hbase : n • base g = 0 := by simpa using congrArg base hpow
  have hbase0 : base g = 0 := by
    apply Prod.ext
    · have h := congrArg Prod.fst hbase
      change n • (base g).1 = (0 : ℤ) at h
      rw [nsmul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')
    · have h := congrArg Prod.snd hbase
      change n • (base g).2 = (0 : ℤ) at h
      rw [nsmul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')
  have hvec : n • vec g = 0 := by
    simpa [vec_pow_of_base_zero g hbase0] using congrArg vec hpow
  have intZero (z : ℤ) (hz : n • z = 0) : z = 0 := by
    rw [nsmul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn.ne')
  have hvec0 : vec g = 0 := Prod.ext
    (funext fun i => Subtype.ext (funext fun j =>
      intZero _ (congrArg (fun v : Lattice => (v.1 i).val j) hvec)))
    (Prod.ext (funext fun i => Subtype.ext (funext fun j =>
      intZero _ (congrArg (fun v : Lattice => (v.2.1 i).val j) hvec)))
      (funext fun i => Subtype.ext (funext fun j =>
        intZero _ (congrArg (fun v : Lattice => (v.2.2 i).val j) hvec))))
  exact hg (group_ext hvec0 hbase0)

theorem fifthVectorZero {k : ZMod 5} (g : ExampleGroup k)
    (h₁ : firstChar k (base g) ≠ 0) (h₂ : secondChar (base g) ≠ 0)
    (h₃ : thirdChar k (base g) ≠ 0) : vec (g ^ 5) = 0 := by
  have h := congrArg vec ((Commute.refl g).pow_right 5).eq
  simp only [vec_mul, base_pow, act_five_nsmul] at h
  have hv := add_left_cancel (h.trans (add_comm (vec (g ^ 5)) (vec g)))
  exact act_fixed_zero h₁ h₂ h₃ hv

-- This power identity characterizes the translations in the abstract group.
theorem recognizeVector {k : ZMod 5} (hk : k = 1 ∨ k = 2) (g : ExampleGroup k) :
    base g = 0 ↔ ∃ h : ExampleGroup k, (g * h) ^ 5 = h ^ 5 := by
  constructor
  · intro hg
    let h : ExampleGroup k := pack 0 (1, 1)
    have hb : base (g * h) = (1, 1) := by simp [h, hg]
    have h₁ : firstChar k (1, 1) ≠ 0 := by
      rcases hk with rfl | rfl <;> decide
    have h₂ : secondChar (1, 1) ≠ 0 := by decide
    have h₃ : thirdChar k (1, 1) ≠ 0 := by
      rcases hk with rfl | rfl <;> decide
    refine ⟨h, group_ext ?_ ?_⟩
    · rw [fifthVectorZero (g * h) (hb ▸ h₁) (hb ▸ h₂) (hb ▸ h₃),
        fifthVectorZero h h₁ h₂ h₃]
    · simp [hb, h]
  · rintro ⟨h, hh⟩
    have hp := congrArg base hh
    simp only [base_pow, base_mul, nsmul_add] at hp
    have hp' : (5 : ℕ) • base g = 0 := add_right_cancel (hp.trans (zero_add _).symm)
    apply Prod.ext
    · have h := congrArg Prod.fst hp'
      change (5 : ℕ) • (base g).1 = (0 : ℤ) at h
      change (base g).1 = (0 : ℤ)
      rw [nsmul_eq_mul] at h
      omega
    · have h := congrArg Prod.snd hp'
      change (5 : ℕ) • (base g).2 = (0 : ℤ) at h
      change (base g).2 = (0 : ℤ)
      rw [nsmul_eq_mul] at h
      omega

-- On the first base coordinate and the extra integer coordinate, the
-- change of basis has rows (3, 5) and (1, 2), with determinant one.
def stableEquiv : ExampleGroup 1 × Multiplicative ℤ ≃* ExampleGroup 2 × Multiplicative ℤ where
  toFun p :=
    (pack (vec p.1) (3 * (base p.1).1 + 5 * p.2.toAdd, (base p.1).2),
      ofAdd ((base p.1).1 + 2 * p.2.toAdd))
  invFun p :=
    (pack (vec p.1) (2 * (base p.1).1 - 5 * p.2.toAdd, (base p.1).2),
      ofAdd (-(base p.1).1 + 3 * p.2.toAdd))
  left_inv p := by
    apply Prod.ext
    · apply group_ext
      · rfl
      · apply Prod.ext
        · change 2 * (3 * (base p.1).1 + 5 * p.2.toAdd) -
            5 * ((base p.1).1 + 2 * p.2.toAdd) = (base p.1).1
          ring
        · rfl
    · change -(3 * (base p.1).1 + 5 * p.2.toAdd) +
        3 * ((base p.1).1 + 2 * p.2.toAdd) = p.2.toAdd
      ring
  right_inv p := by
    apply Prod.ext
    · apply group_ext
      · rfl
      · apply Prod.ext
        · change 3 * (2 * (base p.1).1 - 5 * p.2.toAdd) +
            5 * (-(base p.1).1 + 3 * p.2.toAdd) = (base p.1).1
          ring
        · rfl
    · change (2 * (base p.1).1 - 5 * p.2.toAdd) +
        2 * (-(base p.1).1 + 3 * p.2.toAdd) = p.2.toAdd
      ring
  map_mul' p q := by
    have hchar : firstChar 2 (3 * (base p.1).1 + 5 * p.2.toAdd, (base p.1).2) =
        firstChar 1 (base p.1) := by
      simp only [firstChar, Int.cast_add, Int.cast_mul, Int.cast_ofNat, one_mul]
      rw [show (5 : ZMod 5) = 0 by decide, zero_mul, add_zero, ← mul_assoc,
        show (2 : ZMod 5) * 3 = 1 by decide, one_mul]
    have hact : act 2 (3 * (base p.1).1 + 5 * p.2.toAdd, (base p.1).2) (vec q.1) =
        act 1 (base p.1) (vec q.1) := by simp [act, thirdChar, hchar, secondChar]
    apply Prod.ext
    · apply group_ext
      · change vec (p.1 * q.1) = vec p.1 +
          act 2 (3 * (base p.1).1 + 5 * p.2.toAdd, (base p.1).2) (vec q.1)
        rw [vec_mul, hact]
      · apply Prod.ext
        · change 3 * (base (p.1 * q.1)).1 + 5 * (p.2.toAdd + q.2.toAdd) =
            (3 * (base p.1).1 + 5 * p.2.toAdd) + (3 * (base q.1).1 + 5 * q.2.toAdd)
          rw [base_mul]
          change 3 * ((base p.1).1 + (base q.1).1) + 5 * (p.2.toAdd + q.2.toAdd) = _
          ring
        · change (base (p.1 * q.1)).2 = (base p.1).2 + (base q.1).2
          exact congrArg Prod.snd (base_mul p.1 q.1)
    · change (base (p.1 * q.1)).1 + 2 * (p.2.toAdd + q.2.toAdd) =
        ((base p.1).1 + 2 * p.2.toAdd) + ((base q.1).1 + 2 * q.2.toAdd)
      rw [base_mul]
      change (base p.1).1 + (base q.1).1 + 2 * (p.2.toAdd + q.2.toAdd) = _
      ring


instance : AddGroup.FG Aug :=
  AddGroup.fg_of_surjective (f := augCoordinates.symm.toAddEquiv.toAddMonoidHom)
    augCoordinates.symm.surjective

theorem fgRange {G H : Type} [Group G] [Group H] [Group.FG G] (f : G →* H) :
    f.range.FG := by
  obtain ⟨S, hS, hfinite⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  refine (Subgroup.fg_iff _).2 ⟨f '' S, ?_, hfinite.image f⟩
  apply le_antisymm
  · apply (Subgroup.closure_le _).2
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · have hclosure : Subgroup.closure S ≤ (Subgroup.closure (f '' S)).comap f :=
      (Subgroup.closure_le _).2 (fun x hx => Subgroup.subset_closure ⟨x, hx, rfl⟩)
    rintro _ ⟨x, rfl⟩
    exact hclosure (show x ∈ Subgroup.closure S by rw [hS]; trivial)

theorem modelFG (k : ZMod 5) : Group.FG (ExampleGroup k) := by
  apply Group.fg_def.2
  have heq : (putVector k).range ⊔ (putBase k).range = ⊤ := by
    apply top_unique
    intro g _
    have hv : putVector k (ofAdd (vec g)) ∈
        (putVector k).range ⊔ (putBase k).range :=
      Subgroup.mem_sup_left ⟨_, rfl⟩
    have hb : putBase k (ofAdd (base g)) ∈
        (putVector k).range ⊔ (putBase k).range :=
      Subgroup.mem_sup_right ⟨_, rfl⟩
    have hprod : putVector k (ofAdd (vec g)) * putBase k (ofAdd (base g)) = g := by
      exact group_ext (by simp) (by simp)
    exact hprod ▸ Subgroup.mul_mem _ hv hb
  rw [← heq]
  exact (fgRange (putVector k)).sup (fgRange (putBase k))

theorem map_base_zero {k l : ZMod 5} (e : ExampleGroup k ≃* ExampleGroup l)
    (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) {g : ExampleGroup k}
    (hg : base g = 0) : base (e g) = 0 := by
  obtain ⟨h, hh⟩ := (recognizeVector hk g).1 hg
  refine (recognizeVector hl (e g)).2 ⟨e h, ?_⟩
  simpa only [map_pow, map_mul] using congrArg e hh

def inducedBase {k l : ZMod 5} (e : ExampleGroup k ≃* ExampleGroup l) : Plane →+ Plane where
  toFun b := base (e (pack 0 b))
  map_zero' := by change base (e 1) = 0; simp
  map_add' b c := by
    have h : (pack (k := k) 0 b) * pack 0 c = pack 0 (b + c) :=
      group_ext (by simp) rfl
    change base (e (pack 0 (b + c))) = base (e (pack 0 b)) + base (e (pack 0 c))
    rw [← h, map_mul, base_mul]

theorem map_base {k l : ZMod 5} (e : ExampleGroup k ≃* ExampleGroup l)
    (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) (g : ExampleGroup k) :
    base (e g) = inducedBase e (base g) := by
  have h : (pack (k := k) (vec g) 0) * pack 0 (base g) = g :=
    group_ext (by simp) (by simp)
  have hv := map_base_zero e hk hl (g := pack (vec g) 0) rfl
  calc
    base (e g) = base (e (pack (vec g) 0 * pack 0 (base g))) := congrArg (fun x => base (e x)) h.symm
    _ = inducedBase e (base g) := by rw [map_mul, base_mul, hv, zero_add]; rfl

def baseEquiv {k l : ZMod 5} (e : ExampleGroup k ≃* ExampleGroup l)
    (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) : Plane ≃+ Plane where
  toFun := inducedBase e
  invFun := inducedBase e.symm
  left_inv b := by
    change inducedBase e.symm (base (e (pack 0 b))) = b
    rw [← map_base e.symm hl hk, e.symm_apply_apply, base_pack]
  right_inv b := by
    change inducedBase e (base (e.symm (pack 0 b))) = b
    rw [← map_base e hk hl, e.apply_symm_apply, base_pack]
  map_add' := (inducedBase e).map_add

theorem map_pack_vector {k l : ZMod 5} (e : ExampleGroup k ≃* ExampleGroup l)
    (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) (v : Lattice) :
    pack (vec (e (pack v 0))) 0 = e (pack v 0) :=
  group_ext rfl (map_base_zero e hk hl rfl).symm

def vecEquiv {k l : ZMod 5} (e : ExampleGroup k ≃* ExampleGroup l)
    (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) : Lattice ≃+ Lattice where
  toFun v := vec (e (pack v 0))
  invFun v := vec (e.symm (pack v 0))
  left_inv v := by
    change vec (e.symm (pack (vec (e (pack v 0))) 0)) = v
    rw [map_pack_vector e hk hl, e.symm_apply_apply, vec_pack]
  right_inv v := by
    change vec (e (pack (vec (e.symm (pack v 0))) 0)) = v
    rw [map_pack_vector e.symm hl hk, e.apply_symm_apply, vec_pack]
  map_add' v w := by
    have h : (pack (k := k) v 0) * pack w 0 = pack (v + w) 0 :=
      group_ext (by simp) (by simp)
    change vec (e (pack (v + w) 0)) = vec (e (pack v 0)) + vec (e (pack w 0))
    rw [← h, map_mul, vec_mul, map_base_zero e hk hl (g := pack v 0) rfl, act_zero]

theorem intertwines {k l : ZMod 5} (e : ExampleGroup k ≃* ExampleGroup l)
    (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) (b : Plane) (v : Lattice) :
    vecEquiv e hk hl (act k b v) = act l (baseEquiv e hk hl b) (vecEquiv e hk hl v) := by
  have h : (pack (k := k) 0 b) * pack v 0 = pack (act k b v) 0 * pack 0 b :=
    group_ext (by simp) (by simp)
  have he := congrArg (fun x => vec (e x)) h
  simp only [map_mul, vec_mul, map_base_zero e hk hl (g := pack (act k b v) 0) rfl,
    act_zero] at he
  apply Eq.symm
  apply add_right_cancel (b := vec (e (pack 0 b)))
  exact (add_comm _ _).trans he


def shiftFixed (a : ZMod 5) : Submodule ℤ Aug where
  carrier := {v | shift a v = v}
  zero_mem' := shift_zero_vec a
  add_mem' := by
    intro v w hv hw
    change shift a v = v at hv
    change shift a w = w at hw
    change shift a (v + w) = v + w
    rw [shift_add, hv, hw]
  smul_mem' := by
    intro c v hv
    change shift a v = v at hv
    change shift a (c • v) = c • v
    rw [show shift a (c • v) = c • shift a v by rfl, hv]

def actFixed (k : ZMod 5) (b : Plane) : Submodule ℤ Lattice where
  carrier := {v | act k b v = v}
  zero_mem' := act_zero_vec k b
  add_mem' := by
    intro v w hv hw
    change act k b v = v at hv
    change act k b w = w at hw
    change act k b (v + w) = v + w
    rw [act_add, hv, hw]
  smul_mem' := by
    intro c v hv
    change act k b v = v at hv
    change act k b (c • v) = c • v
    rw [show act k b (c • v) = c • act k b v by rfl, hv]

def fixedBlocks (k : ZMod 5) (b : Plane) :
    ↥(actFixed k b) ≃ₗ[ℤ]
      (Fin 1 → ↥(shiftFixed (firstChar k b))) ×
      (Fin 2 → ↥(shiftFixed (secondChar b))) ×
      (Fin 4 → ↥(shiftFixed (thirdChar k b))) where
  toFun v :=
    (fun i => ⟨v.val.1 i, congrArg (fun w : Lattice => w.1 i) v.property⟩,
     fun i => ⟨v.val.2.1 i, congrArg (fun w : Lattice => w.2.1 i) v.property⟩,
     fun i => ⟨v.val.2.2 i, congrArg (fun w : Lattice => w.2.2 i) v.property⟩)
  invFun v :=
    ⟨(fun i => (v.1 i).val, fun i => (v.2.1 i).val, fun i => (v.2.2 i).val),
      Prod.ext (funext fun i => (v.1 i).property)
        (Prod.ext (funext fun i => (v.2.1 i).property)
          (funext fun i => (v.2.2 i).property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftRank (a : ZMod 5) :
    Module.finrank ℤ ↥(shiftFixed a) = if a = 0 then 4 else 0 := by
  by_cases ha : a = 0
  · subst a
    have htop : shiftFixed 0 = ⊤ := by
      ext v
      change shift 0 v = v ↔ True
      simp
    rw [if_pos rfl, (LinearEquiv.ofTop _ htop).finrank_eq, augCoordinates.finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  · have : Subsingleton ↥(shiftFixed a) :=
      ⟨fun v w => Subtype.ext ((shift_fixed_zero ha v.property).trans
        (shift_fixed_zero ha w.property).symm)⟩
    rw [if_neg ha, Module.finrank_zero_of_subsingleton]

def rankCode (a b c : ZMod 5) : ℕ :=
  (if a = 0 then 4 else 0) + ((if b = 0 then 8 else 0) + (if c = 0 then 16 else 0))

theorem fixedRank (k : ZMod 5) (b : Plane) :
    Module.finrank ℤ ↥(actFixed k b) =
      rankCode (firstChar k b) (secondChar b) (thirdChar k b) := by
  rw [(fixedBlocks k b).finrank_eq, Module.finrank_prod, Module.finrank_prod]
  simp [Module.finrank_pi_fintype, shiftRank, rankCode]

def fixedEquiv {k l : ZMod 5} (e : ExampleGroup k ≃* ExampleGroup l)
    (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) (b : Plane) :
    ↥(actFixed k b) ≃+ ↥(actFixed l (baseEquiv e hk hl b)) where
  toFun v := ⟨vecEquiv e hk hl v.val, by
    change act l (baseEquiv e hk hl b) (vecEquiv e hk hl v.val) = vecEquiv e hk hl v.val
    rw [← intertwines e hk hl, show act k b v.val = v.val from v.property]⟩
  invFun v := ⟨(vecEquiv e hk hl).symm v.val, by
    change act k b ((vecEquiv e hk hl).symm v.val) = (vecEquiv e hk hl).symm v.val
    apply (vecEquiv e hk hl).injective
    rw [intertwines e hk hl, AddEquiv.apply_symm_apply]
    exact v.property⟩
  left_inv v := Subtype.ext ((vecEquiv e hk hl).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((vecEquiv e hk hl).apply_symm_apply v.val)
  map_add' v w := Subtype.ext ((vecEquiv e hk hl).map_add v.val w.val)

theorem decodeRank {a b c x y z : ZMod 5} (h : rankCode a b c = rankCode x y z) :
    (a = 0 ↔ x = 0) ∧ (b = 0 ↔ y = 0) ∧ (c = 0 ↔ z = 0) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;>
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> by_cases hz : z = 0 <;>
    simp [rankCode, ha, hb, hc, hx, hy, hz] at h ⊢

theorem preservedLines {k l : ZMod 5} (e : ExampleGroup k ≃* ExampleGroup l)
    (hk : k = 1 ∨ k = 2) (hl : l = 1 ∨ l = 2) (b : Plane) :
    (firstChar k b = 0 ↔ firstChar l (baseEquiv e hk hl b) = 0) ∧
    (secondChar b = 0 ↔ secondChar (baseEquiv e hk hl b) = 0) ∧
    (thirdChar k b = 0 ↔ thirdChar l (baseEquiv e hk hl b) = 0) := by
  have h := (fixedEquiv e hk hl b).toIntLinearEquiv.finrank_eq
  rw [fixedRank, fixedRank] at h
  exact decodeRank h

theorem planeCoordinates (f : Plane ≃+ Plane) (x y : ℤ) :
    f (x, y) =
      (x * (f (1, 0)).1 + y * (f (0, 1)).1, x * (f (1, 0)).2 + y * (f (0, 1)).2) := by
  have h : (x, y) = x • ((1, 0) : Plane) + y • ((0, 1) : Plane) := by
    apply Prod.ext
    · change x = x • (1 : ℤ) + y • (0 : ℤ)
      simp
    · change y = x • (0 : ℤ) + y • (1 : ℤ)
      simp
  calc
    f (x, y) = f (x • ((1, 0) : Plane) + y • ((0, 1) : Plane)) := congrArg f h
    _ = _ := by
      rw [map_add, map_zsmul, map_zsmul]
      apply Prod.ext
      · change x • (f (1, 0)).1 + y • (f (0, 1)).1 = _
        simp
      · change x • (f (1, 0)).2 + y • (f (0, 1)).2 = _
        simp

theorem planeDet (f : Plane ≃+ Plane) :
    (f (1, 0)).1 * (f (0, 1)).2 - (f (0, 1)).1 * (f (1, 0)).2 = 1 ∨
    (f (1, 0)).1 * (f (0, 1)).2 - (f (0, 1)).1 * (f (1, 0)).2 = -1 := by
  let a := (f (1, 0)).1
  let b := (f (0, 1)).1
  let c := (f (1, 0)).2
  let d := (f (0, 1)).2
  let u := (f.symm (1, 0)).1
  let v := (f.symm (0, 1)).1
  let w := (f.symm (1, 0)).2
  let z := (f.symm (0, 1)).2
  have h₁ : (a * u + c * v, a * w + c * z) = ((1, 0) : Plane) :=
    (planeCoordinates f.symm a c).symm.trans (f.symm_apply_apply _)
  have h₂ : (b * u + d * v, b * w + d * z) = ((0, 1) : Plane) :=
    (planeCoordinates f.symm b d).symm.trans (f.symm_apply_apply _)
  have hd : (a * d - b * c) * (u * z - v * w) = 1 := by
    calc
      _ = (a * u + c * v) * (b * w + d * z) - (b * u + d * v) * (a * w + c * z) := by ring
      _ = 1 := by
        have h₁₁ : a * u + c * v = 1 := congrArg Prod.fst h₁
        have h₁₂ : a * w + c * z = 0 := congrArg Prod.snd h₁
        have h₂₁ : b * u + d * v = 0 := congrArg Prod.fst h₂
        have h₂₂ : b * w + d * z = 1 := congrArg Prod.snd h₂
        simp [h₁₁, h₁₂, h₂₁, h₂₂]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hd with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

theorem noIsomorphism : IsEmpty (ExampleGroup 1 ≃* ExampleGroup 2) := by
  constructor
  intro e
  have h₁ : (1 : ZMod 5) = 1 ∨ (1 : ZMod 5) = 2 := Or.inl rfl
  have h₂ : (2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 2 := Or.inr rfl
  let f := baseEquiv e h₁ h₂
  let a : ZMod 5 := (f (1, 0)).1
  let b : ZMod 5 := (f (0, 1)).1
  let c : ZMod 5 := (f (1, 0)).2
  let d : ZMod 5 := (f (0, 1)).2
  have hc : c = 0 := (preservedLines e h₁ h₂ (1, 0)).2.1.mp (by decide)
  have hb' : (2 : ZMod 5) * b = 0 := (preservedLines e h₁ h₂ (0, 1)).1.mp (by decide)
  have hb : b = 0 := (mul_eq_zero.mp hb').resolve_left (by decide)
  have hd' : thirdChar 2 (f (1, -1)) = 0 :=
    (preservedLines e h₁ h₂ (1, -1)).2.2.mp (by decide)
  rw [planeCoordinates f 1 (-1)] at hd'
  have hd'' : 2 * a - d = 0 := by
    simp only [thirdChar, firstChar, secondChar, one_mul, neg_one_mul, Int.cast_add,
      Int.cast_neg] at hd'
    change 2 * (a + -b) + (c + -d) = 0 at hd'
    rw [hb, hc, neg_zero, add_zero, zero_add] at hd'
    simpa only [sub_eq_add_neg] using hd'
  have hd : d = 2 * a := (sub_eq_zero.mp hd'').symm
  have hdet : a * d - b * c = 1 ∨ a * d - b * c = -1 := by
    rcases planeDet f with h | h
    · left
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_neg] using
        congrArg (fun n : ℤ => (n : ZMod 5)) h
    · right
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, Int.cast_neg] using
        congrArg (fun n : ℤ => (n : ZMod 5)) h
  rw [hb, zero_mul, sub_zero, hd] at hdet
  exact (show ∀ x : ZMod 5, ¬ (x * (2 * x) = 1 ∨ x * (2 * x) = -1) by decide) a hdet

end OMA.Mo120315

open OMA.Mo120315

theorem OMA.solution : type_of% @OMA.S_mo_120315.main := by
  exact ⟨ExampleGroup 1, ExampleGroup 2, inferInstance, inferInstance,
    modelFG 1, modelFG 2, torsionFree 1, torsionFree 2,
    virtuallyAbelian 1, virtuallyAbelian 2, noIsomorphism, ⟨stableEquiv⟩⟩
