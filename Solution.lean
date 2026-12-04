module

public import OriginalClaim

@[expose] public section

-- sprint: S75
-- Proof from factory job b28b6a204e2e459aae954422afabb0f5, checked and finalized in S75.

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_106928

namespace OMA.Mo106928

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

abbrev Stages :=
  {S : Subalgebra A B // RingHom.Smooth (algebraMap A S) ∧
    ∃ s : Finset B, Algebra.adjoin A (s : Set B) = S}

def stageDiagram : Stages (A := A) (B := B) ⥤ Under (CommRingCat.of A) where
  obj S := Under.mk (CommRingCat.ofHom (algebraMap A S.val))
  map {S T} f := Under.homMk
    (CommRingCat.ofHom (Subalgebra.inclusion (show S.val ≤ T.val from leOfHom f)).toRingHom)
    (by ext a; rfl)
  map_id := by intro S; ext a; rfl
  map_comp := by intro S T U f g; ext a; rfl

def stageLegs :
    stageDiagram (A := A) (B := B) ⟶
      (Functor.const _).obj (Under.mk (CommRingCat.ofHom (algebraMap A B))) where
  app S := Under.homMk (CommRingCat.ofHom S.val.val.toRingHom) (by ext a; rfl)
  naturality := by intro S T f; ext a; rfl

theorem stagesDirected
    (hcover : ∀ s : Finset B, ∃ S : Stages (A := A), ∀ b ∈ s, b ∈ S.val) :
    Directed (· ≤ ·) (fun S : Stages (A := A) (B := B) => S.val) := by
  classical
  intro S T
  obtain ⟨s, hs⟩ := S.prop.2
  obtain ⟨t, ht⟩ := T.prop.2
  obtain ⟨U, hU⟩ := hcover (s ∪ t)
  refine ⟨U, ?_, ?_⟩
  · change S.val ≤ U.val
    rw [← hs]
    exact Algebra.adjoin_le (fun b hb => hU b (Finset.mem_union_left t hb))
  · change T.val ≤ U.val
    rw [← ht]
    exact Algebra.adjoin_le (fun b hb => hU b (Finset.mem_union_right s hb))

theorem stagesFiltered
    (hcover : ∀ s : Finset B, ∃ S : Stages (A := A), ∀ b ∈ s, b ∈ S.val) :
    IsFiltered (Stages (A := A) (B := B)) := by
  let _ : Nonempty (Stages (A := A) (B := B)) := by
    obtain ⟨S, _⟩ := hcover ∅
    exact ⟨S⟩
  let _ : IsFilteredOrEmpty (Stages (A := A) (B := B)) :=
    { cocone_objs := by
        intro S T
        obtain ⟨U, hSU, hTU⟩ := stagesDirected hcover S T
        exact ⟨U, homOfLE hSU, homOfLE hTU, trivial⟩
      cocone_maps := fun {_ T} _ _ => ⟨T, 𝟙 T, Subsingleton.elim _ _⟩ }
  exact IsFiltered.mk

noncomputable def stageColimit
    (hcover : ∀ s : Finset B, ∃ S : Stages (A := A), ∀ b ∈ s, b ∈ S.val) :
    IsColimit (Cocone.mk _ (stageLegs (A := A) (B := B))) := by
  classical
  let J := Stages (A := A) (B := B)
  have hc : ∀ b : B, ∃ S : J, b ∈ S.val := by
    intro b
    obtain ⟨S, hS⟩ := hcover {b}
    exact ⟨S, hS b (Finset.mem_singleton_self b)⟩
  choose select hs using hc
  have hd := stagesDirected hcover
  let component (c : Cocone (stageDiagram (A := A) (B := B))) (S : J) :
      S.val →+* c.pt.right := (c.ι.app S).right.hom
  have agree : ∀ (c : Cocone (stageDiagram (A := A) (B := B)))
      {S T : J} (h : S.val ≤ T.val) (b : S.val),
      component c S b = component c T (Subalgebra.inclusion h b) := by
    intro c S T h b
    have e := c.w (homOfLE (show S ≤ T from h))
    exact (congrArg (fun g : stageDiagram.obj S ⟶ c.pt => g.right.hom b) e).symm
  let value (c : Cocone (stageDiagram (A := A) (B := B))) (b : B) : c.pt.right :=
    component c (select b) ⟨b, hs b⟩
  have value_eq (c : Cocone (stageDiagram (A := A) (B := B))) (S : J) (b : S.val) :
      value c b = component c S b := by
    obtain ⟨T, h₁, h₂⟩ := hd (select b) S
    exact (agree c h₁ _).trans (agree c h₂ b).symm
  let descend (c : Cocone (stageDiagram (A := A) (B := B))) : B →+* c.pt.right :=
    { toFun := value c
      map_zero' := by
        obtain ⟨S, _⟩ := hcover ∅
        exact (value_eq c S (0 : S.val)).trans (map_zero (component c S))
      map_one' := by
        obtain ⟨S, _⟩ := hcover ∅
        exact (value_eq c S (1 : S.val)).trans (map_one (component c S))
      map_add' := by
        intro a b
        obtain ⟨S, ha, hb⟩ := hd (select a) (select b)
        let a' : S.val := ⟨a, ha (hs a)⟩
        let b' : S.val := ⟨b, hb (hs b)⟩
        change value c (↑(a' + b')) = value c (↑a') + value c (↑b')
        rw [value_eq c S (a' + b'), value_eq c S a', value_eq c S b']
        exact map_add (component c S) a' b'
      map_mul' := by
        intro a b
        obtain ⟨S, ha, hb⟩ := hd (select a) (select b)
        let a' : S.val := ⟨a, ha (hs a)⟩
        let b' : S.val := ⟨b, hb (hs b)⟩
        change value c (↑(a' * b')) = value c (↑a') * value c (↑b')
        rw [value_eq c S (a' * b'), value_eq c S a', value_eq c S b']
        exact map_mul (component c S) a' b' }
  refine
    { desc := fun c => Under.homMk (CommRingCat.ofHom (descend c)) (by
        ext a
        obtain ⟨S, _⟩ := hcover ∅
        have h := value_eq c S (algebraMap A S.val a)
        have hw := congrArg (fun g : CommRingCat.of A ⟶ c.pt.right => g.hom a)
          (Under.w (c.ι.app S))
        exact h.trans hw)
      fac := ?_
      uniq := ?_ }
  · intro c S
    ext b
    exact value_eq c S b
  · intro c m hm
    ext b
    let S := select b
    exact congrArg (fun g : stageDiagram.obj S ⟶ c.pt => g.right.hom ⟨b, hs b⟩) (hm S)

theorem existsApproximation (I : Ideal A) (b : AdicCompletion I A) (n : ℕ) :
    ∃ a : A, AdicCompletion.eval I A n (AdicCompletion.of I A a) =
      AdicCompletion.eval I A n b := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective (I ^ n • (⊤ : Submodule A A))
    (AdicCompletion.eval I A n b)
  exact ⟨a, ha⟩

theorem reductionsEqIffDvd (q a b : A) (n : ℕ) :
    let I : Ideal A := Ideal.span {q}
    (AdicCompletion.eval I A n (AdicCompletion.of I A a) =
      AdicCompletion.eval I A n (AdicCompletion.of I A b)) ↔ q ^ n ∣ a - b := by
  dsimp only
  rw [AdicCompletion.eval_of, AdicCompletion.eval_of]
  change Submodule.Quotient.mk a = Submodule.Quotient.mk b ↔ _
  rw [Submodule.Quotient.eq]
  change a - b ∈ (Ideal.span ({q} : Set A)) ^ n • (⊤ : Ideal A) ↔ _
  rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem evalEqLower (I : Ideal A) {m n : ℕ} (hmn : m ≤ n)
    {x y : AdicCompletion I A} (h : AdicCompletion.eval I A n x =
      AdicCompletion.eval I A n y) :
    AdicCompletion.eval I A m x = AdicCompletion.eval I A m y := by
  change x.val n = y.val n at h
  change x.val m = y.val m
  rw [← x.property hmn, ← y.property hmn, h]

theorem principalKernel [IsDomain A] (q : A) (hq : q ≠ 0) (k : ℕ)
    (b : AdicCompletion (Ideal.span {q}) A)
    (hb : AdicCompletion.eval (Ideal.span {q}) A k b = 0) :
    ∃ c : AdicCompletion (Ideal.span {q}) A, b = q ^ k • c := by
  let I : Ideal A := Ideal.span {q}
  change AdicCompletion.eval I A k b = 0 at hb
  choose u hu using fun n : ℕ => existsApproximation I b (n + k)
  have hu₀ (n : ℕ) : q ^ k ∣ u n := by
    have e := evalEqLower I (show k ≤ n + k by omega) (hu n)
    have e₀ : AdicCompletion.eval I A k (AdicCompletion.of I A (u n)) =
        AdicCompletion.eval I A k (AdicCompletion.of I A 0) := by
      exact e.trans (by simp [hb])
    simpa using (reductionsEqIffDvd q (u n) 0 k).mp e₀
  choose v hv using hu₀
  have hvcomp {m n : ℕ} (h : m ≤ n) :
      AdicCompletion.eval I A m (AdicCompletion.of I A (v n)) =
        AdicCompletion.eval I A m (AdicCompletion.of I A (v m)) := by
    have e := (evalEqLower I (Nat.add_le_add_right h k) (hu n)).trans (hu m).symm
    obtain ⟨w, hw⟩ := (reductionsEqIffDvd q (u n) (u m) (m + k)).mp e
    apply (reductionsEqIffDvd q (v n) (v m) m).mpr
    refine ⟨w, mul_left_cancel₀ (pow_ne_zero k hq) ?_⟩
    calc
      q ^ k * (v n - v m) = u n - u m := by rw [hv n, hv m, mul_sub]
      _ = q ^ (m + k) * w := hw
      _ = q ^ k * (q ^ m * w) := by rw [pow_add]; ring
  let c : AdicCompletion I A :=
    ⟨fun n => (AdicCompletion.of I A (v n)).val n, by
      intro m n hmn
      rw [AdicCompletion.transitionMap_comp_eval_apply]
      exact hvcomp hmn⟩
  refine ⟨c, ?_⟩
  apply AdicCompletion.ext
  intro n
  change AdicCompletion.eval I A n b = AdicCompletion.eval I A n (q ^ k • c)
  rw [map_smul]
  change AdicCompletion.eval I A n b =
    q ^ k • AdicCompletion.eval I A n (AdicCompletion.of I A (v n))
  rw [← map_smul, ← map_smul]
  change AdicCompletion.eval I A n b =
    AdicCompletion.eval I A n (AdicCompletion.of I A (q ^ k * v n))
  rw [← hv n]
  exact (evalEqLower I (show n ≤ n + k by omega) (hu n)).symm

theorem principalApproximation [IsDomain A] (q : A) (hq : q ≠ 0) (k : ℕ)
    (b : AdicCompletion (Ideal.span {q}) A) :
    ∃ (a : A) (c : AdicCompletion (Ideal.span {q}) A),
      b = AdicCompletion.of (Ideal.span {q}) A a + q ^ k • c := by
  let I : Ideal A := Ideal.span {q}
  obtain ⟨a, ha⟩ := existsApproximation I b k
  have h : AdicCompletion.eval I A k (b - AdicCompletion.of I A a) = 0 := by
    rw [map_sub, ha, sub_self]
  obtain ⟨c, hc⟩ := principalKernel q hq k (b - AdicCompletion.of I A a) h
  exact ⟨a, c, by linear_combination hc⟩

theorem evalEqIffAlgEvalEq (I : Ideal A) (n : ℕ) (x y : AdicCompletion I A) :
    (AdicCompletion.eval I A n x = AdicCompletion.eval I A n y) ↔
      (AdicCompletion.evalₐ I n x = AdicCompletion.evalₐ I n y) := by
  have top_eq : I ^ n • (⊤ : Ideal A) = I ^ n := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  constructor
  · intro h
    rw [← AdicCompletion.factor_eval_eq_evalₐ I x top_eq.le,
      ← AdicCompletion.factor_eval_eq_evalₐ I y top_eq.le, h]
  · intro h
    rw [← AdicCompletion.factor_evalₐ_eq_eval I x top_eq.ge,
      ← AdicCompletion.factor_evalₐ_eq_eval I y top_eq.ge, h]

theorem oneAddMulUnit (q : A) (z : AdicCompletion (Ideal.span {q}) A) :
    IsUnit (1 + algebraMap A _ q * z) := by
  let I : Ideal A := Ideal.span {q}
  let B := AdicCompletion I A
  let w : B := 1 + algebraMap A B q * z
  change IsUnit w
  have invMod (n : ℕ) : ∃ v : B, (AdicCompletion.evalₐ I n) (w * v) =
      (AdicCompletion.evalₐ I n) 1 := by
    let e := AdicCompletion.evalₐ I n
    have hq : e (algebraMap A B q ^ n) = 0 := by
      rw [← (algebraMap A B).map_pow q n, e.commutes]
      change (Ideal.Quotient.mk (I ^ n)) (q ^ n) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      change q ^ n ∈ Ideal.span ({q} : Set A) ^ n
      rw [Ideal.span_singleton_pow]
      exact Ideal.subset_span (by simp)
    have hnil : IsNilpotent (e (algebraMap A B q * z)) := ⟨n, by
      rw [← map_pow, mul_pow, map_mul, hq, zero_mul]⟩
    obtain ⟨v, hv⟩ := hnil.isUnit_add_one
    obtain ⟨r, hr⟩ := AdicCompletion.surjective_evalₐ I n (↑v⁻¹)
    refine ⟨r, ?_⟩
    change e ((1 + algebraMap A B q * z) * r) = e 1
    rw [map_mul, map_add, map_one, show e r = ↑v⁻¹ from hr, add_comm, ← hv]
    exact Units.mul_inv v
  choose v hv using invMod
  have compatible {m n : ℕ} (hmn : m ≤ n) :
      AdicCompletion.eval I A m (v n) = AdicCompletion.eval I A m (v m) := by
    apply (evalEqIffAlgEvalEq I m _ _).mpr
    let e := AdicCompletion.evalₐ I m
    have hn' := evalEqLower I hmn ((evalEqIffAlgEvalEq I n (w * v n) 1).mpr (hv n))
    have hn := (evalEqIffAlgEvalEq I m (w * v n) 1).mp hn'
    change e (w * v n) = e 1 at hn
    rw [map_mul, map_one] at hn
    have hm : e (w * v m) = e 1 := hv m
    rw [map_mul, map_one] at hm
    change e (v n) = e (v m)
    calc
      e (v n) = (e w * e (v m)) * e (v n) := by rw [hm, one_mul]
      _ = (e w * e (v n)) * e (v m) := by ring
      _ = e (v m) := by rw [hn, one_mul]
  let c : B :=
    ⟨fun n => (v n).val n, by
      intro m n hmn
      rw [AdicCompletion.transitionMap_comp_eval_apply]
      exact compatible hmn⟩
  refine isUnit_iff_dvd_one.mpr ⟨c, ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  have hc := (evalEqIffAlgEvalEq I n c (v n)).mp (by rfl)
  rw [map_mul, hc, ← map_mul, hv n]

theorem dividesPowCompletion [IsDomain A] (q : A) (hq : q ≠ 0)
    (hCompare : ∀ a b : A, a ∣ b ∨ b ∣ a)
    (x : AdicCompletion (Ideal.span {q}) A) (hx : x ≠ 0) :
    ∃ n : ℕ, x ∣ algebraMap A (AdicCompletion (Ideal.span {q}) A) (q ^ n) := by
  let I : Ideal A := Ideal.span {q}
  let B := AdicCompletion I A
  have hn : ∃ n, AdicCompletion.eval I A n x ≠ 0 := by
    by_contra! h
    apply hx
    apply AdicCompletion.ext
    intro n
    exact (h n).trans ((AdicCompletion.eval I A n).map_zero).symm
  obtain ⟨n, hn⟩ := hn
  obtain ⟨a, ha⟩ := existsApproximation I x (n + 1)
  have he := evalEqLower I (Nat.le_succ n) ha
  have hqna : ¬q ^ n ∣ a := by
    intro ha'
    apply hn
    have e := (reductionsEqIffDvd q a 0 n).mpr (by simpa using ha')
    exact he.symm.trans (e.trans (by simp))
  obtain ⟨d, hd⟩ := (hCompare a (q ^ n)).resolve_right hqna
  have hz : AdicCompletion.eval I A (n + 1) (x - AdicCompletion.of I A a) = 0 := by
    rw [map_sub, ha, sub_self]
  obtain ⟨c, hc⟩ := principalKernel q hq (n + 1) (x - AdicCompletion.of I A a) hz
  have hxeq : x = algebraMap A B a * (1 + algebraMap A B q * (algebraMap A B d * c)) := by
    have hh : q ^ (n + 1) = a * (q * d) := by rw [pow_succ, hd]; ring
    rw [hh, Algebra.smul_def, map_mul, map_mul] at hc
    change x - algebraMap A B a = _ at hc
    linear_combination hc
  obtain ⟨u, hu⟩ := oneAddMulUnit q (algebraMap A B d * c)
  change (↑u : B) = 1 + algebraMap A B q * (algebraMap A B d * c) at hu
  refine ⟨n, (↑u⁻¹ : B) * algebraMap A B d, ?_⟩
  change algebraMap A B (q ^ n) = _
  calc
    algebraMap A B (q ^ n) = algebraMap A B a * algebraMap A B d := by rw [hd, map_mul]
    _ = (algebraMap A B a * (↑u : B)) * ((↑u⁻¹ : B) * algebraMap A B d) := by
      rw [mul_assoc, ← mul_assoc (↑u : B), Units.mul_inv, one_mul]
    _ = x * ((↑u⁻¹ : B) * algebraMap A B d) := by rw [hxeq, hu]

theorem moCompletionAssociate [IsDomain A] (q : A) (hq : q ≠ 0)
    (hCompare : ∀ a b : A, a ∣ b ∨ b ∣ a)
    (x : AdicCompletion (Ideal.span {q}) A) (hx : x ≠ 0) :
    ∃ (a : A) (u : (AdicCompletion (Ideal.span {q}) A)ˣ), x = algebraMap A _ a * (u : AdicCompletion (Ideal.span {q}) A) := by
  let I : Ideal A := Ideal.span {q}
  let B := AdicCompletion I A
  have hn : ∃ n, AdicCompletion.eval I A n x ≠ 0 := by
    by_contra! h
    apply hx
    apply AdicCompletion.ext
    intro n
    exact (h n).trans ((AdicCompletion.eval I A n).map_zero).symm
  obtain ⟨n, hn⟩ := hn
  obtain ⟨a, ha⟩ := existsApproximation I x (n + 1)
  have he := evalEqLower I (Nat.le_succ n) ha
  have hqna : ¬q ^ n ∣ a := by
    intro ha'
    apply hn
    have e := (reductionsEqIffDvd q a 0 n).mpr (by simpa using ha')
    exact he.symm.trans (e.trans (by simp))
  obtain ⟨d, hd⟩ := (hCompare a (q ^ n)).resolve_right hqna
  have hz : AdicCompletion.eval I A (n + 1) (x - AdicCompletion.of I A a) = 0 := by
    rw [map_sub, ha, sub_self]
  obtain ⟨c, hc⟩ := principalKernel q hq (n + 1) (x - AdicCompletion.of I A a) hz
  have hxeq : x = algebraMap A B a * (1 + algebraMap A B q * (algebraMap A B d * c)) := by
    have hh : q ^ (n + 1) = a * (q * d) := by rw [pow_succ, hd]; ring
    rw [hh, Algebra.smul_def, map_mul, map_mul] at hc
    change x - algebraMap A B a = _ at hc
    linear_combination hc
  obtain ⟨u, hu⟩ := oneAddMulUnit q (algebraMap A B d * c)
  change (↑u : B) = 1 + algebraMap A B q * (algebraMap A B d * c) at hu
  exact ⟨a, u, hxeq.trans (by rw [hu])⟩

theorem principalCompletionInj [IsDomain A] (q : A) (hq : q ≠ 0)
    (hunit : ¬IsUnit q) (hArch : ∀ a : A, a ≠ 0 → ∃ n : ℕ, a ∣ q ^ n) :
    Function.Injective (algebraMap A (AdicCompletion (Ideal.span {q}) A)) := by
  let I : Ideal A := Ideal.span {q}
  intro a b hab
  by_contra hne
  obtain ⟨n, d, hd⟩ := hArch (a - b) (sub_ne_zero.mpr hne)
  change AdicCompletion.of I A a = AdicCompletion.of I A b at hab
  have heq := congrArg (AdicCompletion.eval I A (n + 1)) hab
  obtain ⟨e, he⟩ := (reductionsEqIffDvd q a b (n + 1)).mp heq
  have hd' : q ^ n * 1 = q ^ n * (q * (e * d)) := by
    calc
      q ^ n * 1 = q ^ n := mul_one _
      _ = (a - b) * d := hd
      _ = q ^ n * (q * (e * d)) := by rw [he, pow_succ]; ring
  exact hunit (isUnit_iff_dvd_one.mpr ⟨e * d, mul_left_cancel₀ (pow_ne_zero _ hq) hd'⟩)

theorem principalCompletionDomain [IsDomain A] (q : A) (hq : q ≠ 0)
    (hCompare : ∀ a b : A, a ∣ b ∨ b ∣ a)
    (hunit : ¬IsUnit q) (hArch : ∀ a : A, a ≠ 0 → ∃ n : ℕ, a ∣ q ^ n) :
    IsDomain (AdicCompletion (Ideal.span {q}) A) := by
  let B := AdicCompletion (Ideal.span {q}) A
  have hinj : Function.Injective (algebraMap A B) := principalCompletionInj q hq hunit hArch
  let _ : Nontrivial B := hinj.nontrivial
  let _ : NoZeroDivisors B :=
    ⟨by
      intro x y heq
      by_contra! hn
      obtain ⟨m, u, hu⟩ := dividesPowCompletion q hq hCompare x hn.1
      obtain ⟨n, v, hv⟩ := dividesPowCompletion q hq hCompare y hn.2
      have hh : algebraMap A B (q ^ (m + n)) = 0 := by
        rw [pow_add, map_mul, hu, hv]
        calc
          (x * u) * (y * v) = (x * y) * (u * v) := by ring
          _ = 0 := by rw [heq, zero_mul]
      exact pow_ne_zero (m + n) hq (hinj (hh.trans (map_zero _).symm))⟩
  exact NoZeroDivisors.to_isDomain B

open Polynomial

theorem integralIffNormLeOne (p : ℕ) [Fact (Nat.Prime p)] (x : PadicAlgCl p) :
    IsIntegral (PadicInt p) x ↔ ‖x‖ ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨f, hf, he⟩ := hx
    let N : AlgebraNorm (Padic p) (PadicAlgCl p) :=
      { toFun := norm
        map_zero' := norm_zero
        add_le' := norm_add_le
        neg' := norm_neg
        mul_le' := norm_mul_le
        eq_zero_of_map_eq_zero' := fun _ h => norm_eq_zero.mp h
        smul' := norm_smul }
    let g : (Padic p)[X] := f.map (algebraMap (PadicInt p) (Padic p))
    have hg : g.Monic := hf.map _
    have hgx : Polynomial.aeval x g = 0 := by
      change Polynomial.aeval x (f.map (algebraMap (PadicInt p) (Padic p))) = 0
      rw [Polynomial.aeval_map_algebraMap]
      exact he
    have hbound : spectralValue g ≤ 1 :=
      (spectralValue_le_one_iff hg).mpr (by
        intro n
        change ‖(f.map (algebraMap (PadicInt p) (Padic p))).coeff n‖ ≤ 1
        rw [Polynomial.coeff_map]
        exact PadicInt.norm_le_one _)
    have hNpm : IsPowMul (⇑N) := by
      intro a n
      first
      | exact norm_pow a n
      | intro _
        exact norm_pow a n
    have hNna : IsNonarchimedean (⇑N) := PadicAlgCl.isNonarchimedean p
    have hh := norm_root_le_spectralValue hNpm hNna hg hgx
    exact hh.trans hbound
  · intro hx
    let f := minpoly (Padic p) x
    have hf : f.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hbound : spectralValue f ≤ 1 := by
      change spectralNorm (Padic p) (PadicAlgCl p) x ≤ 1
      rwa [PadicAlgCl.spectralNorm_eq]
    have hn := (spectralValue_le_one_iff hf).mp hbound
    have hlift : f ∈ Polynomial.lifts (algebraMap (PadicInt p) (Padic p)) :=
      (Polynomial.lifts_iff_coeff_lifts f).mpr (by
        intro n
        exact ⟨⟨f.coeff n, hn n⟩, rfl⟩)
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hginj := IsFractionRing.injective (PadicInt p) (Padic p)
    have hgm : g.Monic := by
      apply hginj
      simpa only [map_one, ← Polynomial.leadingCoeff_map_of_injective hginj, hg] using (show f.leadingCoeff = 1 from hf)
    refine ⟨g, hgm, ?_⟩
    change Polynomial.aeval x g = 0
    rw [← Polynomial.aeval_map_algebraMap (Padic p), hg]
    exact minpoly.aeval (Padic p) x

theorem padicDvdOfNormLe (p : ℕ) [Fact (Nat.Prime p)]
    (a b : integralPadicRing p) (h : ‖(b.val : PadicAlgCl p)‖ ≤ ‖(a.val : PadicAlgCl p)‖) :
    a ∣ b := by
  by_cases ha : (a.val : PadicAlgCl p) = 0
  · rw [ha, norm_zero] at h
    have hb : (b.val : PadicAlgCl p) = 0 := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    have hb' : b = 0 := Subtype.ext hb
    rw [hb']
    exact dvd_zero a
  · let c : PadicAlgCl p := b.val / a.val
    have hc : ‖c‖ ≤ 1 := by
      change ‖(b.val : PadicAlgCl p) / (a.val : PadicAlgCl p)‖ ≤ 1
      rw [norm_div, div_le_one (norm_pos_iff.mpr ha)]
      exact h
    refine ⟨⟨c, (integralIffNormLeOne p c).mpr hc⟩, Subtype.ext ?_⟩
    change (b.val : PadicAlgCl p) = (a.val : PadicAlgCl p) *
      ((b.val : PadicAlgCl p) / (a.val : PadicAlgCl p))
    field_simp

theorem padicPrimeNorm (p : ℕ) [h : Fact (Nat.Prime p)] : ‖(p : PadicAlgCl p)‖ < 1 := by
  have he : ‖(p : PadicAlgCl p)‖ = ‖(p : Padic p)‖ := by
    simpa only [map_natCast] using PadicAlgCl.norm_extends p (p : Padic p)
  rw [he, Padic.norm_p]
  have hp : (0 : ℝ) < p := by exact_mod_cast h.out.pos
  rw [← one_div, div_lt_iff₀ hp, one_mul]
  exact_mod_cast h.out.one_lt

theorem padicPrimeNonunit (p : ℕ) [Fact (Nat.Prime p)] :
    ¬IsUnit (p : integralPadicRing p) := by
  intro h
  obtain ⟨c, hc⟩ := isUnit_iff_dvd_one.mp h
  have e := congrArg (fun x : integralPadicRing p => (x.val : PadicAlgCl p)) hc
  change (1 : PadicAlgCl p) = (p : PadicAlgCl p) * (c.val : PadicAlgCl p) at e
  have hv := (integralIffNormLeOne p c.val).mp c.property
  have hl : (1 : ℝ) < 1 := calc
    1 = ‖(p : PadicAlgCl p) * (c.val : PadicAlgCl p)‖ := by rw [← e, norm_one]
    _ = ‖(p : PadicAlgCl p)‖ * ‖(c.val : PadicAlgCl p)‖ := norm_mul _ _
    _ ≤ ‖(p : PadicAlgCl p)‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact padicPrimeNorm p
  exact (lt_irrefl 1) hl

theorem padicPrimeCofinal (p : ℕ) [Fact (Nat.Prime p)]
    (a : integralPadicRing p) (ha : a ≠ 0) : ∃ n : ℕ, a ∣ (p : integralPadicRing p) ^ n := by
  have ha' : (a.val : PadicAlgCl p) ≠ 0 := fun h => ha (Subtype.ext h)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ha') (padicPrimeNorm p)
  refine ⟨n, padicDvdOfNormLe p a _ ?_⟩
  change ‖(p : PadicAlgCl p) ^ n‖ ≤ ‖(a.val : PadicAlgCl p)‖
  rw [norm_pow]
  exact hn.le

theorem padicDvdComparable (p : ℕ) [Fact (Nat.Prime p)] (a b : integralPadicRing p) :
    a ∣ b ∨ b ∣ a := by
  rcases le_total ‖(a.val : PadicAlgCl p)‖ ‖(b.val : PadicAlgCl p)‖ with h | h
  · exact Or.inr (padicDvdOfNormLe p b a h)
  · exact Or.inl (padicDvdOfNormLe p a b h)

theorem independentStage {ι : Type} [Fintype ι] {x : ι → B}
    (hx : AlgebraicIndependent A x) :
    ∃ S : Stages (A := A) (B := B), ∀ i, x i ∈ S.val := by
  classical
  let T := Algebra.adjoin A (Set.range x)
  let t : Finset B := Finset.univ.image x
  have ht : (t : Set B) = Set.range x := by
    ext b
    simp [t]
  have hT : RingHom.Smooth (algebraMap A T) := by
    rw [RingHom.smooth_algebraMap]
    let e : MvPolynomial ι A ≃ₐ[A] T := hx.aevalEquiv
    let _ : Algebra.Smooth A (MvPolynomial ι A) := by
      constructor <;> infer_instance
    exact Algebra.Smooth.of_equiv e
  refine ⟨⟨T, hT, t, ?_⟩, fun i => Algebra.subset_adjoin ⟨i, rfl⟩⟩
  rw [ht]

theorem moCoeffDvd {d : A} {f : A[X]} (h : ∀ i, d ∣ f.coeff i) :
    ∃ g : A[X], f = C d * g := by
  classical
  choose v hv using h
  refine ⟨∑ i ∈ f.support, monomial i (v i), ?_⟩
  ext i
  rw [coeff_C_mul, finsetSum_coeff]
  by_cases hi : i ∈ f.support
  · rw [Finset.sum_eq_single i]
    · simpa only [coeff_monomial, if_true] using hv i
    · intro j hj hji
      simp [coeff_monomial, hji]
    · exact fun hn => False.elim (hn hi)
  · rw [notMem_support_iff.mp hi, Finset.sum_eq_zero]
    · simp
    · intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [coeff_monomial, hji]

theorem moPolynomialCongr {R T ι : Type} [CommRing R] [CommRing T] [Algebra R T] {d : T} {f g : MvPolynomial ι R →ₐ[R] T}
    (h : ∀ i, d ∣ f (MvPolynomial.X i) - g (MvPolynomial.X i)) (r : MvPolynomial ι R) :
    d ∣ f r - g r := by
  let I : Ideal T := Ideal.span {d}
  let q := Ideal.Quotient.mkₐ R I
  have he : q.comp f = q.comp g := by
    ext i
    apply Ideal.Quotient.eq.mpr
    exact Ideal.mem_span_singleton.mpr (h i)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  exact DFunLike.congr_fun he r

theorem moTaylor {R : Type} [CommRing R] (f : R[X]) (a t : R) :
    ∃ r : R[X], f.comp (C a + C t * X) =
      C (f.eval a) + C (t * f.derivative.eval a) * X + C (t ^ 2) * r := by
  let b := f.taylor a - C (f.eval a) - C (f.derivative.eval a) * X
  have hb₀ : b.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [b, taylor_eval]
  have hb₁ : b.coeff 1 = 0 := by
    simp [b, taylor_coeff_one, coeff_sub, coeff_C]
  obtain ⟨u, hu⟩ := X_dvd_iff.mpr hb₀
  have hu₀ : u.coeff 0 = 0 := by
    rw [hu, coeff_X_mul] at hb₁
    exact hb₁
  obtain ⟨v, hv⟩ := X_dvd_iff.mpr hu₀
  have ht : f.taylor a = C (f.eval a) + C (f.derivative.eval a) * X + X * (X * v) := by
    rw [hv] at hu
    change f.taylor a - C (f.eval a) - C (f.derivative.eval a) * X = _ at hu
    linear_combination hu
  let F := compRingHom (C t * X)
  have he := congrArg F ht
  change (f.taylor a).comp (C t * X) = _ at he
  refine ⟨X ^ 2 * v.comp (C t * X), ?_⟩
  rw [taylor_apply, comp_assoc] at he
  rw [add_comp, X_comp, C_comp] at he
  rw [add_comm (C a)]
  refine he.trans ?_
  simp only [map_add, map_mul, map_pow]
  change (C _).comp _ + (C _).comp _ * X.comp _ +
    X.comp _ * (X.comp _ * v.comp _) = _
  simp only [C_comp, X_comp]
  ring

theorem moShifted {ι : Type} (f : (MvPolynomial ι A)[X]) (a : ι → A) (a₀ t : A) :
    let P := MvPolynomial ι A
    let φ := MvPolynomial.aeval (R := A) (fun i => MvPolynomial.C (a i) +
      MvPolynomial.C (t ^ 2) * (MvPolynomial.X i : P))
    let fa := f.map (MvPolynomial.aeval (R := A) a).toRingHom
    ∃ r : P[X], (f.map φ.toRingHom).comp (C (MvPolynomial.C a₀) + C (MvPolynomial.C t) * X) =
      C (MvPolynomial.C (fa.eval a₀)) +
        C (MvPolynomial.C (t * fa.derivative.eval a₀)) * X +
          C (MvPolynomial.C (t ^ 2)) * r := by
  dsimp only
  let P := MvPolynomial ι A
  let φ : P →ₐ[A] P := MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
      MvPolynomial.C (t ^ 2) * MvPolynomial.X i)
  let ψ : P →ₐ[A] A := MvPolynomial.aeval a
  let c : A →ₐ[A] P := Algebra.ofId A P
  let ψ' := c.comp ψ
  let z : P[X] := C (MvPolynomial.C a₀) + C (MvPolynomial.C t) * X
  change ∃ r : P[X], (f.map φ.toRingHom).comp z = _
  have hdiv (i : ℕ) : MvPolynomial.C (t ^ 2) ∣
      (f.map φ.toRingHom - f.map ψ'.toRingHom).coeff i := by
    rw [coeff_sub, coeff_map, coeff_map]
    apply moPolynomialCongr _ (f.coeff i)
    intro j
    change MvPolynomial.C (t^2) ∣ φ (MvPolynomial.X j) - ψ' (MvPolynomial.X j)
    have hφ : φ (MvPolynomial.X j) = MvPolynomial.C (a j) +
        MvPolynomial.C (t ^ 2) * MvPolynomial.X j :=
      MvPolynomial.aeval_X _ _
    have hψ : ψ' (MvPolynomial.X j) = MvPolynomial.C (a j) := by
      change MvPolynomial.C (ψ (MvPolynomial.X j)) = _
      rw [show ψ (MvPolynomial.X j) = a j from MvPolynomial.aeval_X _ _]
    rw [hφ, hψ, add_sub_cancel_left]
    exact dvd_mul_right _ _
  obtain ⟨v, hv⟩ := moCoeffDvd hdiv
  have hdif : f.map φ.toRingHom = f.map ψ'.toRingHom + C (MvPolynomial.C (t ^ 2)) * v := by
    linear_combination hv
  obtain ⟨w, hw⟩ := moTaylor (f.map ψ.toRingHom) a₀ t
  have he := congrArg (Polynomial.map (MvPolynomial.C : A →+* P)) hw
  rw [map_comp, map_map] at he
  change (f.map ψ'.toRingHom).comp _ = _ at he
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] at he
  refine ⟨w.map MvPolynomial.C + v.comp z, ?_⟩
  rw [hdif, add_comp, mul_comp, C_comp, show (f.map ψ'.toRingHom).comp z = _ from he]
  ring


theorem moLiftUnit {R : Type} [CommRing R] {I : Ideal R} (hI : I ^ 2 = ⊥)
    {r : R} (hr : IsUnit (Ideal.Quotient.mk I r)) : IsUnit r := by
  obtain ⟨v, hv⟩ := hr
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (↑v⁻¹ : R ⧸ I)
  have he : Ideal.Quotient.mk I (r * w) = Ideal.Quotient.mk I 1 := by
    rw [map_mul, hw, ← hv, Units.mul_inv, map_one]
  have hi := Ideal.Quotient.eq.mp he
  have hn : IsNilpotent (r * w - 1) := ⟨2, by
    apply Ideal.mem_bot.mp
    rw [pow_two, ← hI, pow_two]
    exact Ideal.mul_mem_mul hi hi⟩
  have hu := hn.isUnit_add_one
  rw [sub_add_cancel] at hu
  exact isUnit_of_mul_isUnit_left hu

noncomputable def moLocalMap {P R : Type} [CommRing P] [CommRing R] [Algebra P R]
    (f Q : P[X]) (y : R) (hy : aeval y f = 0) (hQ : IsUnit (aeval y Q)) :
    Localization.Away (AdjoinRoot.mk f Q) →ₐ[P] R := by
  let ψ := AdjoinRoot.liftAlgHom f (Algebra.ofId P R) y hy
  have he (g : P[X]) : ψ (AdjoinRoot.mk f g) = aeval y g := by
    change (AdjoinRoot.liftAlgHom f (Algebra.ofId P R) y hy) (AdjoinRoot.mk f g) = _
    exact AdjoinRoot.liftAlgHom_mk f (Algebra.ofId P R) y hy g
  have hψ : IsUnit (ψ.toRingHom (AdjoinRoot.mk f Q)) := by
    change IsUnit (ψ (AdjoinRoot.mk f Q))
    rwa [he]
  let r := IsLocalization.Away.lift (S := Localization.Away (AdjoinRoot.mk f Q))
    (AdjoinRoot.mk f Q) (g := ψ.toRingHom) hψ
  exact
    { r with
      commutes' := fun a => by
        change r ((algebraMap (AdjoinRoot f) _) (algebraMap P (AdjoinRoot f) a)) = _
        rw [show r ((algebraMap (AdjoinRoot f) _) (algebraMap P (AdjoinRoot f) a)) =
          ψ (algebraMap P (AdjoinRoot f) a) from IsLocalization.Away.lift_eq _ hψ _,
          ψ.commutes] }

theorem moLocalMap_apply {P R : Type} [CommRing P] [CommRing R] [Algebra P R]
    (f Q : P[X]) (y : R) (hy : aeval y f = 0) (hQ : IsUnit (aeval y Q))
    (g : P[X]) :
    moLocalMap f Q y hy hQ ((algebraMap (AdjoinRoot f) _) (AdjoinRoot.mk f g)) =
      aeval y g := by
  unfold moLocalMap
  dsimp only [AlgHom.coe_mk]
  rw [IsLocalization.Away.lift_eq]
  change (AdjoinRoot.liftAlgHom f (Algebra.ofId P R) y hy) (AdjoinRoot.mk f g) = _
  exact AdjoinRoot.liftAlgHom_mk f (Algebra.ofId P R) y hy g

theorem moLocalSmooth {P : Type} [CommRing P] (f Q : P[X])
    (hdiv : f.derivative ∣ Q) :
    Algebra.Smooth P (Localization.Away (AdjoinRoot.mk f Q)) := by
  let C₀ := AdjoinRoot f
  let D := Localization.Away (AdjoinRoot.mk f Q)
  let k := (IsScalarTower.toAlgHom P C₀ D).comp (AdjoinRoot.mkₐ f)
  let _ : Algebra.Smooth C₀ D := Algebra.Smooth.of_isLocalization_Away (AdjoinRoot.mk f Q)
  let _ : Algebra.FinitePresentation P C₀ := AdjoinRoot.finitePresentation f
  let _ : Algebra.FinitePresentation P D := Algebra.FinitePresentation.trans P C₀ D
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, inferInstance⟩
  intro R _ _ I hI v
  let q := Ideal.Quotient.mkₐ P I
  have hve : v.comp k = aeval (v (k X)) := by ext; simp
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (v (k X))
  have hbq : q b = v (k X) := hb
  have hqf : q (aeval b f) = 0 := by
    rw [← AlgHom.comp_apply, show q.comp (aeval b) = v.comp k from by
      rw [hve]; ext; simpa only [AlgHom.comp_apply, aeval_X] using hbq]
    have hk : k f = 0 := by
      change algebraMap C₀ D (AdjoinRoot.mk f f) = 0
      rw [AdjoinRoot.mk_eq_zero.mpr (dvd_refl _), map_zero]
    rw [AlgHom.comp_apply, hk, map_zero]
  have hQ : IsUnit (q (aeval b Q)) := by
    rw [← AlgHom.comp_apply, show q.comp (aeval b) = v.comp k from by
      rw [hve]; ext; simpa only [AlgHom.comp_apply, aeval_X] using hbq]
    exact (IsLocalization.Away.algebraMap_isUnit (S := D) (AdjoinRoot.mk f Q)).map
      v.toMonoidHom
  have hd : IsUnit (aeval b f.derivative) := by
    apply moLiftUnit hI
    change IsUnit (q (aeval b f.derivative))
    exact isUnit_of_dvd_unit (map_dvd (q.comp (aeval b)) hdiv) hQ
  obtain ⟨d, hd⟩ := hd
  let u := -(aeval b f) * (↑d⁻¹ : R)
  have hu : q u = 0 := by simp [u, hqf]
  have hu₂ : u ^ 2 = 0 := by
    have huI : u ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hu
    apply Ideal.mem_bot.mp
    rw [pow_two, ← hI, pow_two]
    exact Ideal.mul_mem_mul huI huI
  have hroot : aeval (b + u) f = 0 := by
    let F := f.map (algebraMap P R)
    have hF : F.eval b = aeval b f := by rw [aeval_def, eval₂_eq_eval_map]
    have hF' : F.derivative.eval b = aeval b f.derivative := by
      rw [aeval_def, eval₂_eq_eval_map, derivative_map]
    obtain ⟨r, hr⟩ := moTaylor F b u
    have hh := congrArg (eval (1 : R)) hr
    simp only [eval_comp, eval_add, eval_mul, eval_C, eval_X, mul_one, hu₂,
      zero_mul, add_zero, hF, hF'] at hh
    change F.eval (b + u) = _ at hh
    rw [aeval_def, eval₂_eq_eval_map]
    change F.eval (b + u) = _
    rw [hh, ← hd]
    dsimp only [u]
    calc
      aeval b f + -(aeval b f) * (↑d⁻¹ : R) * (↑d : R) =
        aeval b f + -(aeval b f) * ((↑d⁻¹ : R) * (↑d : R)) := by ring
      _ = 0 := by rw [Units.inv_mul, mul_one, add_neg_cancel]
  have hcompat : q.comp (aeval (b + u)) = v.comp k := by
    rw [hve]
    ext
    simp only [AlgHom.comp_apply, aeval_X]
    rw [map_add, hu, add_zero]
    exact hb
  have hQ' : IsUnit (aeval (b + u) Q) := by
    apply moLiftUnit hI
    change IsUnit (q (aeval (b + u) Q))
    rw [← AlgHom.comp_apply, hcompat]
    exact (IsLocalization.Away.algebraMap_isUnit (S := D) (AdjoinRoot.mk f Q)).map
      v.toMonoidHom
  refine ⟨moLocalMap f Q (b + u) hroot hQ', ?_⟩
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (.powers (AdjoinRoot.mk f Q))
  apply RingHom.ext
  intro x
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective x
  change q (moLocalMap f Q (b + u) hroot hQ' ((algebraMap C₀ D) (AdjoinRoot.mk f g))) =
    v (k g)
  rw [moLocalMap_apply, ← AlgHom.comp_apply, hcompat, AlgHom.comp_apply]


theorem moClearPolynomial {P K : Type} [CommRing P] [IsDomain P]
    [Field K] [Algebra P K] [IsFractionRing P K] (f : K[X]) :
    ∃ (d : P) (_ : d ≠ 0) (g : P[X]),
      g.map (algebraMap P K) = C (algebraMap P K d) * f := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors P) f.support f.coeff
  have he (i : ℕ) : ∃ c : P, algebraMap P K c =
      algebraMap P K (d : P) * f.coeff i := by
    by_cases hi : i ∈ f.support
    · obtain ⟨c, hc⟩ := hd i hi
      exact ⟨c, by simpa only [Algebra.smul_def] using hc⟩
    · exact ⟨0, by simp [notMem_support_iff.mp hi]⟩
  choose c hc using he
  refine ⟨d, mem_nonZeroDivisors_iff_ne_zero.mp d.property,
    ∑ i ∈ f.support, monomial i (c i), ?_⟩
  ext i
  rw [coeff_map, coeff_C_mul, finsetSum_coeff]
  by_cases hi : i ∈ f.support
  · rw [Finset.sum_eq_single i]
    · simpa only [coeff_monomial, if_true] using hc i
    · intro j hj hji
      simp [coeff_monomial, hji]
    · exact fun hn => False.elim (hn hi)
  · rw [notMem_support_iff.mp hi, Finset.sum_eq_zero]
    · simp
    · intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [coeff_monomial, hji]

theorem moTranscendence {A B ι : Type} [CommRing A] [IsDomain A]
    [CommRing B] [IsDomain B] [Algebra A B] [Finite ι]
    (hinj : Function.Injective (algebraMap A B)) (x : ι → B) :
    ∃ (κ : Type) (_ : Finite κ) (z : κ → B),
      let P := MvPolynomial κ A
      let β : P →ₐ[A] B := MvPolynomial.aeval z
      ∃ (hβ : Function.Injective β),
        let L := FractionRing B
        let K := FractionRing P
        let e : P →+* L := (algebraMap B L).comp β.toRingHom
        let ψ : K →+* L := IsFractionRing.lift (g := e)
          ((IsFractionRing.injective B L).comp hβ)
        letI : Algebra K L := ψ.toAlgebra
        ∀ i, IsAlgebraic K (algebraMap B L (x i)) := by
  classical
  let S := Algebra.adjoin A (Set.range x)
  let y (i : ι) : S := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let s : Set S := Set.range y
  have hs : Algebra.adjoin A s = ⊤ := by
    apply top_unique
    have all (b : B) (hb : b ∈ S) : (⟨b, hb⟩ : S) ∈ Algebra.adjoin A s := by
      induction hb using Algebra.adjoin_induction with
      | mem b hb =>
        obtain ⟨i, rfl⟩ := hb
        exact Algebra.subset_adjoin ⟨i, rfl⟩
      | algebraMap a => exact (Algebra.adjoin A s).algebraMap_mem a
      | add b c hb hc h₁ h₂ => exact add_mem h₁ h₂
      | mul b c hb hc h₁ h₂ => exact mul_mem h₁ h₂
    exact fun b _ => all b b.property
  letI : FaithfulSMul A S :=
    (faithfulSMul_iff_algebraMap_injective A S).mpr
      (fun a b h => hinj (congrArg (fun t : S => (t : B)) h))
  letI : Algebra.IsAlgebraic (Algebra.adjoin A s) S := ⟨fun b => by
    have hb : b ∈ Algebra.adjoin A s := by rw [hs]; trivial
    let b' : Algebra.adjoin A s := ⟨b, hb⟩
    refine ⟨X - C b', ?_, by simp [b']⟩
    intro h
    have hh := congrArg (fun f : (Algebra.adjoin A s)[X] => f.coeff 1) h
    simpa using hh⟩
  obtain ⟨t, hts, ht⟩ := exists_isTranscendenceBasis_subset (R := A) s
  have hf : t.Finite := (Set.finite_range y).subset hts
  let z : t → B := fun u => (u.val : B)
  refine ⟨t, hf.to_subtype, z, ?_⟩
  let P := MvPolynomial t A
  let L := FractionRing B
  let K := FractionRing P
  let βS : P →ₐ[A] S := MvPolynomial.aeval Subtype.val
  let β : P →ₐ[A] B := MvPolynomial.aeval z
  have hcomp : S.val.comp βS = β := by
    ext i
    change S.val (βS (MvPolynomial.X i)) = β (MvPolynomial.X i)
    exact (congrArg (fun r : S => (r : B)) (MvPolynomial.aeval_X Subtype.val i)).trans
      (MvPolynomial.aeval_X z i).symm
  have hβ : Function.Injective β := by
    rw [← hcomp]
    exact Subtype.val_injective.comp ht.1
  refine ⟨hβ, ?_⟩
  let e : P →+* L := (algebraMap B L).comp β.toRingHom
  let ψ : K →+* L := IsFractionRing.lift (g := e)
      ((IsFractionRing.injective B L).comp hβ)
  letI : Algebra K L := ψ.toAlgebra
  change ∀ i : ι, IsAlgebraic K (algebraMap B L (x i))
  intro i
  let U := Algebra.adjoin A (Set.range (Subtype.val : t → S))
  let eU : P ≃ₐ[A] U := ht.1.aevalEquiv
  letI : Algebra.IsAlgebraic U S := ht.isAlgebraic
  obtain ⟨f, hf, hfx⟩ := Algebra.IsAlgebraic.isAlgebraic (R := U) (y i)
  let j : U →+* K := (algebraMap P K).comp eU.symm.toRingHom
  have hj : Function.Injective j := (IsFractionRing.injective P K).comp eU.symm.injective
  refine ⟨f.map j, (Polynomial.map_ne_zero_iff hj).mpr hf, ?_⟩
  rw [aeval_def, eval₂_map]
  have hmaps : (algebraMap K L).comp j =
      (algebraMap B L).comp ((S.val.toRingHom).comp (algebraMap U S)) := by
    apply RingHom.ext
    intro u
    change ψ (algebraMap P K (eU.symm u)) = _
    rw [IsFractionRing.lift_algebraMap]
    change (algebraMap B L) (β (eU.symm u)) = _
    rw [← hcomp]
    exact congrArg (fun r : U => algebraMap B L (S.val (r : S))) (eU.apply_symm_apply u)
  rw [hmaps]
  let g := S.val.toRingHom
  let k := algebraMap B L
  have hzero : eval₂ (algebraMap U S) (y i) f = 0 := hfx
  calc
    _ = k (eval₂ (g.comp (algebraMap U S)) (g (y i)) f) :=
      (hom_eval₂ f (g.comp (algebraMap U S)) k (g (y i))).symm
    _ = k (g (eval₂ (algebraMap U S) (y i) f)) :=
      congrArg k (hom_eval₂ f (algebraMap U S) g (y i)).symm
    _ = 0 := by rw [hzero, map_zero, map_zero]


theorem moPrimitiveData {P B K L ι : Type} [CommRing P] [IsDomain P]
    [CommRing B] [IsDomain B] [Field K] [CharZero K] [Field L]
    [Algebra P K] [IsFractionRing P K] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Finite ι] (β : P →+* B)
    (hcomp : (algebraMap K L).comp (algebraMap P K) = (algebraMap B L).comp β)
    (hpower : ∀ b : B, b ≠ 0 → ∃ d : P, d ≠ 0 ∧ b ∣ β d)
    (x : ι → B) (halg : ∀ i, IsAlgebraic K (algebraMap B L (x i))) :
    ∃ (y : B), IsIntegral K (algebraMap B L y) ∧
      ∀ i, ∃ (d : P) (r : P[X]), β d ≠ 0 ∧ eval₂ β y r = β d * x i := by
  classical
  let xl := fun i => algebraMap B L (x i)
  let E := IntermediateField.adjoin K (Set.range xl)
  let xe (i : ι) : E := ⟨xl i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
  letI : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin (by
    rintro b ⟨i, rfl⟩
    exact (halg i).isIntegral)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K E
  obtain ⟨b, c, hc, hbc⟩ := IsFractionRing.div_surjective B (α : L)
  obtain ⟨d, hd, u, hu⟩ := hpower c (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  let y := u * b
  let dK := algebraMap P K d
  have hdK : dK ≠ 0 := fun h =>
    hd ((IsFractionRing.injective P K) (h.trans (map_zero _).symm))
  have hdmap : algebraMap K L dK = algebraMap B L (β d) :=
    DFunLike.congr_fun hcomp d
  have hcy : algebraMap B L y = algebraMap K L dK * (α : L) := by
    have hc' : algebraMap B L c ≠ 0 := fun h =>
      (mem_nonZeroDivisors_iff_ne_zero.mp hc)
        ((IsFractionRing.injective B L) (h.trans (map_zero _).symm))
    rw [hdmap, ← hbc, hu, map_mul, map_mul]
    field_simp
  let ye : E := algebraMap K E dK * α
  have hye : (ye : L) = algebraMap B L y := by simpa [ye] using hcy.symm
  have hint : IsIntegral K ye := Algebra.IsIntegral.isIntegral ye
  refine ⟨y, ?_, ?_⟩
  · rw [← hye]
    exact hint.map E.val
  intro i
  have hmem : xe i ∈ Algebra.adjoin K ({α} : Set E) := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), hα]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨g, hg⟩ := hmem
  have hpoly : aeval (algebraMap B L y) (g.comp (C dK⁻¹ * X)) = xl i := by
    rw [aeval_def, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, hcy, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ hdK, map_one, one_mul]
    exact (Polynomial.aeval_algHom_apply E.val α g).trans
      (congrArg (fun e : E => (e : L)) hg)
  obtain ⟨d', hd', r, hr⟩ := moClearPolynomial (P := P) (g.comp (C dK⁻¹ * X))
  let E' := aeval (R := K) (algebraMap B L y)
  have hh : E' (r.map (algebraMap P K)) = algebraMap K L (algebraMap P K d') * xl i := by
    rw [hr, map_mul]
    exact congrArg₂ (· * ·) (show E' (C (algebraMap P K d')) = _ from aeval_C _ _) hpoly
  have hh' : algebraMap B L (eval₂ β y r) = algebraMap B L (β d' * x i) := by
    change aeval (algebraMap B L y) (r.map (algebraMap P K)) = _ at hh
    rw [aeval_def, eval₂_map] at hh
    have hD : algebraMap K L (algebraMap P K d') = algebraMap B L (β d') :=
      DFunLike.congr_fun hcomp d'
    calc
      _ = eval₂ ((algebraMap B L).comp β) (algebraMap B L y) r :=
        hom_eval₂ r β (algebraMap B L) y
      _ = algebraMap K L (algebraMap P K d') * xl i := by
        rw [← hcomp]
        exact hh
      _ = _ := (congrArg (fun a : L => a * xl i) hD).trans
        ((algebraMap B L).map_mul _ _).symm
  refine ⟨d', r, ?_, (IsFractionRing.injective B L) hh'⟩
  intro h
  have he := DFunLike.congr_fun hcomp d'
  rw [RingHom.comp_apply, RingHom.comp_apply, h, map_zero] at he
  exact hd' ((IsFractionRing.injective P K)
    ((algebraMap K L).injective (he.trans (by simp only [map_zero]))))


theorem moAffineCoeffs {A K κ : Type} [CommRing A] [IsDomain A] [Field K]
    [Algebra (MvPolynomial κ A) K] [IsFractionRing (MvPolynomial κ A) K]
    (a : κ → A) (t : A) (ht : t ≠ 0) :
    let P := MvPolynomial κ A
    let m := algebraMap P K
    let z := fun i => (m (MvPolynomial.X i) - m (MvPolynomial.C (a i))) /
      m (MvPolynomial.C (t ^ 2))
    letI : Algebra A K := (m.comp (MvPolynomial.C : A →+* P)).toAlgebra
    let ψ : P →ₐ[A] K := MvPolynomial.aeval z
    let φ : P →ₐ[A] P := MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
      MvPolynomial.C (t ^ 2) * MvPolynomial.X i)
    Function.Injective ψ ∧ ψ.toRingHom.comp φ.toRingHom = m := by
  dsimp only
  let P := MvPolynomial κ A
  let m := algebraMap P K
  let c : A →+* K := m.comp (MvPolynomial.C : A →+* P)
  letI : Algebra A K := c.toAlgebra
  let mA : P →ₐ[A] K := ⟨m, fun _ => rfl⟩
  let z := fun i => (m (MvPolynomial.X i) - c (a i)) / c (t ^ 2)
  let ψ : P →ₐ[A] K := MvPolynomial.aeval z
  let φ : P →ₐ[A] P := MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
      MvPolynomial.C (t ^ 2) * MvPolynomial.X i)
  have hc : c (t ^ 2) ≠ 0 := by
    intro h
    have hcInj : Function.Injective c := (IsFractionRing.injective P K).comp
      (MvPolynomial.C_injective κ A)
    exact pow_ne_zero 2 ht (hcInj (h.trans (map_zero c).symm))
  have hψφ : ψ.comp φ = mA := by
    ext i
    change ψ (φ (MvPolynomial.X i)) = m (MvPolynomial.X i)
    rw [show φ (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ _, map_add,
      map_mul, show ψ (MvPolynomial.X i) = z i from MvPolynomial.aeval_X _ _,
      show ψ (MvPolynomial.C (a i)) = c (a i) from ψ.commutes _,
      show ψ (MvPolynomial.C (t ^ 2)) = c (t ^ 2) from ψ.commutes _]
    dsimp only [z]
    field_simp
    <;> ring
  have hφ : Function.Injective φ := fun x y h => (IsFractionRing.injective P K)
    ((DFunLike.congr_fun hψφ x).symm.trans
      ((congrArg ψ h).trans (DFunLike.congr_fun hψφ y)))
  let F : K →+* K := IsFractionRing.lift (g := m.comp φ.toRingHom)
    ((IsFractionRing.injective P K).comp hφ)
  have hF (v : P) : F (m v) = m (φ v) := IsFractionRing.lift_algebraMap _ _
  have hFc (v : A) : F (c v) = c v := by
    change F (m (MvPolynomial.C v)) = _
    rw [hF]
    exact congrArg m (φ.commutes v)
  let F' : K →ₐ[A] K := ⟨F, hFc⟩
  have hFψ : F'.comp ψ = mA := by
    ext i
    change F (ψ (MvPolynomial.X i)) = m (MvPolynomial.X i)
    rw [show ψ (MvPolynomial.X i) = z i from MvPolynomial.aeval_X _ _]
    dsimp only [z]
    rw [map_div₀, map_sub, hFc, hFc, hF,
      show φ (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ _, map_add, map_mul]
    change (c (a i) + c (t ^ 2) * m (MvPolynomial.X i) - c (a i)) / c (t ^ 2) = _
    field_simp
    <;> ring
  refine ⟨?_, congrArg AlgHom.toRingHom hψφ⟩
  change Function.Injective ψ
  intro x y he
  exact IsFractionRing.injective P K ((DFunLike.congr_fun hFψ x).symm.trans
    ((congrArg F he).trans (DFunLike.congr_fun hFψ y)))

theorem moLocalInjective {P R : Type} [CommRing P] [IsDomain P]
    [CommRing R] [Algebra P R] (f Q : P[X]) (y : R)
    (hy : aeval y f = 0) (hQ : IsUnit (aeval y Q))
    [Module.Flat P (Localization.Away (AdjoinRoot.mk f Q))]
    (hk : ∀ g : P[X], aeval y g = 0 → ∃ d : P, d ≠ 0 ∧ f ∣ C d * g) :
    Function.Injective (moLocalMap f Q y hy hQ) := by
  let C₀ := AdjoinRoot f
  let v := AdjoinRoot.mk f Q
  let D := Localization.Away v
  let k := (IsScalarTower.toAlgHom P C₀ D).comp (AdjoinRoot.mkₐ f)
  let ψ := moLocalMap f Q y hy hQ
  let _ : Module.IsTorsionFree P D := Module.Flat.isTorsionFree
  apply (injective_iff_map_eq_zero ψ).mpr
  intro b hb
  obtain ⟨⟨c, d⟩, h⟩ := IsLocalization.surj (Submonoid.powers v) b
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective c
  change b * algebraMap C₀ D (d : C₀) = k g at h
  have he := congrArg ψ h
  rw [map_mul, hb, zero_mul] at he
  have he' : aeval y g = 0 := (moLocalMap_apply f Q y hy hQ g).symm.trans he.symm
  obtain ⟨c, hc, hcd⟩ := hk g he'
  have hg : k (C c * g) = 0 := by
    change algebraMap C₀ D (AdjoinRoot.mk f (C c * g)) = 0
    rw [AdjoinRoot.mk_eq_zero.mpr hcd, map_zero]
  have hgc : c • k g = 0 := by
    change k ((algebraMap P P[X] c) * g) = 0 at hg
    rw [map_mul, k.commutes] at hg
    simpa [Algebra.smul_def] using hg
  have hkg : k g = 0 := (smul_eq_zero.mp hgc).resolve_left hc
  rw [hkg] at h
  obtain ⟨U, hU⟩ := IsLocalization.map_units D d
  rw [← hU] at h
  have eq := congrArg (fun z : D => z * (↑U⁻¹ : D)) h
  simpa only [mul_assoc, Units.mul_inv, mul_one, zero_mul] using eq


theorem moShiftedLinear {κ : Type} (f : (MvPolynomial κ A)[X]) (a : κ → A) (a₀ t : A) :
    let P := MvPolynomial κ A
    let φ := MvPolynomial.aeval (R := A) (fun i => MvPolynomial.C (a i) +
      MvPolynomial.C (t ^ 2) * (MvPolynomial.X i : P))
    let fa := f.map (MvPolynomial.aeval (R := A) a).toRingHom
    ∃ r : P[X], (f.map φ.toRingHom).comp (C (MvPolynomial.C a₀) + C (MvPolynomial.C t) * X) =
      C (MvPolynomial.C (fa.eval a₀)) + C (MvPolynomial.C t) * r := by
  dsimp only
  obtain ⟨r, hr⟩ := moShifted f a a₀ t
  refine ⟨C (MvPolynomial.C ((f.map (MvPolynomial.aeval a).toRingHom).derivative.eval a₀)) *
    X + C (MvPolynomial.C t) * r, ?_⟩
  rw [hr]
  simp only [map_mul, map_pow]
  ring

theorem moEvalTranslate {κ : Type} (f : (MvPolynomial κ A)[X])
    (a : κ → A) (a₀ t : A) (z z' : κ → B) (y y' : B)
    (hz : ∀ i, z i = algebraMap A B (a i) + algebraMap A B (t ^ 2) * z' i)
    (hy : y = algebraMap A B a₀ + algebraMap A B t * y') :
    let P := MvPolynomial κ A
    let φ : P →ₐ[A] P := MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
      MvPolynomial.C (t ^ 2) * MvPolynomial.X i)
    eval₂ (MvPolynomial.aeval z').toRingHom y'
      ((f.map φ.toRingHom).comp (C (MvPolynomial.C a₀) + C (MvPolynomial.C t) * X)) =
      eval₂ (MvPolynomial.aeval z).toRingHom y f := by
  dsimp only
  let P := MvPolynomial κ A
  let β := MvPolynomial.aeval (R := A) z
  let β' := MvPolynomial.aeval (R := A) z'
  let φ : P →ₐ[A] P := MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
    MvPolynomial.C (t ^ 2) * MvPolynomial.X i)
  have he : β'.comp φ = β := by
    ext i
    change β' (φ (MvPolynomial.X i)) = β (MvPolynomial.X i)
    rw [show φ (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ _, map_add,
      map_mul, show β' (MvPolynomial.X i) = z' i from MvPolynomial.aeval_X _ _,
      show β (MvPolynomial.X i) = z i from MvPolynomial.aeval_X _ _]
    rw [show β' (MvPolynomial.C (a i)) = algebraMap A B (a i) from β'.commutes _,
      show β' (MvPolynomial.C (t ^ 2)) = algebraMap A B (t ^ 2) from β'.commutes _]
    exact (hz i).symm
  rw [eval₂_comp, eval₂_map, eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X]
  change eval₂ (β'.comp φ).toRingHom (β' (MvPolynomial.C a₀) +
    β' (MvPolynomial.C t) * y') f = _
  rw [show β' (MvPolynomial.C a₀) = algebraMap A B a₀ from β'.commutes _,
    show β' (MvPolynomial.C t) = algebraMap A B t from β'.commutes _]
  rw [he, ← hy]

theorem moConstantDvd {R : Type} [CommRing R] (m : A →+* R) (e : R →+* B)
    (hm : e.comp m = algebraMap A B)
    (hreflect : ∀ d c : A, algebraMap A B d ∣ algebraMap A B c → d ∣ c)
    {d t c : A} {F r : R} (h : F = m c + m t * r) (ht : d ∣ t)
    (he : algebraMap A B d ∣ e F) : d ∣ c := by
  apply hreflect
  have hh (a : A) : e (m a) = algebraMap A B a := DFunLike.congr_fun hm a
  rw [h, map_add, map_mul, hh, hh] at he
  exact (dvd_add_left ((map_dvd (algebraMap A B) ht).mul_right _)).mp he

theorem moNormalize {R : Type} [CommRing R] (m : A →+* R) (e : R →+* B)
    (hm : e.comp m = algebraMap A B)
    (hreflect : ∀ d c : A, algebraMap A B d ∣ algebraMap A B c → d ∣ c)
    {d t c : A} {F r : R} (h : F = m c + m t * r) (ht : d ∣ t)
    (he : algebraMap A B d ∣ e F) : ∃ G : R, F = m d * G := by
  obtain ⟨c', hc⟩ := moConstantDvd m e hm hreflect h ht he
  obtain ⟨t', ht'⟩ := ht
  refine ⟨m c' + m t' * r, ?_⟩
  rw [h, hc, ht', map_mul, map_mul]
  ring


theorem moAffineKernel {P K L : Type} [CommRing P] [IsDomain P]
    [Field K] [Field L] [Algebra P K] [IsFractionRing P K] [Algebra K L]
    (f g : P[X]) (a t : K) (d c : P) (ht : t ≠ 0) (hd : d ≠ 0)
    (y y' : L) (hy : y = algebraMap K L a + algebraMap K L t * y')
    (hf : C (algebraMap P K c) * f.map (algebraMap P K) =
      C (algebraMap P K d) * (minpoly K y).comp (C a + C t * X))
    (hg : aeval y' (g.map (algebraMap P K)) = 0) :
    ∃ b : P, b ≠ 0 ∧ f ∣ C b * g := by
  let m := algebraMap P K
  let v : K[X] := C a + C t * X
  let w : K[X] := C (-(t⁻¹ * a)) + C t⁻¹ * X
  have hwv : w.comp v = X := by
    dsimp only [w, v]
    rw [add_comp, mul_comp, C_comp, C_comp, X_comp, mul_add, ← map_mul, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ ht, map_one, one_mul, ← add_assoc, ← map_add, neg_add_cancel,
      map_zero, zero_add]
  have hw : eval₂ (algebraMap K L) y w = y' := by
    dsimp only [w]
    rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, hy, mul_add,
      ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul, ← add_assoc,
      ← map_add, neg_add_cancel, map_zero, zero_add]
  have hg' : aeval y ((g.map m).comp w) = 0 := by
    rw [aeval_def, eval₂_comp, hw]
    exact hg
  obtain ⟨r, hr⟩ := minpoly.dvd K y hg'
  have he := congrArg (compRingHom v) hr
  change ((g.map m).comp w).comp v = ((minpoly K y) * r).comp v at he
  rw [comp_assoc, hwv, comp_X, mul_comp] at he
  obtain ⟨b, hb, q, hq⟩ := moClearPolynomial (P := P) (r.comp v)
  refine ⟨d * b, mul_ne_zero hd hb, ⟨C c * q, ?_⟩⟩
  apply Polynomial.map_injective _ (IsFractionRing.injective P K)
  rw [Polynomial.map_mul, Polynomial.map_C, map_mul, Polynomial.map_mul,
    Polynomial.map_mul, Polynomial.map_C, hq, he, map_mul]
  change C (m d) * C (m b) * ((minpoly K y).comp v * r.comp v) =
    f.map m * (C (m c) * (C (m b) * r.comp v))
  calc
    _ = (C (m d) * (minpoly K y).comp v) * (C (m b) * r.comp v) := by ring
    _ = _ := by
      change C (m c) * f.map m = C (m d) * (minpoly K y).comp v at hf
      rw [← hf]
      ring


theorem moRescaledKernel {κ K L : Type} [IsDomain A] [IsDomain B]
    [Field K] [Field L] [Algebra (MvPolynomial κ A) K] [IsFractionRing (MvPolynomial κ A) K]
    [Algebra B L] [IsFractionRing B L] [Algebra K L]
    (z z' : κ → B) (a : κ → A) (a₀ t d₀ : A) (ht : t ≠ 0)
    (y y' : B)
    (hz : ∀ i, z i = algebraMap A B (a i) + algebraMap A B (t ^ 2) * z' i)
    (hy : y = algebraMap A B a₀ + algebraMap A B t * y')
    (hcomp : (algebraMap K L).comp (algebraMap (MvPolynomial κ A) K) =
      (algebraMap B L).comp (MvPolynomial.aeval (R := A) z).toRingHom)
    (s : MvPolynomial κ A) (hs : s ≠ 0) (f F : (MvPolynomial κ A)[X])
    (hf : f.map (algebraMap (MvPolynomial κ A) K) =
      C (algebraMap (MvPolynomial κ A) K s) * minpoly K (algebraMap B L y))
    (hF : let P := MvPolynomial κ A
      let φ : P →ₐ[A] P := MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
        MvPolynomial.C (t ^ 2) * MvPolynomial.X i)
      (f.map φ.toRingHom).comp (C (MvPolynomial.C a₀) + C (MvPolynomial.C t) * X) =
        C (MvPolynomial.C d₀) * F) :
    ∀ g : (MvPolynomial κ A)[X], eval₂ (MvPolynomial.aeval (R := A) z').toRingHom y' g = 0 →
      ∃ b : MvPolynomial κ A, b ≠ 0 ∧ F ∣ C b * g := by
  let P := MvPolynomial κ A
  let oldAlg : Algebra P K := inferInstance
  let oldFrac : @IsFractionRing P _ K _ oldAlg := inferInstance
  let m := algebraMap P K
  let c : A →+* K := m.comp (MvPolynomial.C : A →+* P)
  let e := algebraMap K L
  let j := algebraMap B L
  let mB := algebraMap A B
  let β := MvPolynomial.aeval (R := A) z
  let β' := MvPolynomial.aeval (R := A) z'
  letI : Algebra A K := c.toAlgebra
  letI : Algebra A L := (j.comp mB).toAlgebra
  let φ : P →ₐ[A] P := MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
    MvPolynomial.C (t ^ 2) * MvPolynomial.X i)
  let ψ : P →ₐ[A] K := MvPolynomial.aeval
    (fun i => (m (MvPolynomial.X i) - c (a i)) / c (t ^ 2))
  obtain ⟨hψ, hψφ⟩ := moAffineCoeffs (K := K) a t ht
  change Function.Injective ψ at hψ
  change ψ.toRingHom.comp φ.toRingHom = m at hψφ
  have hc : ∀ x : A, e (c x) = j (mB x) := fun x =>
    (DFunLike.congr_fun hcomp (MvPolynomial.C x)).trans (congrArg j (β.commutes x))
  have hcnz : Function.Injective c := (IsFractionRing.injective P K).comp
    (MvPolynomial.C_injective κ A)
  have htK : c t ≠ 0 := fun h => ht (hcnz (h.trans (map_zero c).symm))
  let ea : K →ₐ[A] L := ⟨e, hc⟩
  let ja : B →ₐ[A] L := ⟨j, fun _ => rfl⟩
  have hmaps : ea.comp ψ = ja.comp β' := by
    ext i
    change e (ψ (MvPolynomial.X i)) = j (β' (MvPolynomial.X i))
    rw [show ψ (MvPolynomial.X i) = _ from MvPolynomial.aeval_X _ _,
      show β' (MvPolynomial.X i) = z' i from MvPolynomial.aeval_X _ _,
      map_div₀, map_sub, hc, hc]
    have hb : e (m (MvPolynomial.X i)) = j (z i) :=
      (DFunLike.congr_fun hcomp (MvPolynomial.X i)).trans
        (congrArg j (MvPolynomial.aeval_X _ _))
    rw [hb, hz i, map_add, map_mul, add_sub_cancel_left]
    have hne : j (mB (t ^ 2)) ≠ 0 := by
      rw [← hc]
      exact (_root_.map_ne_zero e).mpr (by rw [map_pow]; exact pow_ne_zero _ htK)
    exact mul_div_cancel_left₀ _ hne
  have hmaps' : e.comp ψ.toRingHom = j.comp β'.toRingHom :=
    congrArg AlgHom.toRingHom hmaps
  have hys : j y = e (c a₀) + e (c t) * j y' := by
    rw [hy, map_add, map_mul, hc, hc]
  have hφinj : Function.Injective φ := fun u v huv => (IsFractionRing.injective P K)
    ((DFunLike.congr_fun hψφ u).symm.trans
      ((congrArg ψ huv).trans (DFunLike.congr_fun hψφ v)))
  have hsφ : φ s ≠ 0 := fun h => hs (hφinj (h.trans (map_zero φ).symm))
  letI : Algebra P K := ψ.toRingHom.toAlgebra
  let _ : FaithfulSMul P K := (faithfulSMul_iff_algebraMap_injective P K).mpr hψ
  let _ : IsFractionRing P K := IsFractionRing.of_field P K (fun x => by
    obtain ⟨u, v, hv, he⟩ := @IsFractionRing.div_surjective P _ K _ oldAlg oldFrac x
    exact ⟨φ u, φ v, he.symm.trans (by
      congr 1 <;> exact (DFunLike.congr_fun hψφ _).symm)⟩)
  intro g hg
  have hgK : aeval (j y') (g.map ψ.toRingHom) = 0 := by
    rw [aeval_def, eval₂_map, hmaps', ← hom_eval₂, hg, map_zero]
  have hfK := congrArg (Polynomial.map ψ.toRingHom) hF
  change Polynomial.map ψ.toRingHom ((f.map φ.toRingHom).comp
    (C (MvPolynomial.C a₀) + C (MvPolynomial.C t) * X)) =
      Polynomial.map ψ.toRingHom (C (MvPolynomial.C d₀) * F) at hfK
  rw [map_comp, map_map, hψφ, hf, Polynomial.map_mul, Polynomial.map_C] at hfK
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C] at hfK
  rw [show ψ.toRingHom (MvPolynomial.C a₀) = c a₀ from ψ.commutes _,
    show ψ.toRingHom (MvPolynomial.C t) = c t from ψ.commutes _, mul_comp, C_comp] at hfK
  exact moAffineKernel F g (c a₀) (c t) (φ s) (MvPolynomial.C d₀) htK hsφ
    (j y) (j y') hys (by
      rw [show (algebraMap P K) (φ s) = m s from DFunLike.congr_fun hψφ s]
      exact hfK.symm) hgK


set_option maxHeartbeats 600000 in
theorem moSmoothCover {ι : Type} [Finite ι] [IsDomain A] [IsDomain B] [CharZero A]
    (q : A) (hq : q ≠ 0) (hinj : Function.Injective (algebraMap A B))
    (hArch : ∀ a : A, a ≠ 0 → ∃ n : ℕ, a ∣ q ^ n)
    (hPowers : ∀ b : B, b ≠ 0 → ∃ n : ℕ, b ∣ algebraMap A B (q ^ n))
    (hAssoc : ∀ b : B, b ≠ 0 → ∃ (a : A) (u : Bˣ), b = algebraMap A B a * (u : B))
    (hReflect : ∀ d c : A, algebraMap A B d ∣ algebraMap A B c → d ∣ c)
    (hApprox : ∀ (n : ℕ) (b : B), ∃ (a : A) (w : B),
      b = algebraMap A B a + algebraMap A B (q ^ n) * w)
    (x : ι → B) :
    ∃ S : Stages (A := A) (B := B), ∀ i, x i ∈ S.val := by
  classical
  let m := algebraMap A B
  have hnz (a : A) (ha : a ≠ 0) : m a ≠ 0 := fun h =>
    ha (hinj (h.trans (map_zero m).symm))
  -- Separate the transcendence basis from the finite separable extension.
  obtain ⟨κ, hκ, z, hβ, halg⟩ := moTranscendence hinj x
  let _ : Finite κ := hκ
  let P := MvPolynomial κ A
  let K := FractionRing P
  let L := FractionRing B
  let β := MvPolynomial.aeval (R := A) z
  let j := algebraMap B L
  let jP := algebraMap P K
  let e : P →+* L := j.comp β.toRingHom
  have he : Function.Injective e := (IsFractionRing.injective B L).comp hβ
  let eK : K →+* L := IsFractionRing.lift (g := e) he
  letI : Algebra K L := eK.toAlgebra
  have hcomp : (algebraMap K L).comp jP = j.comp β.toRingHom := by
    apply RingHom.ext
    intro a
    change eK (jP a) = e a
    exact IsFractionRing.lift_algebraMap (g := e) he a
  have hpower (b : B) (hb : b ≠ 0) : ∃ d : P, d ≠ 0 ∧ b ∣ β d := by
    obtain ⟨n, hn⟩ := hPowers b hb
    exact ⟨MvPolynomial.C (q ^ n), fun h => pow_ne_zero _ hq
      ((MvPolynomial.C_injective κ A) (h.trans (map_zero MvPolynomial.C).symm)),
      (β.commutes (q ^ n)).symm ▸ hn⟩
  let cK := jP.comp (MvPolynomial.C : A →+* P)
  have hcK : Function.Injective cK := (IsFractionRing.injective P K).comp
    (MvPolynomial.C_injective κ A)
  let _ : CharZero K := ⟨fun a b hab => by
    have hh : cK (a : A) = cK (b : A) := by simpa only [map_natCast] using hab
    exact Nat.cast_injective (hcK hh)⟩
  obtain ⟨y, hyint, hrep⟩ := moPrimitiveData β.toRingHom hcomp hpower x halg
  choose D N hD hN using hrep
  let M := minpoly K (j y)
  obtain ⟨s, hs, f, hf⟩ := moClearPolynomial (P := P) M
  have hsK : jP s ≠ 0 := fun h =>
    hs ((IsFractionRing.injective P K) (h.trans (map_zero jP).symm))
  have evalMap (r : P[X]) : j (eval₂ β.toRingHom y r) = aeval (j y) (r.map jP) := by
    rw [hom_eval₂, aeval_def, eval₂_map, hcomp]
  have hroot : eval₂ β.toRingHom y f = 0 := by
    apply IsFractionRing.injective B L
    rw [map_zero, evalMap, hf, map_mul, aeval_C, show aeval (j y) M = 0 from minpoly.aeval _ _, mul_zero]
  let Δ := eval₂ β.toRingHom y f.derivative
  have hΔ : Δ ≠ 0 := by
    have hM : M.Separable := (minpoly.irreducible hyint).separable
    have hMd : aeval (j y) M.derivative ≠ 0 :=
      hM.aeval_derivative_ne_zero (minpoly.aeval _ _)
    intro h
    have hh := congrArg j h
    change j (eval₂ β.toRingHom y f.derivative) = j 0 at hh
    rw [evalMap, ← derivative_map, hf, derivative_mul, derivative_C, zero_mul,
      zero_add, map_mul, aeval_C, map_zero] at hh
    exact mul_ne_zero ((_root_.map_ne_zero (algebraMap K L)).mpr hsK) hMd hh
  obtain ⟨d, Ud, hd⟩ := hAssoc Δ hΔ
  have hdnz : d ≠ 0 := by
    intro h
    simp [h] at hd
    exact hΔ hd
  choose dQ UQ hqQ using fun i => hAssoc (β (D i)) (hD i)
  have hdQ (i : ι) : dQ i ≠ 0 := by
    intro h
    apply hD i
    change β (D i) = 0
    rw [hqQ i, h, map_zero, zero_mul]
  letI := Fintype.ofFinite ι
  let H := d * ∏ i : ι, dQ i
  have hH : H ≠ 0 := mul_ne_zero hdnz (Finset.prod_ne_zero_iff.mpr (fun i _ => hdQ i))
  obtain ⟨k, hk⟩ := hArch H hH
  let t := q ^ k
  have ht : t ≠ 0 := pow_ne_zero _ hq
  have hdt : d ∣ t := (dvd_mul_right _ _).trans hk
  have hdQt (i : ι) : dQ i ∣ t := by
    exact (Finset.dvd_prod_of_mem dQ (Finset.mem_univ i)).trans ((dvd_mul_left _ _).trans hk)
  -- Move the basis variables at the square of the scale used for the primitive element.
  obtain ⟨a₀, y', hy⟩ := hApprox k y
  choose a z' hz using fun i => hApprox (k * 2) (z i)
  have hz' (i : κ) : z i = m (a i) + m (t ^ 2) * z' i := by
    simpa only [t, pow_mul] using hz i
  let β' := MvPolynomial.aeval (R := A) z'
  let φ : P →ₐ[A] P := MvPolynomial.aeval (fun i => MvPolynomial.C (a i) +
    MvPolynomial.C (t ^ 2) * MvPolynomial.X i)
  let v : P[X] := C (MvPolynomial.C a₀) + C (MvPolynomial.C t) * X
  let ρ (r : P[X]) := (r.map φ.toRingHom).comp v
  let E := eval₂RingHom β'.toRingHom y'
  let μ : A →+* P[X] := (C : P →+* P[X]).comp MvPolynomial.C
  have hμ : E.comp μ = m := by
    apply RingHom.ext
    intro a
    change eval₂ β'.toRingHom y' (C (MvPolynomial.C a)) = m a
    rw [eval₂_C]
    exact β'.commutes a
  have hμ' (a : A) : E (μ a) = m a := DFunLike.congr_fun hμ a
  have hρ (r : P[X]) : E (ρ r) = eval₂ β.toRingHom y r :=
    moEvalTranslate r a a₀ t z z' y y' hz' hy
  let f₀ := f.map (MvPolynomial.aeval (R := A) a).toRingHom
  obtain ⟨u, hu⟩ := moShiftedLinear f.derivative a a₀ t
  change ρ f.derivative = μ (((f.derivative).map
    (MvPolynomial.aeval (R := A) a).toRingHom).eval a₀) + μ t * u at hu
  rw [← derivative_map] at hu
  have hdivD : m d ∣ E (ρ f.derivative) := by
    rw [hρ]
    exact ⟨Ud, hd⟩
  obtain ⟨d₁, hd₁⟩ := moConstantDvd μ E hμ hReflect hu hdt hdivD
  obtain ⟨r, hr⟩ := moShifted f a a₀ t
  change ρ f = μ (f₀.eval a₀) + μ (t * f₀.derivative.eval a₀) * X + μ (t ^ 2) * r at hr
  obtain ⟨t₁, ht₁⟩ := hdt
  have hlin : ρ f = μ (f₀.eval a₀) + μ (d * t) * (μ d₁ * X + μ t₁ * r) := by
    have he : μ t = μ d * μ t₁ := (congrArg μ ht₁).trans (μ.map_mul d t₁)
    have hsq : μ (t ^ 2) = μ d * μ t * μ t₁ := by
      calc
        μ (t ^ 2) = μ t * μ t := (congrArg μ (pow_two t)).trans (μ.map_mul t t)
        _ = (μ d * μ t₁) * μ t := congrArg (· * μ t) he
        _ = _ := by ac_rfl
    have hc : μ (t * f₀.derivative.eval a₀) = μ t * (μ d * μ d₁) :=
      (μ.map_mul _ _).trans (congrArg (μ t * ·)
        ((congrArg μ hd₁).trans (μ.map_mul d d₁)))
    rw [hr, hc, hsq, μ.map_mul d t]
    ring
  have hzero : E (ρ f) = 0 := (hρ f).trans hroot
  obtain ⟨c₁, hc₁⟩ := moConstantDvd μ E hμ hReflect hlin (dvd_refl _)
    (by rw [hzero]; exact dvd_zero _)
  let F : P[X] := μ c₁ + μ d₁ * X + μ t₁ * r
  have hF : ρ f = μ (d * t) * F := by
    rw [hlin, hc₁, map_mul]
    ring
  have hFzero : E F = 0 := by
    rw [hF, map_mul, hμ'] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (hnz _ (mul_ne_zero hdnz ht))
  have hderv : v.derivative = μ t := by
    change derivative (C (MvPolynomial.C a₀) + C (MvPolynomial.C t) * X) =
      C (MvPolynomial.C t)
    simp
  have hder : E (ρ f).derivative = m t * Δ := by
    change E (derivative ((f.map φ.toRingHom).comp v)) = _
    rw [derivative_comp, hderv, map_mul, hμ', derivative_map]
    rw [show (f.derivative.map φ.toRingHom).comp v = ρ f.derivative from rfl, hρ]
  have hderF := congrArg (fun r : P[X] => E r.derivative) hF
  change E (ρ f).derivative = E (derivative (μ (d * t) * F)) at hderF
  have hμder (a : A) : (μ a).derivative = 0 := derivative_C
  rw [hder, derivative_mul, hμder, zero_mul, zero_add, map_mul, hμ', hd] at hderF
  have hFunit : E F.derivative = (Ud : B) := by
    apply mul_left_cancel₀ (hnz _ (mul_ne_zero hdnz ht))
    rw [← hderF, map_mul]
    ring
  -- Divide each numerator and denominator by the same scalar from the base ring.
  have hnorm (g : P[X]) (i : ι) (hg : m (dQ i) ∣ E (ρ g)) :
      ∃ g' : P[X], ρ g = μ (dQ i) * g' := by
    obtain ⟨r, hr⟩ := moShiftedLinear g a a₀ t
    exact moNormalize μ E hμ hReflect hr (hdQt i) hg
  have Dnorm (i : ι) : ∃ g : P[X], ρ (C (D i)) = μ (dQ i) * g := by
    apply hnorm
    rw [hρ, eval₂_C]
    exact ⟨UQ i, hqQ i⟩
  have Nnorm (i : ι) : ∃ g : P[X], ρ (N i) = μ (dQ i) * g := by
    apply hnorm
    rw [hρ, hN i]
    exact (show m (dQ i) ∣ β (D i) from ⟨UQ i, hqQ i⟩).mul_right _
  choose D' hD' using Dnorm
  choose N' hN' using Nnorm
  have hDv (i : ι) : E (D' i) = (UQ i : B) := by
    have hh := congrArg E (hD' i)
    rw [hρ, eval₂_C, map_mul, hμ'] at hh
    change β (D i) = m (dQ i) * E (D' i) at hh
    rw [hqQ i] at hh
    exact (mul_left_cancel₀ (hnz _ (hdQ i)) hh).symm
  have hNv (i : ι) : E (N' i) = (UQ i : B) * x i := by
    have hh := congrArg E (hN' i)
    rw [hρ, hN i, map_mul, hμ'] at hh
    change β (D i) * x i = m (dQ i) * E (N' i) at hh
    rw [hqQ i, mul_assoc] at hh
    exact (mul_left_cancel₀ (hnz _ (hdQ i)) hh).symm
  let Q : P[X] := F.derivative * ∏ i : ι, D' i
  have huQ : IsUnit (E Q) := by
    rw [map_mul, hFunit, map_prod]
    apply Ud.isUnit.mul
    have hu (s : Finset ι) : IsUnit (∏ i ∈ s, E (D' i)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, hDv]
        exact (UQ i).isUnit.mul ih
    exact hu Finset.univ
  let C₀ := AdjoinRoot F
  let T := Localization.Away (AdjoinRoot.mk F Q)
  letI : Algebra P B := β'.toRingHom.toAlgebra
  let _ : IsScalarTower A P B := IsScalarTower.of_algebraMap_eq' (RingHom.ext
    (fun a => (β'.commutes a).symm))
  let eT : T →ₐ[P] B := moLocalMap F Q y' hFzero huQ
  let ℓ : T →ₐ[A] B := eT.restrictScalars A
  have hker (g : P[X]) (hg : aeval y' g = 0) : ∃ b : P, b ≠ 0 ∧ F ∣ C b * g :=
    moRescaledKernel z z' a a₀ t (d * t) ht y y' hz' hy hcomp s hs f F hf hF g hg
  let _ : Algebra.Smooth P T := moLocalSmooth F Q (dvd_mul_right _ _)
  let _ : Module.Flat P T := Algebra.Smooth.flat P T
  have hinjT : Function.Injective ℓ := moLocalInjective F Q y' hFzero huQ hker
  let _ : Algebra.Smooth A P := ⟨inferInstance, inferInstance⟩
  let _ : Algebra.Smooth A T := Algebra.Smooth.comp A P T
  let S := ℓ.range
  let eS : T ≃ₐ[A] S := AlgEquiv.ofInjective ℓ hinjT
  let _ : Algebra.Smooth A S := Algebra.Smooth.of_equiv eS
  have hsS := (Subalgebra.fg_iff_finiteType S).mpr (inferInstance : Algebra.FiniteType A S)
  refine ⟨⟨S, (RingHom.smooth_algebraMap).mpr inferInstance, hsS⟩, ?_⟩
  intro i
  let kT : P[X] →ₐ[P] T := (IsScalarTower.toAlgHom P C₀ T).comp (AdjoinRoot.mkₐ F)
  have hTk (w : P[X]) : eT (kT w) = E w := moLocalMap_apply F Q y' hFzero huQ w
  have hu : IsUnit (kT (D' i)) := by
    have hdiv : D' i ∣ Q := (Finset.dvd_prod_of_mem D' (Finset.mem_univ i)).trans
      (dvd_mul_left _ _)
    have hunit : IsUnit (kT Q) := IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk F Q)
    exact isUnit_of_dvd_unit (map_dvd kT hdiv) hunit
  obtain ⟨vU, hvU⟩ := hu
  refine ⟨(↑vU⁻¹ : T) * kT (N' i), ?_⟩
  change eT ((↑vU⁻¹ : T) * kT (N' i)) = x i
  rw [map_mul, hTk, hNv, ← hDv i, ← hTk, ← hvU, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]


theorem moCompletionReflect [IsDomain A] (q d c : A) (hq : q ≠ 0)
    (hArch : ∀ a : A, a ≠ 0 → ∃ n : ℕ, a ∣ q ^ n)
    (hinj : Function.Injective
      (algebraMap A (AdicCompletion (Ideal.span {q}) A)))
    (h : algebraMap A (AdicCompletion (Ideal.span {q}) A) d ∣
      algebraMap A (AdicCompletion (Ideal.span {q}) A) c) : d ∣ c := by
  let I : Ideal A := Ideal.span {q}
  let T := AdicCompletion I A
  by_cases hd : d = 0
  · subst d
    rw [map_zero, zero_dvd_iff] at h
    exact zero_dvd_iff.mpr (hinj (h.trans (map_zero _).symm))
  obtain ⟨n, hn⟩ := hArch d hd
  obtain ⟨z, hz⟩ := h
  obtain ⟨u, v, huv⟩ := principalApproximation q hq n z
  let e := AdicCompletion.evalₐ I n
  have he : e (algebraMap A T (q ^ n)) = 0 := by
    rw [e.commutes]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change q ^ n ∈ Ideal.span ({q} : Set A) ^ n
    rw [Ideal.span_singleton_pow]
    exact Ideal.subset_span (by simp)
  have heq : e (algebraMap A T c) = e (algebraMap A T (d * u)) := by
    rw [hz, huv, Algebra.smul_def, map_mul, map_mul, map_add, map_mul, he, zero_mul,
      add_zero, map_mul]
    rfl
  rw [e.commutes, e.commutes] at heq
  have hh := Ideal.Quotient.eq.mp heq
  change c - d * u ∈ Ideal.span ({q} : Set A) ^ n at hh
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hh
  have hdc := hn.trans hh
  exact (dvd_sub_left (dvd_mul_right d u)).mp hdc


end OMA.Mo106928

theorem OMA.solution : @OMA.S_mo_106928.claim := by
  intro p hp
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let A := integralPadicRing p
  let B := completedIntegralPadicRing p
  let J := OMA.Mo106928.Stages (A := A) (B := B)
  have hp₀ : (p : A) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hCompare := OMA.Mo106928.padicDvdComparable p
  have hUnit := OMA.Mo106928.padicPrimeNonunit p
  have hArch := OMA.Mo106928.padicPrimeCofinal p
  have hInjective : Function.Injective (algebraMap A B) :=
    OMA.Mo106928.principalCompletionInj (p : A) hp₀ hUnit hArch
  let _ : IsDomain B :=
    OMA.Mo106928.principalCompletionDomain (p : A) hp₀ hCompare hUnit hArch
  have hPowers (b : B) (hb : b ≠ 0) : ∃ n : ℕ, b ∣ algebraMap A B ((p : A) ^ n) :=
    OMA.Mo106928.dividesPowCompletion (p : A) hp₀ hCompare b hb
  have hAssoc (b : B) (hb : b ≠ 0) :
      ∃ (a : A) (u : Bˣ), b = algebraMap A B a * (u : B) :=
    OMA.Mo106928.moCompletionAssociate (p : A) hp₀ hCompare b hb
  have hApprox (n : ℕ) (b : B) :
      ∃ (a : A) (c : B), b = algebraMap A B a + algebraMap A B ((p : A) ^ n) * c := by
    obtain ⟨a, c, hc⟩ := OMA.Mo106928.principalApproximation (p : A) hp₀ n b
    rw [Algebra.smul_def] at hc
    exact ⟨a, c, hc⟩
  have hReflect (d c : A) (h : algebraMap A B d ∣ algebraMap A B c) : d ∣ c :=
    OMA.Mo106928.moCompletionReflect (p : A) d c hp₀ hArch hInjective h
  have hcover : ∀ s : Finset B, ∃ S : J, ∀ b ∈ s, b ∈ S.val := by
    intro s
    obtain ⟨S, hS⟩ := OMA.Mo106928.moSmoothCover (p : A) hp₀ hInjective hArch
      hPowers hAssoc hReflect hApprox (fun b : ↥s => (b : B))
    exact ⟨S, fun b hb => hS ⟨b, hb⟩⟩
  exact ⟨J, inferInstance, OMA.Mo106928.stagesFiltered hcover,
    OMA.Mo106928.stageDiagram, (fun j => j.property.1), OMA.Mo106928.stageLegs,
    ⟨OMA.Mo106928.stageColimit hcover⟩⟩
