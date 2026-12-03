import OMAStatements.S_mo_420885

namespace OMA.Mo420885
open Finset S_mo_420885.SubsetProductTransfer
open S_mo_420885.MatrixCollisionCounts

private lemma sum_snoc {X R : Type*} [Fintype X] [AddCommMonoid R] {k : ℕ}
    (f : (Fin (k+1) → X) → R) :
    ∑ a, f a = ∑ s : X, ∑ b : Fin k → X, f (Fin.snoc b s) := by
  calc
    _ = ∑ x : X × (Fin k → X), f (Fin.snoc x.2 x.1) :=
      Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k+1) => X)).symm _ _
        (fun a => by
          change f a = f (Fin.snoc (Fin.init a) (a (Fin.last k)))
          rw [Fin.snoc_init_self])
    _ = _ := Fintype.sum_prod_type _

variable {A : Type*} [Monoid A] [DecidableEq A] [Fintype A]

omit [DecidableEq A] [Fintype A] in
private lemma word_snoc {k : ℕ} (a : Fin k → A) (s : A) (w : Fin k → Bool) (t : Bool) :
    wordProduct (Fin.snoc a s) (Fin.snoc w t) =
      if t then wordProduct a w * s else wordProduct a w := by
  simp only [wordProduct, Fin.init_snoc, Fin.snoc_last]

private lemma mult_snoc {k : ℕ} (a : Fin k → A) (s z : A) :
    S_mo_420885.SubsetProductTransfer.multiplicity (Fin.snoc a s) z = S_mo_420885.SubsetProductTransfer.multiplicity a z +
      ∑ b ∈ univ.filter (fun b : A => b * s = z), S_mo_420885.SubsetProductTransfer.multiplicity a b := by
  classical
  unfold S_mo_420885.SubsetProductTransfer.multiplicity
  rw [sum_snoc, Fintype.sum_bool]
  simp only [word_snoc, Bool.false_eq_true, if_false, if_true]
  rw [add_comm]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : wordProduct a w * s = z
  · rw [if_pos h, sum_eq_single_of_mem (wordProduct a w) (mem_filter.mpr ⟨mem_univ _, h⟩)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
  · rw [if_neg h]
    symm
    apply sum_eq_zero
    intro b hb
    have ne : wordProduct a w ≠ b := fun he => h (he.symm ▸ (mem_filter.mp hb).2)
    simp [ne]

private def profile {k : ℕ} (a : Fin k → A) : Profile A := fun z => cap (S_mo_420885.SubsetProductTransfer.multiplicity a z)

private lemma cap_add_sum {X : Type*} (s : Finset X) (f : X → ℕ) (n : ℕ) :
    min 2 (min 2 n + ∑ x ∈ s, min 2 (f x)) = min 2 (n + ∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty => simp
  | insert x s hx ih =>
    rw [sum_insert hx, sum_insert hx]
    have aux (a b : ℕ) : min 2 (a+b) = min 2 (a+min 2 b) := by omega
    rw [← add_assoc, ← add_assoc, aux (min 2 n + min 2 (f x)), aux (n + f x)]
    have hs := ih 0
    simp only [Nat.min_zero, zero_add] at hs
    rw [hs]
    omega

private lemma profile_snoc {k : ℕ} (a : Fin k → A) (s : A) :
    profile (Fin.snoc a s) = advance (profile a) s := by
  funext z
  apply Fin.ext
  change min 2 (S_mo_420885.SubsetProductTransfer.multiplicity (Fin.snoc a s) z) = min 2 (min 2 (S_mo_420885.SubsetProductTransfer.multiplicity a z) +
    ∑ b ∈ univ.filter (fun b : A => b * s = z), min 2 (S_mo_420885.SubsetProductTransfer.multiplicity a b))
  rw [mult_snoc, cap_add_sum]

omit [Fintype A] in
private lemma profile_zero (a : Fin 0 → A) : profile a = empty A := by
  funext z
  apply Fin.ext
  by_cases h : z = 1 <;> simp [profile, cap, empty,
    S_mo_420885.SubsetProductTransfer.multiplicity, wordProduct, h, eq_comm]

private lemma hits_profile {k : ℕ} (a : Fin k → A) : hits a = stateHits (profile a) := by
  unfold hits stateHits
  congr 1
  ext z
  simp only [mem_filter, mem_univ, true_and, profile, Fin.ext_iff]
  change 2 ≤ S_mo_420885.SubsetProductTransfer.multiplicity a z ↔ min 2 (S_mo_420885.SubsetProductTransfer.multiplicity a z) = 2
  omega

private lemma sum_nat_smul {X R : Type*} [AddCommMonoid R] (s : Finset X)
    (g : X → ℕ) (r : R) : (∑ x ∈ s, g x) • r = ∑ x ∈ s, g x • r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [sum_insert hx, add_nsmul, ih]

private lemma transfer_sum {R : Type*} [AddCommMonoid R]
    (k : ℕ) (f : Profile A → R) :
    ∑ a : Fin k → A, f (profile a) = ∑ c : Profile A, weight k c • f c := by
  classical
  induction k generalizing f with
  | zero =>
    simp only [profile_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, pow_zero, one_nsmul, weight]
    rw [Finset.sum_eq_single (empty A)]
    · simp
    · intro b _ h
      simp [Ne.symm h]
    · simp
  | succ k ih =>
    simp only [sum_snoc (k := k) (fun a : Fin (k+1) → A => f (profile a)), profile_snoc]
    calc
      _ = ∑ s : A, ∑ b : Profile A, weight k b • f (advance b s) :=
        Finset.sum_congr rfl (fun s _ => ih (fun c => f (advance c s)))
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [weight, sum_nat_smul]
        rw [Finset.sum_comm (s := (univ : Finset (Profile A))) (t := univ)
          (f := fun c b => (weight k b * transition b c) • f c)]
        apply Finset.sum_congr rfl
        intro b _
        simp only [mul_nsmul, transition, sum_nat_smul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro s _
        rw [Finset.sum_eq_single (advance b s)]
        · simp
        · intro c _ h
          simp [Ne.symm h]
        · simp


omit [Fintype A] in
private lemma word_single {k : ℕ} (a : Fin k → A) (i : Fin k) :
    wordProduct a (fun j => decide (j = i)) = a i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.lastCases ?_ (fun p => ?_) i
    · have h (w : Fin k → Bool) (hw : ∀ j, w j = false) :
          wordProduct (Fin.init a) w = 1 := by
        have hgen : ∀ (k : ℕ) (b : Fin k → A), wordProduct b (fun _ => false) = 1 := by
          intro k
          induction k with
          | zero => intro; rfl
          | succ k ih =>
            intro b
            rw [wordProduct]
            exact ih (Fin.init b)
        rw [show w = (fun _ => false) from funext hw]
        exact hgen _ _
      rw [wordProduct]
      simp only [decide_true, if_true]
      rw [h _ (fun j => by simp [Fin.init, Fin.castSucc_ne_last]), one_mul]
    · rw [wordProduct]
      have hlast : Fin.last k ≠ p.castSucc := Ne.symm (Fin.castSucc_ne_last p)
      simp only [hlast, decide_false, Bool.false_eq_true, if_false]
      have hw : Fin.init (fun j => decide (j = p.castSucc)) =
          (fun j => decide (j = p)) := by
        funext j
        simp [Fin.init, Fin.castSucc_inj]
      rw [hw]
      exact ih (Fin.init a) p

omit [DecidableEq A] [Fintype A] in
private lemma word_change_identity {k : ℕ} (a : Fin k → A) (u v : Fin k → Bool)
    (h : ∀ i, u i ≠ v i → a i = 1) :
    wordProduct a u = wordProduct a v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [wordProduct, wordProduct, ih (Fin.init a) (Fin.init u) (Fin.init v) (fun i => h i.castSucc)]
    by_cases he : u (Fin.last k) = v (Fin.last k)
    · rw [he]
    · simp [h _ he]

private lemma hits_full {k : ℕ} (a : Fin k → A) (h : Function.Surjective a) :
    hits a = Fintype.card A := by
  classical
  unfold hits
  suffices univ.filter (fun z : A => 2 ≤ S_mo_420885.SubsetProductTransfer.multiplicity a z) = univ by rw [this, card_univ]
  apply filter_eq_self.mpr
  intro z _
  obtain ⟨i, hi⟩ := h z
  obtain ⟨j, hj⟩ := h 1
  let u : Fin k → Bool := fun l => decide (l = i)
  let v : Fin k → Bool := fun l => if l = j then !u l else u l
  have huv : u ≠ v := by
    intro he
    have hh := congrFun he j
    cases hval : u j <;> simp [v, hval] at hh
  have hu : wordProduct a u = z := (word_single a i).trans hi
  have hv : wordProduct a v = z := by
    rw [← hu]
    apply word_change_identity
    intro l hl
    by_cases he : l = j
    · simpa [he] using hj
    · exact (hl (by simp [v, he])).elim
  unfold S_mo_420885.SubsetProductTransfer.multiplicity
  rw [← card_filter]
  exact (show 2 = #({u,v} : Finset (Fin k → Bool)) by simp [huv]).le.trans
    (card_le_card (by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [hu, hv]))

private lemma missing_count {k : ℕ} (z : A) :
    #{a : Fin k → A | ∀ i, a i ≠ z} = (Fintype.card A - 1)^k := by
  classical
  let e : {a : Fin k → A // ∀ i, a i ≠ z} ≃ (Fin k → {x : A // x ≠ z}) :=
    ⟨fun a i => ⟨a.val i, a.property i⟩,
      fun v => ⟨fun i => (v i).val, fun i => (v i).property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
  rw [Fintype.card_subtype]
  congr 1
  rw [filter_not, card_sdiff, inter_univ, card_univ]
  have h : univ.filter (fun x : A => x = z) = {z} := by ext x; simp
  rw [h, card_singleton]

private lemma coupon_bound {k : ℕ} :
    (#{a : Fin k → A | hits a < Fintype.card A} : ℚ) / (Fintype.card A)^k ≤
      (Fintype.card A : ℚ)*(1-1/(Fintype.card A : ℚ))^k := by
  classical
  have hsub : (univ.filter (fun a : Fin k → A => hits a < Fintype.card A)) ⊆
      (univ : Finset A).biUnion (fun z => {a : Fin k → A | ∀ i, a i ≠ z}) := by
    intro a ha
    have h : ¬ Function.Surjective a := by
      intro hh
      have hh' := (mem_filter.mp ha).2
      rw [hits_full a hh] at hh'
      exact (Nat.lt_irrefl _) hh' 
    simp only [Function.Surjective, not_forall, not_exists] at h
    obtain ⟨z, hz⟩ := h
    exact mem_biUnion.mpr ⟨z, mem_univ _, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  have h := (card_le_card hsub).trans card_biUnion_le
  simp only [missing_count, sum_const_nat, card_univ] at h
  have hc : 0 < Fintype.card A := Fintype.card_pos
  have hp : (0 : ℚ) < Fintype.card A := by exact_mod_cast hc
  apply (div_le_iff₀ (pow_pos hp k)).mpr
  rw [mul_assoc, ← mul_pow]
  have hr : (1 - 1 / (Fintype.card A : ℚ)) * (Fintype.card A : ℚ) =
      ((Fintype.card A - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    field_simp
  rw [hr]
  exact_mod_cast h

private lemma group_pair {H : Type*} [Group H] [Fintype H] [DecidableEq H]
    {k : ℕ} (u v : Fin k → Bool) (hne : u ≠ v) :
    S_mo_420885.SubsetGroup.pairMatches (G := H) u v * Fintype.card H =
      Fintype.card H ^ k := by
  classical
  induction k with
  | zero => exact (hne (Subsingleton.elim _ _)).elim
  | succ k ih =>
    let U := Fin.init u
    let V := Fin.init v
    let p := u (Fin.last k)
    let q := v (Fin.last k)
    have hu : Fin.snoc U p = u := Fin.snoc_init_self _
    have hv : Fin.snoc V q = v := Fin.snoc_init_self _
    have hsum : S_mo_420885.SubsetGroup.pairMatches (G := H) u v =
        ∑ x : H, ∑ a : Fin k → H,
          if (if p then wordProduct a U * x else wordProduct a U) =
            (if q then wordProduct a V * x else wordProduct a V) then 1 else 0 := by
      unfold S_mo_420885.SubsetGroup.pairMatches
      rw [sum_snoc]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro a _
      rw [← word_snoc, ← word_snoc, hu, hv]
    rw [hsum, pow_succ]
    have hsame (he : p = q) :
        (∑ x : H, ∑ a : Fin k → H,
          if (if p then wordProduct a U * x else wordProduct a U) =
            (if q then wordProduct a V * x else wordProduct a V) then 1 else 0) =
          Fintype.card H * S_mo_420885.SubsetGroup.pairMatches (G := H) U V := by
      rw [← he]
      cases p <;> simp [S_mo_420885.SubsetGroup.pairMatches]
    by_cases he : p = q
    · have hn : U ≠ V := by intro hh; exact hne (hu.symm.trans (by rw [hh, he, hv]))
      rw [hsame he, mul_assoc, ih U V hn, mul_comm]
    · rw [sum_comm]
      have hs (a : Fin k → H) :
          (∑ x : H,
            if (if p then wordProduct a U * x else wordProduct a U) =
              (if q then wordProduct a V * x else wordProduct a V) then (1 : ℕ) else 0) = 1 := by
        have hex (l r : H) :
            (∑ x : H, if l * x = r then (1 : ℕ) else 0) = 1 := by
          have heq (x : H) : l * x = r ↔ x = l⁻¹ * r := by
            rw [eq_inv_mul_iff_mul_eq]
          simp [heq]
        cases hp : p <;> cases hq : q
        · exact (he (hp.trans hq.symm)).elim
        · simpa only [Bool.false_eq_true, if_false, if_true, @eq_comm H (wordProduct a U)]
            using hex (wordProduct a V) (wordProduct a U)
        · exact hex (wordProduct a U) (wordProduct a V)
        · exact (he (hp.trans hq.symm)).elim
      simp [hs]

end OMA.Mo420885

namespace OMA.Mo420885
open Finset S_mo_420885.MatrixCollisionCounts
open scoped Classical

private lemma sum_cons {X R : Type*} [Fintype X] [AddCommMonoid R] {k : ℕ}
    (f : (Fin (k+1) → X) → R) :
    ∑ a, f a = ∑ s : X, ∑ b : Fin k → X, f (Fin.cons s b) := by
  calc
    _ = ∑ x : X × (Fin k → X), f (Fin.cons x.1 x.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (k+1) => X)).symm _ _
        (fun a => by
          change f a = f (Fin.cons (a 0) (Fin.tail a))
          rw [Fin.cons_self_tail])
    _ = _ := Fintype.sum_prod_type _

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

private lemma finrank_sup_line (S : Submodule F (Fin n → F)) (x : Fin n → F) :
    Module.finrank F ↥(S ⊔ F ∙ x) =
      if x ∈ S then Module.finrank F S else Module.finrank F S + 1 := by
  classical
  split_ifs with hx
  · rw [show S ⊔ F ∙ x = S from sup_eq_left.mpr (Submodule.span_le.mpr (by simpa using hx))]
  · have hd : Disjoint S (F ∙ x) := Submodule.disjoint_span_singleton.mpr (fun h => False.elim (hx h))
    have hr := Submodule.finrank_sup_add_finrank_inf_eq S (F ∙ x)
    rw [hd.eq_bot, finrank_bot, add_zero, finrank_span_singleton] at hr
    · exact hr
    · rintro rfl
      exact hx (zero_mem S)

private lemma span_weight (g : ℕ → ℕ) (t : ℕ) (S : Submodule F (Fin n → F)) :
    ∑ v : Fin t → (Fin n → F),
        g (Module.finrank F ↥(S ⊔ Submodule.span F (Set.range v))) =
      rankRec (Fintype.card F) n g t (Module.finrank F S) := by
  classical
  induction t generalizing S with
  | zero =>
    rw [rankRec]
    calc
      _ = ∑ _v : Fin 0 → Fin n → F, g (Module.finrank F S) := by
        apply sum_congr rfl
        intro v _
        have h : Set.range v = ∅ := by ext x; simp
        have hS : S ⊔ Submodule.span F (Set.range v) = S := by rw [h, Submodule.span_empty, sup_bot_eq]
        exact congrArg (fun T : Submodule F (Fin n → F) => g (Module.finrank F T)) hS
      _ = _ := by simp
  | succ t ih =>
    rw [sum_cons (fun v : Fin (t+1) → (Fin n → F) =>
      g (Module.finrank F ↥(S ⊔ Submodule.span F (Set.range v)))), rankRec]
    have hspan (x : Fin n → F) (v : Fin t → (Fin n → F)) :
        S ⊔ Submodule.span F (Set.range (Fin.cons x v)) =
          (S ⊔ F ∙ x) ⊔ Submodule.span F (Set.range v) := by
      rw [Fin.range_cons, Submodule.span_insert, sup_assoc]
    have hs (x : Fin n → F) :
        (∑ v : Fin t → (Fin n → F),
          g (Module.finrank F ↥(S ⊔ Submodule.span F (Set.range (Fin.cons x v))))) =
          rankRec (Fintype.card F) n g t
            (if x ∈ S then Module.finrank F S else Module.finrank F S + 1) := by
      rw [← finrank_sup_line S x, ← ih (S ⊔ F ∙ x)]
      exact sum_congr rfl (fun v _ =>
        congrArg (fun T : Submodule F (Fin n → F) => g (Module.finrank F T)) (hspan x v))
    simp only [hs]

    rw [← sum_filter_add_sum_filter_not univ (fun x : Fin n → F => x ∈ S)]
    have hc : #{x ∈ (univ : Finset (Fin n → F)) | x ∈ S} =
        Fintype.card F ^ Module.finrank F S := by
      rw [← Fintype.card_subtype]
      exact Module.card_eq_pow_finrank (K := F)
    have hnc : #{x ∈ (univ : Finset (Fin n → F)) | x ∉ S} =
        Fintype.card F ^ n - Fintype.card F ^ Module.finrank F S := by
      rw [filter_not, card_sdiff, inter_univ, hc, card_univ, Fintype.card_fun, Fintype.card_fin]
    have hy : (∑ x ∈ univ.filter (fun x : Fin n → F => x ∈ S),
        rankRec (Fintype.card F) n g t
          (if x ∈ S then Module.finrank F S else Module.finrank F S + 1)) =
          #{x ∈ (univ : Finset (Fin n → F)) | x ∈ S} *
            rankRec (Fintype.card F) n g t (Module.finrank F S) := by
      apply sum_const_nat
      intro x hx
      rw [if_pos (mem_filter.mp hx).2]
    have hn : (∑ x ∈ univ.filter (fun x : Fin n → F => x ∉ S),
        rankRec (Fintype.card F) n g t
          (if x ∈ S then Module.finrank F S else Module.finrank F S + 1)) =
          #{x ∈ (univ : Finset (Fin n → F)) | x ∉ S} *
            rankRec (Fintype.card F) n g t (Module.finrank F S + 1) := by
      apply sum_const_nat
      intro x hx
      rw [if_neg (mem_filter.mp hx).2]
    rw [hy, hn, hc, hnc]

private lemma matrix_rank_weight (g : ℕ → ℕ) :
    ∑ a : Mat F n, g (Module.finrank F (LinearMap.range (Matrix.toLin' a))) =
      rankRec (Fintype.card F) n g n 0 := by
  let e : Mat F n ≃ (Fin n → Fin n → F) :=
    ⟨Matrix.col, fun v i j => v j i, fun _ => rfl, fun _ => rfl⟩
  have h := span_weight (F := F) (n := n) g n ⊥
  simp only [finrank_bot] at h
  rw [← h]
  apply Fintype.sum_equiv e
  intro a
  rw [Matrix.range_toLin']
  change _ = g (Module.finrank F ↥(⊥ ⊔ Submodule.span F (Set.range a.col)))
  congr 1
  exact congrArg (fun S : Submodule F (Fin n → F) => Module.finrank F S) (bot_sup_eq _).symm

private def zeroPartnerEquiv (a : Mat F n) :
    {b : Mat F n // a * b = 0} ≃ (Fin n → (Matrix.toLin' a).ker) where
  toFun b j := ⟨b.val.col j, by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply]
    funext i
    exact congrFun (congrFun b.property i) j⟩
  invFun v := ⟨fun i j => (v j).val i, by
    ext i j
    exact congrFun (LinearMap.mem_ker.mp (v j).property) i⟩
  left_inv b := by ext i j; rfl
  right_inv v := by funext j; apply Subtype.ext; rfl

private lemma zero_partner_count (a : Mat F n) :
    Nat.card {b : Mat F n // a * b = 0} =
      Fintype.card F ^ (n * (n - Module.finrank F (LinearMap.range (Matrix.toLin' a)))) := by
  classical
  rw [Nat.card_congr (zeroPartnerEquiv a), Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Module.card_eq_pow_finrank (K := F), ← pow_mul, Nat.mul_comm]
  congr 2
  have h := (Matrix.toLin' a).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at h
  omega

private lemma zero_pair_count :
    T F n = rankRec (Fintype.card F) n (fun r => Fintype.card F^(n*(n-r))) n 0 := by
  classical
  let e : ZeroPairs (Mat F n) ≃ (Σ a : Mat F n, {b : Mat F n // a * b = 0}) :=
    ⟨fun p => ⟨p.val.1, p.val.2, p.property⟩,
      fun p => ⟨(p.1, p.2.val), p.2.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [T, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hp (a : Mat F n) : Fintype.card {b : Mat F n // a * b = 0} =
      Fintype.card F ^ (n * (n - Module.finrank F (LinearMap.range (Matrix.toLin' a)))) :=
    Nat.card_eq_fintype_card.symm.trans (zero_partner_count a)
  simp only [hp]
  exact matrix_rank_weight (F := F) (n := n) (fun r => Fintype.card F ^ (n * (n-r)))

private lemma isUnit_matrix_iff (a : Mat F n) :
    IsUnit a ↔ Module.finrank F (LinearMap.range (Matrix.toLin' a)) = n := by
  have he : IsUnit a ↔ IsUnit (Matrix.toLin' a) := by
    let e := Matrix.toLinAlgEquiv' (R := F) (n := Fin n)
    change IsUnit a ↔ IsUnit (e a)
    constructor
    · intro h
      exact h.map e.toAlgHom.toMonoidHom
    · intro h
      have h' : IsUnit (e.symm (e a)) := h.map e.symm.toAlgHom.toMonoidHom
      simpa only [e.symm_apply_apply] using h' 
  rw [he, LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot,
    LinearMap.injective_iff_surjective, ← LinearMap.range_eq_top]
  constructor
  · intro h
    rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin]
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rwa [Module.finrank_pi, Fintype.card_fin]

private lemma full_rank_zero (q n t r : ℕ) (h : r+t < n) :
    rankRec q n (fun z => if z = n then 1 else 0) t r = 0 := by
  induction t generalizing r with
  | zero => simp [rankRec, show r ≠ n by omega]
  | succ t ih => simp [rankRec, ih r (by omega), ih (r+1) (by omega)]

private lemma full_rank_product (q n t r : ℕ) (h : r+t = n) :
    rankRec q n (fun z => if z = n then 1 else 0) t r =
      ∏ j : Fin t, (q ^ n - q ^ (r + j.val)) := by
  induction t generalizing r with
  | zero => simp [rankRec, show r = n by omega]
  | succ t ih =>
    rw [rankRec, full_rank_zero q n t r (by omega), ih (r+1) (by omega),
      mul_zero, zero_add, Fin.prod_univ_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ, Nat.add_right_comm r 1]
    congr 1

private lemma unit_count :
    G F n = ∏ j : Fin n, (Fintype.card F ^ n - Fintype.card F ^ j.val) := by
  classical
  let e : (Mat F n)ˣ ≃ {a : Mat F n // IsUnit a} :=
    { toFun := fun u => ⟨↑u, u.isUnit⟩
      invFun := fun a => a.property.unit
      left_inv := fun u => Units.ext (by simp)
      right_inv := fun a => Subtype.ext (by simp) }
  rw [G, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  simp only [isUnit_matrix_iff]
  rw [matrix_rank_weight (F := F) (n := n) (fun r => if r = n then 1 else 0),
    full_rank_product _ _ _ _ (zero_add n)]
  simp

end OMA.Mo420885

namespace OMA.Mo420885

open Finset S_mo_420885.SubsetProductTransfer S_mo_420885.MatrixCollisionCounts
open scoped Classical

private def twoWords {A : Type*} (p : A × A) : Fin 2 → A :=
  Fin.snoc (Fin.snoc Fin.elim0 p.1) p.2

private def twoEquiv (A : Type*) : (A × A) ≃ (Fin 2 → A) where
  toFun := twoWords
  invFun a := (a 0, a 1)
  left_inv p := rfl
  right_inv a := by
    funext j
    fin_cases j <;> rfl

private def ind (p : Prop) [Decidable p] : ℚ := if p then 1 else 0

private lemma sum_ind_count {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    ∑ x, ind (p x) = (Nat.card {x // p x} : ℚ) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  push_cast
  apply sum_congr rfl
  intro x _
  by_cases h : p x <;> simp [h, ind]

section
variable {A : Type*} [Monoid A] [DecidableEq A] [Fintype A]

private lemma mult_two (p : A × A) (z : A) :
    S_mo_420885.SubsetProductTransfer.multiplicity (twoWords p) z =
      (if 1 = z then 1 else 0) + (if p.1 = z then 1 else 0) +
      (if p.2 = z then 1 else 0) + (if p.1*p.2 = z then 1 else 0) := by
  have hw (w : Bool × Bool) : wordProduct (twoWords p) (twoWords w) =
      if w.2 then (if w.1 then p.1 else 1) * p.2 else (if w.1 then p.1 else 1) := by
    unfold twoWords
    rw [word_snoc, word_snoc]
    simp [wordProduct, one_mul]
  unfold S_mo_420885.SubsetProductTransfer.multiplicity
  calc
    _ = ∑ w : Bool × Bool, (if wordProduct (twoWords p) (twoWords w) = z then 1 else 0) :=
      Fintype.sum_equiv (twoEquiv Bool).symm _ _ (by
        intro w
        change (if wordProduct (twoWords p) w = z then 1 else 0) =
          if wordProduct (twoWords p) (twoEquiv Bool ((twoEquiv Bool).symm w)) = z then 1 else 0
        rw [Equiv.apply_symm_apply])
    _ = _ := by
      simp only [hw, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, if_false,
        if_true, one_mul, add_comm, add_left_comm]

private lemma hits_two (p : A × A) :
    (hits (twoWords p) : ℚ) =
      ind (p.1 = 1 ∨ p.2 = 1 ∨ p.1*p.2 = 1) +
      ind (p.1 ≠ 1 ∧ (p.1 = p.2 ∨ p.1*p.2 = p.1)) +
      ind (p.2 ≠ 1 ∧ p.2 ≠ p.1 ∧ p.1*p.2 = p.2) := by
  classical
  rcases p with ⟨a,b⟩
  let c := a*b
  have pointwise (z : A) :
      ind (2 ≤ S_mo_420885.SubsetProductTransfer.multiplicity (twoWords (a,b)) z) =
        (if z = 1 then ind (a = 1 ∨ b = 1 ∨ c = 1) else 0) +
        (if z = a then ind (a ≠ 1 ∧ (a = b ∨ c = a)) else 0) +
        (if z = b then ind (b ≠ 1 ∧ b ≠ a ∧ c = b) else 0) := by
    rw [mult_two]
    change ind (2 ≤ (if 1 = z then 1 else 0) + (if a = z then 1 else 0) +
      (if b = z then 1 else 0) + (if c = z then 1 else 0)) = _
    by_cases h1 : z = 1 <;> by_cases ha : z = a <;> by_cases hb : z = b <;>
      by_cases hc : z = c <;> simp_all [ind, eq_comm]
  unfold hits
  rw [card_filter]
  push_cast
  calc
    _ = ∑ z : A, ind (2 ≤ S_mo_420885.SubsetProductTransfer.multiplicity (twoWords (a,b)) z) := by
      apply sum_congr rfl
      intro z _
      unfold ind
      split_ifs <;> rfl
    _ = _ := by
      simp only [pointwise, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
      rfl

private def pairMoment (p : A × A) : ℚ :=
  ind (p.1=1) + ind (p.2=1) + ind (p.1*p.2=1) + ind (p.1=p.2) +
    ind (p.1*p.2=p.1) + ind (p.1*p.2=p.2) -
    2 * ind (p.1=p.2 ∧ p.1*p.2=p.1) - 3 * ind (p.1=1 ∧ p.2=1)

private def pairExtra (p : A × A) : ℚ :=
  2 * (ind (p.1=1) + ind (p.2=1) + ind (p.1=p.2 ∧ p.1*p.2=1)) -
    6 * ind (p.1=1 ∧ p.2=1)

set_option maxHeartbeats 1000000 in
private lemma pairMoment_formula (p : A × A) :
    (hits (twoWords p) : ℚ) = pairMoment p ∧
    (hits (twoWords p) : ℚ)^2 = pairMoment p + pairExtra p := by
  rw [hits_two]
  rcases p with ⟨a,b⟩
  simp only [pairMoment, pairExtra, ind]
  by_cases ha : a = 1
  · subst a
    by_cases hb : b = 1
    · subst b; norm_num
    · have hbn := Ne.symm hb
      norm_num [hb, hbn]
  · by_cases hb : b = 1
    · subst b
      norm_num [ha, Ne.symm ha]
    · by_cases hab : a = b
      · subst b
        by_cases hc : a*a = 1
        · have hd : a*a ≠ a := fun h => ha (h.symm.trans hc)
          norm_num [ha, Ne.symm ha, hc, hd]
        · by_cases hd : a*a = a <;> norm_num [ha, Ne.symm ha, hc, hd]
      · have hba := Ne.symm hab
        by_cases hc : a*b = 1
        · have hd : a*b ≠ a := fun h => ha (h.symm.trans hc)
          have he : a*b ≠ b := fun h => hb (h.symm.trans hc)
          norm_num [ha, hb, Ne.symm ha, Ne.symm hb, hab, hba, hc, hd, he]
        · by_cases hd : a*b = a
          · have he : a*b ≠ b := fun h => hab (hd.symm.trans h)
            norm_num [ha, hb, Ne.symm ha, Ne.symm hb, hab, hba, hc, hd, he]
          · by_cases he : a*b = b <;> norm_num [ha, hb, Ne.symm ha, Ne.symm hb, hab, hba, hc, hd, he]

end


private lemma flip_inverse {A : Type*} [Monoid A] [Finite A] {a b : A} (h : a*b = 1) :
    b*a = 1 := by
  have hs : Function.Surjective (fun x : A => a*x) := by
    intro x
    refine ⟨b*x, ?_⟩
    change a*(b*x) = x
    rw [← mul_assoc, h, one_mul]
  have hi := Finite.injective_iff_surjective.mpr hs
  apply hi
  change a*(b*a) = a*1
  rw [← mul_assoc, h, one_mul, mul_one]

private def rightInversePairs {A : Type*} [Monoid A] [Finite A] :
    {p : A × A // p.1*p.2 = 1} ≃ Aˣ where
  toFun p := ⟨p.val.1, p.val.2, p.property, flip_inverse p.property⟩
  invFun u := ⟨(u.val, u.inv), u.val_inv⟩
  left_inv _ := rfl
  right_inv _ := Units.ext rfl

private def diagEquiv {A : Type*} (P : A × A → Prop) :
    {p : A × A // p.1 = p.2 ∧ P p} ≃ {a // P (a,a)} where
  toFun p := ⟨p.val.1, by
    rcases p with ⟨⟨a,b⟩, h, hp⟩
    change a = b at h
    subst b
    exact hp⟩
  invFun a := ⟨(a.val,a.val), rfl, a.property⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.property.1)
  right_inv a := rfl

private lemma first_coordinate_card {A : Type*} (a : A) :
    Nat.card {p : A × A // p.1 = a} = Nat.card A :=
  Nat.card_congr
    ⟨fun p => p.val.2, fun b => ⟨(a,b),rfl⟩,
      fun p => Subtype.ext (Prod.ext p.property.symm rfl), fun _ => rfl⟩

private lemma second_coordinate_card {A : Type*} (b : A) :
    Nat.card {p : A × A // p.2 = b} = Nat.card A :=
  Nat.card_congr
    ⟨fun p => p.val.1, fun a => ⟨(a,b),rfl⟩,
      fun p => Subtype.ext (Prod.ext rfl p.property.symm), fun _ => rfl⟩

private lemma equal_coordinate_card (A : Type*) :
    Nat.card {p : A × A // p.1 = p.2} = Nat.card A :=
  Nat.card_congr
    ⟨fun p => p.val.1, fun a => ⟨(a,a),rfl⟩,
      fun p => Subtype.ext (Prod.ext rfl p.property), fun _ => rfl⟩

private lemma both_one_card {A : Type*} [One A] :
    Nat.card {p : A × A // p.1 = 1 ∧ p.2 = 1} = 1 := by
  letI : Unique {p : A × A // p.1 = 1 ∧ p.2 = 1} :=
    ⟨⟨⟨(1,1),rfl,rfl⟩⟩, fun p => Subtype.ext (Prod.ext p.property.1 p.property.2)⟩
  exact Nat.card_unique

private def fixLeftEquiv (A : Type*) [Ring A] :
    {p : A × A // p.1*p.2 = p.1} ≃ ZeroPairs A where
  toFun p := ⟨(p.val.1,p.val.2-1), by simp [mul_sub, p.property]⟩
  invFun p := ⟨(p.val.1,p.val.2+1), by simp [mul_add, p.property]⟩
  left_inv p := Subtype.ext (Prod.ext rfl (sub_add_cancel _ _))
  right_inv p := Subtype.ext (Prod.ext rfl (add_sub_cancel_right _ _))

private def fixRightEquiv (A : Type*) [Ring A] :
    {p : A × A // p.1*p.2 = p.2} ≃ ZeroPairs A where
  toFun p := ⟨(p.val.1-1,p.val.2), by simp [sub_mul, p.property]⟩
  invFun p := ⟨(p.val.1+1,p.val.2), by simp [add_mul, p.property]⟩
  left_inv p := Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)
  right_inv p := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) rfl)

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [Field F] [DecidableEq F] in
private lemma mat_card : Fintype.card (Mat F n) = Fintype.card F ^ (n*n) := by
  change Fintype.card (Fin n → Fin n → F) = _
  simp [← pow_mul]

private lemma moment_sums :
    let M : ℚ := (Fintype.card F)^(n*n)
    (∑ a : Fin 2 → Mat F n, (hits a : ℚ)) = 3*M+G F n+2*T F n-2*D F n-3 ∧
    (∑ a : Fin 2 → Mat F n, (hits a : ℚ)^2) =
      7*M+G F n+2*J F n+2*T F n-2*D F n-9 := by
  classical
  dsimp only
  let A := Mat F n
  let M : ℚ := (Fintype.card F)^(n*n)
  have change_sum (f : (Fin 2 → A) → ℚ) :
      ∑ a, f a = ∑ p : A × A, f (twoWords p) :=
    Fintype.sum_equiv (twoEquiv A).symm _ _ (fun a => congrArg f ((twoEquiv A).apply_symm_apply a).symm)
  have hc : (Nat.card A : ℚ) = M := by
    rw [Nat.card_eq_fintype_card, mat_card, Nat.cast_pow]
  have hG : Nat.card {p : A × A // p.1*p.2 = 1} = G F n := Nat.card_congr rightInversePairs
  have hT₁ : Nat.card {p : A × A // p.1*p.2 = p.1} = T F n := Nat.card_congr (fixLeftEquiv A)
  have hT₂ : Nat.card {p : A × A // p.1*p.2 = p.2} = T F n := Nat.card_congr (fixRightEquiv A)
  have hD : Nat.card {p : A × A // p.1=p.2 ∧ p.1*p.2=p.1} = D F n :=
    Nat.card_congr (diagEquiv (fun p : A × A => p.1*p.2=p.1))
  have hJ : Nat.card {p : A × A // p.1=p.2 ∧ p.1*p.2=1} = J F n :=
    Nat.card_congr (diagEquiv (fun p : A × A => p.1*p.2=1))
  have i1 := sum_ind_count (fun p : A × A => p.1 = 1)
  have i2 := sum_ind_count (fun p : A × A => p.2 = 1)
  have i3 := sum_ind_count (fun p : A × A => p.1 * p.2 = 1)
  have i4 := sum_ind_count (fun p : A × A => p.1 = p.2)
  have i5 := sum_ind_count (fun p : A × A => p.1 * p.2 = p.1)
  have i6 := sum_ind_count (fun p : A × A => p.1 * p.2 = p.2)
  have i7 := sum_ind_count (fun p : A × A => p.1 = p.2 ∧ p.1 * p.2 = p.1)
  have i8 := sum_ind_count (fun p : A × A => p.1 = 1 ∧ p.2 = 1)
  have i9 := sum_ind_count (fun p : A × A => p.1 = p.2 ∧ p.1 * p.2 = 1)
  have hmain : ∑ p : A × A, pairMoment p = 3*M+G F n+2*T F n-2*D F n-3 := by
    simp only [pairMoment, sum_sub_distrib, sum_add_distrib, ← mul_sum,
      i1, i2, i3, i4, i5, i6, i7, i8, first_coordinate_card, second_coordinate_card,
      equal_coordinate_card, hG, hT₁, hT₂, hD, both_one_card, Nat.cast_one, hc]
    ring
  have hbonus : ∑ p : A × A, pairExtra p = 2*(2*M+J F n)-6 := by
    simp only [pairExtra, sum_sub_distrib, ← mul_sum, sum_add_distrib,
      i1, i2, i8, i9, first_coordinate_card, second_coordinate_card, hJ, both_one_card,
      Nat.cast_one, hc]
    ring
  constructor
  · rw [change_sum]
    simp_rw [(pairMoment_formula _).1]
    exact hmain
  · rw [change_sum]
    simp_rw [(pairMoment_formula _).2]
    rw [sum_add_distrib, hmain, hbonus]
    change 3*M+G F n+2*T F n-2*D F n-3 + (2*(2*M+J F n)-6) = _
    ring

private lemma pair_moments :
    let M : ℚ := (Fintype.card F)^(n*n)
    let μ := (3*M+G F n+2*T F n-2*D F n-3)/M^2
    (∑ a : Fin 2 → Mat F n, (hits a : ℚ))/M^2 = μ ∧
    (∑ a : Fin 2 → Mat F n, ((hits a : ℚ)-μ)^2)/M^2 =
      (7*M+G F n+2*J F n+2*T F n-2*D F n-9)/M^2-μ^2 := by
  classical
  intro M μ
  have hM : M ≠ 0 := by
    have hc : 0 < Fintype.card F := Fintype.card_pos
    dsimp [M]
    positivity
  have hcard : (Fintype.card (Fin 2 → Mat F n) : ℚ) = M^2 := by
    rw [Fintype.card_fun, Fintype.card_fin, mat_card]
    push_cast
    rfl
  have h := moment_sums (F := F) (n := n)
  change (∑ a : Fin 2 → Mat F n, (hits a : ℚ)) = 3*M+G F n+2*T F n-2*D F n-3 ∧
    (∑ a : Fin 2 → Mat F n, (hits a : ℚ)^2) =
      7*M+G F n+2*J F n+2*T F n-2*D F n-9 at h
  have hm : (∑ a : Fin 2 → Mat F n, (hits a : ℚ)) = μ * M^2 := by
    rw [h.1]
    dsimp only [μ]
    field_simp
  constructor
  · rw [hm]
    field_simp
  · have hs : ∑ a : Fin 2 → Mat F n, ((hits a : ℚ)-μ)^2 =
        (∑ a : Fin 2 → Mat F n, (hits a : ℚ)^2) -
        2*μ*(∑ a : Fin 2 → Mat F n, (hits a : ℚ)) + M^2*μ^2 := by
      calc
        _ = ∑ a : Fin 2 → Mat F n, ((hits a : ℚ)^2 - 2*μ*(hits a : ℚ) + μ^2) :=
          sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [sum_add_distrib, sum_sub_distrib, mul_sum, sum_const, card_univ, nsmul_eq_mul, hcard]
    rw [hs, hm, h.2]
    field_simp
    ring

end OMA.Mo420885

open Finset OMA.Mo420885 OMA.S_mo_420885.SubsetProductTransfer OMA.S_mo_420885.MatrixCollisionCounts in
theorem OMA.solution : type_of% @OMA.S_mo_420885.main := by
  intro F _ _ _ n k
  classical
  dsimp only
  have hm : (∑ a : Fin k → Mat F n, (hits a : ℚ)) / (Fintype.card (Mat F n))^k =
      transferMean (Mat F n) k := by
    unfold transferMean
    congr 1
    simpa only [hits_profile, nsmul_eq_mul] using
      (transfer_sum k (fun c : Profile (Mat F n) => (stateHits c : ℚ)))
  refine ⟨?_, hm, ?_, coupon_bound, pair_moments, zero_pair_count, unit_count, ?_⟩
  · intro j
    congr 1
    rw [card_filter, sum_filter]
    push_cast
    simpa only [hits_profile, nsmul_eq_mul, mul_ite, mul_one, mul_zero] using
      (transfer_sum k (fun c : Profile (Mat F n) => if stateHits c = j then (1 : ℚ) else 0))
  · rw [hm]
    congr 1
    simpa only [hits_profile, nsmul_eq_mul] using
      (transfer_sum k (fun c : Profile (Mat F n) => ((stateHits c : ℚ)-transferMean (Mat F n) k)^2))
  · exact group_pair
