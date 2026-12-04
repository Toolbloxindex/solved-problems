import OMAStatements.S_arxiv_2202_08565

open MvPolynomial OMA.S_arxiv_2202_08565

private lemma veronese_split_degree {σ : Type*} (d : ℕ) (a : σ →₀ ℕ) (h : d ≤ a.degree) :
    ∃ b c : σ →₀ ℕ, b + c = a ∧ b.degree = d := by
  classical
  induction d generalizing a with
  | zero => exact ⟨0, a, zero_add _, by simp⟩
  | succ d ih =>
    have ha : a ≠ 0 := by
      intro he
      simp [he] at h
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr ha
    have hs : Finsupp.single i 1 ≤ a :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hadd := tsub_add_cancel_of_le hs
    have hdeg := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single] at hdeg
    obtain ⟨b, c, hbc, hb⟩ := ih (a - Finsupp.single i 1) (by omega)
    refine ⟨b + Finsupp.single i 1, c, ?_, ?_⟩
    · rw [add_right_comm, hbc, hadd]
    · rw [map_add, Finsupp.degree_single, hb]

private lemma veronese_substitution_X {K : Type*} [Field K] {n d : ℕ}
    (i : VeroneseVariables n d) :
    substitution K n d (X i) = monomial i.val 1 :=
  aeval_X _ _

private lemma veronese_monomial_image {K : Type*} [Field K] {n d : ℕ}
    (a : VeroneseVariables n d →₀ ℕ) (c : K) :
    (substitution K n d (monomial a c)).IsHomogeneous (a.degree * d) := by
  induction a using Finsupp.induction generalizing c with
  | zero =>
    rw [map_zero, zero_mul, ← C_apply]
    have h : substitution K n d (C c) = C c := (substitution K n d).commutes c
    rw [h]
    exact isHomogeneous_C _ c
  | single_add i k a _ _ ih =>
    have hmon : X i ^ k * monomial a c = monomial (Finsupp.single i k + a) c := by
      rw [X_pow_eq_monomial, monomial_mul, one_mul]
    rw [← hmon, map_mul, map_pow, veronese_substitution_X, map_add,
      Finsupp.degree_single, Nat.add_mul, Nat.mul_comm k d]
    exact ((isHomogeneous_monomial (1 : K) i.property).pow k).mul (ih c)

private lemma veronese_monomial_preimage {K : Type*} [Field K] {n d t : ℕ}
    (a : Fin (n + 1) →₀ ℕ) (c : K) (ha : a.degree = t * d) :
    ∃ p : MvPolynomial (VeroneseVariables n d) K,
      p.IsHomogeneous t ∧ substitution K n d p = monomial a c := by
  induction t generalizing a with
  | zero =>
    have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (by simpa using ha)
    subst a
    exact ⟨C c, isHomogeneous_C _ c, (substitution K n d).commutes c⟩
  | succ t ih =>
    rw [Nat.succ_mul] at ha
    obtain ⟨b, e, hbe, hb⟩ := veronese_split_degree d a (by omega)
    have he : e.degree = t * d := by
      have h := congrArg Finsupp.degree hbe
      rw [map_add, hb, ha] at h
      omega
    let i : VeroneseVariables n d := ⟨b, hb⟩
    obtain ⟨p, hp, hmap⟩ := ih e he
    refine ⟨p * X i, hp.mul (isHomogeneous_X K i), ?_⟩
    rw [map_mul, hmap, veronese_substitution_X, monomial_mul, mul_one]
    change monomial (e + b) c = monomial a c
    rw [add_comm e b, hbe]

private lemma veronese_homogeneous_le {K σ : Type*} [Field K] {t : ℕ}
    {Q : Submodule K (MvPolynomial σ K)}
    (hmon : ∀ a : σ →₀ ℕ, ∀ c : K, a.degree = t → monomial a c ∈ Q) :
    homogeneousSubmodule σ K t ≤ Q := by
  intro p hp
  have hh := (mem_homogeneousSubmodule t p).mp hp
  rw [as_sum p]
  refine Q.sum_mem fun a ha => hmon a (coeff a p) ?_
  have hdegree : a.degree = (Finsupp.weight (1 : σ → ℕ)) a :=
    congrArg (fun f : (σ →₀ ℕ) →+ ℕ => f a) Finsupp.degree_eq_weight_one
  exact hdegree.trans (hh (mem_support_iff.mp ha))

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08565.main := by
  intro K _ _ _ n d _ _ t
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    apply veronese_homogeneous_le
    intro a c ha
    change (substitution K n d (monomial a c)).IsHomogeneous (t * d)
    rw [← ha]
    exact veronese_monomial_image a c
  · apply veronese_homogeneous_le
    intro a c ha
    obtain ⟨p, hp, hmap⟩ := veronese_monomial_preimage a c ha
    exact ⟨p, (mem_homogeneousSubmodule _ _).mpr hp, hmap⟩
