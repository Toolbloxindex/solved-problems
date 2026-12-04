import OMAStatements.S_mo_420634

namespace OMA.S_mo_420634

open MvPolynomial

lemma mo420634_eval_sum (f : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → ℂ) :
    eval p f = ∑ m ∈ f.support, coeff m f * m.prod (fun i e => p i ^ e) := by
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, eval_monomial]

lemma mo420634_support_degree {f : MvPolynomial (Fin 4) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) {m : Fin 4 →₀ ℕ} (hm : m ∈ f.support) :
    (m.sum fun _ n => n) = d := by
  have hw := hf (MvPolynomial.mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply] using hw

lemma mo420634_eval_scale {f : MvPolynomial (Fin 4) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (a : ℂ) (p : Fin 4 → ℂ) :
    eval (fun i => a * p i) f = a ^ d * eval p f := by
  simp only [mo420634_eval_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd := mo420634_support_degree hf hm
  change (∑ i ∈ m.support, m i) = d at hd
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd]
  ring

lemma mo420634_eval_add {f : MvPolynomial (Fin 4) ℂ} (hf : f.IsHomogeneous 1)
    (p q : Fin 4 → ℂ) : eval (p + q) f = eval p f + eval q f := by
  simp only [mo420634_eval_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp (mo420634_support_degree hf hm)
  simp [Pi.add_apply, Finsupp.prod_single_index, mul_add]

lemma mo420634_eval_path (f : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → Polynomial ℂ)
    (s : ℂ) :
    (MvPolynomial.eval₂ Polynomial.C p f).eval s =
      eval (fun i => (p i).eval s) f := by
  change Polynomial.evalRingHom s (MvPolynomial.eval₂ Polynomial.C p f) = _
  rw [MvPolynomial.eval₂_comp_left]
  have hid : (Polynomial.evalRingHom s).comp Polynomial.C = RingHom.id ℂ := by
    apply RingHom.ext
    intro a
    simp
  rw [hid, MvPolynomial.eval₂_id]
  rfl

lemma mo420634_restrict_nonzero {f : MvPolynomial (Fin 4) ℂ}
    (hnz : ∀ x z t : ℂ, x ≠ 0 → value f x 0 z t ≠ 0)
    (x z t : ℂ) (hx : x ≠ 0) : value f x 0 z t = value f x 0 0 0 := by
  -- Restrict to the affine line from (x, 0, 0, 0) to (x, 0, z, t).
  let q := MvPolynomial.eval₂ Polynomial.C
    ![Polynomial.C x, 0, Polynomial.X * Polynomial.C z, Polynomial.X * Polynomial.C t] f
  have he (s : ℂ) : q.eval s = value f x 0 (s * z) (s * t) := by
    dsimp only [q]
    rw [mo420634_eval_path, value]
    apply congrArg (fun p : Fin 4 → ℂ => eval p f)
    funext i
    fin_cases i <;> simp <;> exact mul_comm _ _
  have hd : q.natDegree = 0 := by
    by_contra h
    have hpos : 0 < q.degree :=
      Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root q (ne_of_gt hpos)
    exact hnz x (s * z) (s * t) hx ((he s).symm.trans hs)
  calc
    value f x 0 z t = q.eval 1 := by simpa using (he 1).symm
    _ = q.eval 0 := by rw [Polynomial.eq_C_of_natDegree_eq_zero hd]; simp
    _ = value f x 0 0 0 := by simpa using he 0

lemma mo420634_restrict {f : MvPolynomial (Fin 4) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d)
    (hnz : ∀ x z t : ℂ, x ≠ 0 → value f x 0 z t ≠ 0)
    (x z t : ℂ) : value f x 0 z t = x ^ d * value f 1 0 0 0 := by
  have hn (a : ℂ) (ha : a ≠ 0) : value f a 0 z t = a ^ d * value f 1 0 0 0 := by
    rw [mo420634_restrict_nonzero hnz a z t ha]
    unfold value
    rw [← mo420634_eval_scale hf]
    apply congrArg (fun p : Fin 4 → ℂ => eval p f)
    funext i
    fin_cases i <;> simp
  -- Extend the identity from nonzero first coordinates.
  have hc : Continuous (fun a : ℂ => value f a 0 z t) := by
    change Continuous ((fun p : Fin 4 → ℂ => eval p f) ∘
      (fun a : ℂ => (![a, 0, z, t] : Fin 4 → ℂ)))
    apply (MvPolynomial.continuous_eval f).comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hclosed : IsClosed {a : ℂ | value f a 0 z t = a ^ d * value f 1 0 0 0} :=
    isClosed_eq hc ((continuous_id.pow d).mul continuous_const)
  have hall := hclosed.closure_subset_iff.mpr
    (show ({0}ᶜ : Set ℂ) ⊆ {a : ℂ | value f a 0 z t = a ^ d * value f 1 0 0 0} from
      fun a ha => hn a (by simpa using ha))
  rw [(dense_compl_singleton (0 : ℂ)).closure_eq] at hall
  exact hall (Set.mem_univ x)

end OMA.S_mo_420634

open OMA.S_mo_420634

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_420634.main) := by
  rintro ⟨d, f, hd, hf, hcontains, hnz, hproper, hsmooth⟩
  have hplane := mo420634_restrict hf hnz
  by_cases hdegree : d = 1
  · subst d
    obtain ⟨y, z, t, hw⟩ := hproper
    apply hw
    have hp : ![(0 : ℂ), y, z, t] = ![0, y, 0, t] + ![0, 0, z, 0] := by
      funext i
      fin_cases i <;> simp [Pi.add_apply]
    unfold value
    rw [hp, mo420634_eval_add hf]
    change value f 0 y 0 t + value f 0 0 z 0 = 0
    rw [hcontains, hplane 0 z 0]
    simp
  · -- Every coordinate derivative vanishes at the point represented by p.
    have hd' : d - 1 ≠ 0 := by omega
    let p : Fin 4 → ℂ := ![0, 0, 0, 1]
    have hp : p ≠ 0 := by
      intro he
      have hp3 := congrFun he 3
      simp [p] at hp3
    obtain ⟨i, hi⟩ := hsmooth p hp (hcontains 0 1)
    apply hi
    have hpath (s : ℂ) :
        p + s • Pi.single i 1 =
          ![s * ((Pi.single i (1 : ℂ) : Fin 4 → ℂ) 0), s * ((Pi.single i (1 : ℂ) : Fin 4 → ℂ) 1),
            s * ((Pi.single i (1 : ℂ) : Fin 4 → ℂ) 2), 1 + s * ((Pi.single i (1 : ℂ) : Fin 4 → ℂ) 3)] := by
      funext j
      fin_cases j <;> simp [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [hpath]
    fin_cases i <;> simp
    · change deriv (fun s : ℂ => value f s 0 0 1) 0 = 0
      have hfun : (fun s : ℂ => value f s 0 0 1) =
          fun s : ℂ => s ^ d * value f 1 0 0 0 := by
        funext s
        exact hplane s 0 1
      rw [hfun]
      rw [((hasDerivAt_pow d (0 : ℂ)).mul_const (value f 1 0 0 0)).deriv,
        zero_pow hd', mul_zero, zero_mul]
    · change deriv (fun s : ℂ => value f 0 s 0 1) 0 = 0
      have hfun : (fun s : ℂ => value f 0 s 0 1) = fun _ : ℂ => 0 :=
        funext fun s => hcontains s 1
      rw [hfun, deriv_const]
    · change deriv (fun s : ℂ => value f 0 0 s 1) 0 = 0
      have hfun : (fun s : ℂ => value f 0 0 s 1) = fun _ : ℂ => 0 := by
        funext s
        rw [hplane 0 s 1, zero_pow (Nat.ne_of_gt hd), zero_mul]
      rw [hfun, deriv_const]
    · change deriv (fun s : ℂ => value f 0 0 0 (1 + s)) 0 = 0
      have hfun : (fun s : ℂ => value f 0 0 0 (1 + s)) = fun _ : ℂ => 0 :=
        funext fun s => hcontains 0 (1 + s)
      rw [hfun, deriv_const]
