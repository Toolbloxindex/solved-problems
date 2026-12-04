module

public import OriginalClaim

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

-- sprint: S93
-- model: gpt-6.2-sol
-- Affine interpolation and separable-fiber arguments build on S67 and S79.

open Polynomial
open scoped Polynomial

/-- Interpolation at fixed first-coordinate nodes commutes with polynomial
continuation in a tail parameter. The row polynomials may be supplied on the
complement of any finite exceptional set. -/
theorem interpolate_cofinite_rows {ι : Type*} [DecidableEq ι] (nodes : Finset ι) (a : ι → ℂ)
    (ha : Set.InjOn a nodes) (x : ℂ) (samples : ι → ℂ[X]) (target : ℂ[X])
    (bad : Set ℂ) (hbad : bad.Finite)
    (hrows : ∀ t ∈ badᶜ, ∃ row : ℂ[X], row.degree < nodes.card ∧
      (∀ i ∈ nodes, row.eval (a i) = (samples i).eval t) ∧
      row.eval x = target.eval t) :
    target = ∑ i ∈ nodes, C ((Lagrange.basis nodes a i).eval x) * samples i := by
  apply eq_of_infinite_eval_eq
  apply hbad.infinite_compl.mono
  intro t ht
  obtain ⟨row, hdeg, hnodes, hx⟩ := hrows t ht
  have hr : row = Lagrange.interpolate nodes a (fun i => (samples i).eval t) :=
    Lagrange.eq_interpolate_of_eval_eq _ ha hdeg hnodes
  change target.eval t = eval t _
  rw [← hx, hr, Lagrange.interpolate_apply]
  simp only [eval_finsetSum, eval_mul, eval_C]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/- The preceding finite interpolation lemma is from S67. -/

namespace S93

open scoped BigOperators

/-- An affine line meeting the good set has only finitely many bad
parameters, and the prescribed values there are given by a polynomial. -/
def LineData {d : ℕ} (m : ℕ) (G : Set (Fin d → ℂ)) (f : (Fin d → ℂ) → ℂ) : Prop :=
  ∀ u v : Fin d → ℂ, (∃ t : ℂ, u + t • v ∈ G) →
    ∃ B : Set ℂ, B.Finite ∧ (∀ t ∉ B, u + t • v ∈ G) ∧
      ∃ p : ℂ[X], p.natDegree ≤ m ∧ ∀ t, u + t • v ∈ G → p.eval t = f (u + t • v)

private lemma cons_line {d : ℕ} (a b : ℂ) (u v : Fin d → ℂ) (t : ℂ) :
    Fin.cons a u + t • Fin.cons b v = Fin.cons (a + t*b) (u + t • v) := by
  ext i
  exact Fin.cases (by simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
    (fun j => by simp [Pi.add_apply, Pi.smul_apply]) i

private lemma lineData_cons {d m : ℕ} {G : Set (Fin (d+1) → ℂ)}
    {f : (Fin (d+1) → ℂ) → ℂ} (h : LineData m G f) (a : ℂ) :
    LineData m {v | Fin.cons a v ∈ G} (fun v => f (Fin.cons a v)) := by
  intro u v ht
  have he (t : ℂ) : Fin.cons a u + t • Fin.cons 0 v = Fin.cons a (u + t • v) := by
    simp [cons_line]
  obtain ⟨B,hB,hgood,p,hp,hval⟩ := h (Fin.cons a u) (Fin.cons 0 v) (by
    obtain ⟨t,ht⟩ := ht
    exact ⟨t, (he t).symm ▸ ht⟩)
  simp_rw [he] at hgood hval
  exact ⟨B,hB,hgood,p,hp,hval⟩

private lemma eval_head {d : ℕ} (p : ℂ[X]) (a : ℂ) (x : Fin d → ℂ) :
    MvPolynomial.eval (Fin.cons a x)
      (p.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin (d+1)))) = p.eval a := by
  rw [Polynomial.hom_eval₂]
  simp only [MvPolynomial.eval_X, Fin.cons_zero]
  have hc : (MvPolynomial.eval (Fin.cons a x)).comp MvPolynomial.C = RingHom.id ℂ :=
    RingHom.ext fun c => MvPolynomial.eval_C c
  rw [hc]
  rfl

theorem interpolation {d m : ℕ} (G : Set (Fin d → ℂ)) (hG : G.Nonempty)
    (f : (Fin d → ℂ) → ℂ) (h : LineData m G f) :
    ∃ P : MvPolynomial (Fin d) ℂ, ∀ x ∈ G, MvPolynomial.eval x P = f x := by
  classical
  induction d with
  | zero =>
    obtain ⟨x, hx⟩ := hG
    exact ⟨MvPolynomial.C (f x), fun y _ => by
      simp [Subsingleton.elim y x]⟩
  | succ d ih =>
    obtain ⟨x₀, hx₀⟩ := hG
    let b₀ := Fin.tail x₀
    have Hhead (b : Fin d → ℂ) (hb : ∃ a : ℂ, Fin.cons a b ∈ G) :
        ∃ B : Set ℂ, B.Finite ∧ (∀ z ∉ B, Fin.cons z b ∈ G) ∧
          ∃ p : ℂ[X], p.natDegree ≤ m ∧ ∀ z, Fin.cons z b ∈ G →
            p.eval z = f (Fin.cons z b) := by
      have he (z : ℂ) : Fin.cons 0 b + z • Fin.cons 1 (0 : Fin d → ℂ) = Fin.cons z b := by
        simp [cons_line]
      obtain ⟨B, hB, hgood, p, hp, hval⟩ :=
        h (Fin.cons 0 b) (Fin.cons 1 0) (by simpa only [he] using hb)
      simp_rw [he] at hgood hval
      exact ⟨B,hB,hgood,p,hp,hval⟩
    obtain ⟨B, hB, hgood, _, _, _⟩ := Hhead b₀ ⟨x₀ 0, by simpa [b₀, Fin.cons_self_tail] using hx₀⟩
    obtain ⟨nodes,hsub,hcard⟩ := hB.infinite_compl.exists_subset_card_eq (m+1)
    have hnode : ∀ a ∈ nodes, Fin.cons a b₀ ∈ G := fun a ha => hgood a (hsub ha)
    have hslices (a : ℂ) (ha : a ∈ nodes) :
        ∃ P : MvPolynomial (Fin d) ℂ, ∀ b, Fin.cons a b ∈ G →
          MvPolynomial.eval b P = f (Fin.cons a b) :=
      ih _ ⟨b₀, hnode a ha⟩ _ (lineData_cons h a)
    let slices (a : ℂ) : MvPolynomial (Fin d) ℂ :=
      if ha : a ∈ nodes then (hslices a ha).choose else 0
    have hslice (a : ℂ) (ha : a ∈ nodes) (b : Fin d → ℂ) (hb : Fin.cons a b ∈ G) :
        MvPolynomial.eval b (slices a) = f (Fin.cons a b) := by
      simpa only [slices, dif_pos ha] using (hslices a ha).choose_spec b hb
    let L (a : ℂ) := Lagrange.basis nodes id a
    refine ⟨∑ a ∈ nodes,
      (L a).eval₂ MvPolynomial.C (MvPolynomial.X 0) * MvPolynomial.rename Fin.succ (slices a), ?_⟩
    intro x hx
    let a := x 0
    let b := Fin.tail x
    have hxb : Fin.cons a b = x := Fin.cons_self_tail x
    have evalP :
        MvPolynomial.eval x (∑ i ∈ nodes, (L i).eval₂ MvPolynomial.C (MvPolynomial.X 0) *
          MvPolynomial.rename Fin.succ (slices i)) =
          ∑ i ∈ nodes, (L i).eval a * MvPolynomial.eval b (slices i) := by
      rw [← hxb]
      simp only [map_sum, map_mul, MvPolynomial.eval_rename, eval_head]
      rfl
    rw [evalP]
    let tail (t : ℂ) := b₀ + t • (b - b₀)
    have Htail (z t : ℂ) : Fin.cons z b₀ + t • Fin.cons 0 (b-b₀) = Fin.cons z (tail t) := by
      simp [tail, cons_line]
    have htail0 : tail 0 = b₀ := by simp [tail]
    have htail1 : tail 1 = b := by simp [tail]
    have htail (z : ℂ) (hz : ∃ t, Fin.cons z (tail t) ∈ G) :
        ∃ B : Set ℂ, B.Finite ∧ (∀ t ∉ B, Fin.cons z (tail t) ∈ G) ∧
          ∃ p : ℂ[X], ∀ t, Fin.cons z (tail t) ∈ G → p.eval t = f (Fin.cons z (tail t)) := by
      obtain ⟨B,hB,hgood,p,_,hp⟩ := h (Fin.cons z b₀) (Fin.cons 0 (b-b₀))
        (by simpa only [Htail] using hz)
      simp_rw [Htail] at hgood hp
      exact ⟨B,hB,hgood,p,hp⟩
    obtain ⟨bad,hbad,htgood,target,htarget⟩ := htail a ⟨1, by simpa [htail1,hxb] using hx⟩
    have hdata (i : nodes) : ∃ B : Set ℂ, B.Finite ∧
        (∀ t ∉ B, Fin.cons i.val (tail t) ∈ G) ∧
        ∃ p : ℂ[X], ∀ t, Fin.cons i.val (tail t) ∈ G → p.eval t = f (Fin.cons i.val (tail t)) :=
      htail i.val ⟨0, by simpa [htail0] using hnode i.val i.property⟩
    let badAll := bad ∪ ⋃ i : nodes, (hdata i).choose
    have hfinite : badAll.Finite := hbad.union (Set.finite_iUnion fun i => (hdata i).choose_spec.1)
    let samples (i : ℂ) : ℂ[X] := if hi : i ∈ nodes then
      (hdata ⟨i,hi⟩).choose_spec.2.2.choose else 0
    have hsamp (i : ℂ) (hi : i ∈ nodes) (t : ℂ) (ht : t ∉ badAll) :
        Fin.cons i (tail t) ∈ G ∧ (samples i).eval t = f (Fin.cons i (tail t)) := by
      have hbad₁ : t ∉ (hdata ⟨i,hi⟩).choose := fun ht' =>
        ht (Or.inr (Set.mem_iUnion.2 ⟨⟨i,hi⟩,ht'⟩))
      have hgood₁ := (hdata ⟨i,hi⟩).choose_spec.2.1 t hbad₁
      exact ⟨hgood₁, by simpa [samples, hi] using
        (hdata ⟨i,hi⟩).choose_spec.2.2.choose_spec t hgood₁⟩
    have hInterp := interpolate_cofinite_rows nodes id (fun _ _ _ _ h => h) a samples target
      badAll hfinite (by
        intro t ht
        have hgood₁ := htgood t (fun h => ht (Or.inl h))
        obtain ⟨_, _, _, p, hdeg, hp⟩ := Hhead (tail t) ⟨a,hgood₁⟩
        have hNat : p.natDegree < nodes.card := hdeg.trans_lt (by omega)
        have hd : (↑p.natDegree : WithBot ℕ) < (↑nodes.card : WithBot ℕ) :=
          WithBot.coe_lt_coe.2 hNat
        refine ⟨p, Polynomial.degree_le_natDegree.trans_lt hd, ?_, ?_⟩
        · intro i hi
          exact (hp _ (hsamp i hi t ht).1).trans (hsamp i hi t ht).2.symm
        · exact (hp _ hgood₁).trans (htarget _ hgood₁).symm)
    have hsamples1 (i : ℂ) (hi : i ∈ nodes) :
        (samples i).eval 1 = MvPolynomial.eval b (slices i) := by
      let q := MvPolynomial.eval₂ Polynomial.C
        (fun j => C (b₀ j) + X * C ((b-b₀) j)) (slices i)
      have hq (t : ℂ) : q.eval t = MvPolynomial.eval (tail t) (slices i) := by
        dsimp only [q]
        rw [MvPolynomial.polynomial_eval_eval₂]
        change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ (RingHom.id _) _ _
        have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ :=
          RingHom.ext (fun c => Polynomial.eval_C)
        rw [hc]
        congr 1
        funext j
        simp [tail, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hpq : samples i = q := by
        apply Polynomial.eq_of_infinite_eval_eq
        apply hfinite.infinite_compl.mono
        intro t ht
        change (samples i).eval t = q.eval t
        rw [hq, hslice i hi _ (hsamp i hi t ht).1]
        exact (hsamp i hi t ht).2
      rw [hpq,hq,htail1]
    have he := congrArg (Polynomial.eval 1) hInterp
    rw [htarget 1 (by simpa [htail1,hxb] using hx)] at he
    simp only [htail1, hxb, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C] at he
    rw [he]
    exact Finset.sum_congr rfl fun i hi => by rw [hsamples1 i hi]


private lemma coeff_mul_of_le {p q : ℂ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p*q).coeff (a+b) = p.coeff a * q.coeff b := by
  rcases hp.eq_or_lt with he | hlt
  · rcases hq.eq_or_lt with hf | hlt
    · rw [← he, ← hf, coeff_mul_degree_add_degree, coeff_natDegree, coeff_natDegree]
    · rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero,
        coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hp hlt))]
  · rw [coeff_eq_zero_of_natDegree_lt hlt, zero_mul,
      coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt (Nat.add_lt_add_of_lt_of_le hlt hq))]

private lemma coeff_prod_of_le {ι : Type} (s : Finset ι) (p : ι → ℂ[X]) (d : ι → ℕ)
    (h : ∀ i, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi,
      coeff_mul_of_le (h i) ((natDegree_prod_le s p).trans (Finset.sum_le_sum fun i _ => h i)), ih]

private lemma pow_linear_bound (a b : ℂ) (j : ℕ) :
    ((C a + X*C b)^j).natDegree ≤ j := by
  have H : (C a + X*C b).natDegree ≤ 1 := by
    apply natDegree_add_le_of_degree_le (by simp)
    exact natDegree_mul_le.trans (by simp)
  simpa only [mul_one] using natDegree_pow_le_of_le j H

private lemma coeff_pow_linear (a b : ℂ) (j : ℕ) :
    ((C a + X*C b)^j).coeff j = b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,
      coeff_mul_of_le (pow_linear_bound a b j) (by simpa using pow_linear_bound a b 1), ih]
    simp [pow_succ, mul_comm X (C b)]

private noncomputable def along {d : ℕ} (u v : Fin d → ℂ) (P : MvPolynomial (Fin d) ℂ) : ℂ[X] :=
  MvPolynomial.eval₂ C (fun i => C (u i) + X * C (v i)) P

private lemma along_eval {d : ℕ} (u v : Fin d → ℂ) (P : MvPolynomial (Fin d) ℂ) (t : ℂ) :
    (along u v P).eval t = MvPolynomial.eval (u + t • v) P := by
  unfold along
  rw [MvPolynomial.polynomial_eval_eval₂]
  change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ (RingHom.id _) _ _
  rw [show (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ from
    RingHom.ext fun c => Polynomial.eval_C]
  congr 1
  funext i
  simp only [eval_add, eval_C, eval_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma along_top_coeff {d : ℕ} (u v : Fin d → ℂ) (P : MvPolynomial (Fin d) ℂ) :
    (along u v P).coeff P.totalDegree =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent P.totalDegree P) := by
  classical
  unfold along
  rw [MvPolynomial.eval₂_eq, Polynomial.finsetSum_coeff, MvPolynomial.homogeneousComponent_apply,
    map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  let p (i : Fin d) : ℂ[X] := (C (u i) + X * C (v i))^(s i)
  have he : s.degree = ∑ i ∈ s.support, s i := Finsupp.degree_apply s
  have hb : (∏ i ∈ s.support, p i).natDegree ≤ s.degree := by
    rw [he]
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => pow_linear_bound _ _ _)
  have hC : (C (P.coeff s)).natDegree ≤ 0 := by simp
  have hd : s.degree ≤ P.totalDegree := by rw [he]; exact MvPolynomial.le_totalDegree hs
  rcases hd.eq_or_lt with h | h
  · rw [if_pos h, ← h, show s.degree = 0+s.degree by simp,
      coeff_mul_of_le hC hb, coeff_C_zero]
    rw [he, coeff_prod_of_le _ _ _ (fun i => pow_linear_bound _ _ _)]
    simp only [coeff_pow_linear, MvPolynomial.eval_monomial, Finsupp.prod]
  · rw [if_neg h.ne]
    apply coeff_eq_zero_of_natDegree_lt
    exact (natDegree_mul_le.trans (Nat.add_le_add hC hb)).trans_lt (by simpa using h)

theorem interpolation_totalDegree {d m : ℕ} (G : Set (Fin d → ℂ)) (hG : G.Nonempty)
    (f : (Fin d → ℂ) → ℂ) (h : LineData m G f) :
    ∃ P : MvPolynomial (Fin d) ℂ, P.totalDegree ≤ m ∧
      ∀ x ∈ G, MvPolynomial.eval x P = f x := by
  obtain ⟨P,hP⟩ := interpolation G hG f h
  refine ⟨P, ?_, hP⟩
  by_contra! hgt
  obtain ⟨u,hu⟩ := hG
  have htop : MvPolynomial.homogeneousComponent P.totalDegree P = 0 := by
    apply MvPolynomial.funext
    intro v
    obtain ⟨B,hB,hout,q,hq,hval⟩ := h u v ⟨0, by simpa using hu⟩
    have H : along u v P = q := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply hB.infinite_compl.mono
      intro t ht
      change (along u v P).eval t = q.eval t
      rw [along_eval, hP _ (hout t ht), hval t (hout t ht)]
    rw [← along_top_coeff u v P, H]
    exact coeff_eq_zero_of_natDegree_lt (hq.trans_lt hgt)
  have hex : ∃ s ∈ P.support, s.degree = P.totalDegree := by
    classical
    have hne : P.support.Nonempty := by
      by_contra H
      have hE := Finset.not_nonempty_iff_eq_empty.mp H
      have hz : P.totalDegree = 0 := by simp [MvPolynomial.totalDegree, hE]
      omega
    obtain ⟨s,hs,he⟩ := Finset.exists_mem_eq_sup P.support hne
      (fun a : Fin d →₀ ℕ => a.sum fun _ e => e)
    exact ⟨s,hs,he.symm⟩
  obtain ⟨s,hs,hd⟩ := hex
  have hzero := congrArg (fun p : MvPolynomial (Fin d) ℂ => p.coeff s) htop
  rw [MvPolynomial.coeff_homogeneousComponent, if_pos hd, MvPolynomial.coeff_zero] at hzero
  exact (MvPolynomial.mem_support_iff.mp hs) hzero

end S93

namespace S93

-- S79: eliminate the exceptional parameters in the squarefree line-family argument.
theorem generic_fibers (Q : (ℂ[X])[X]) (hm : Q.Monic)
    (hs : (Q.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable) :
    ∃ B : Set ℂ, B.Finite ∧ ∀ t ∉ B,
      Fintype.card ((Q.map (evalRingHom t)).rootSet ℂ) = Q.natDegree := by
  let D := resultant Q Q.derivative Q.natDegree (Q.natDegree - 1)
  have changeD {K : Type} [Field K] [CharZero K] (f : ℂ[X] →+* K) :
      resultant (Q.map f) (Q.map f).derivative = f D := by
    change resultant _ _ (Q.map f).natDegree (Q.map f).derivative.natDegree = _
    rw [natDegree_derivative,hm.natDegree_map,derivative_map,resultant_map_map]
  have hD : D ≠ 0 := by
    intro hz
    have hh := changeD (algebraMap ℂ[X] (RatFunc ℂ))
    rw [hz,map_zero] at hh
    exact resultant_ne_zero _ _ hs hh
  refine ⟨{t | D.IsRoot t}, D.finite_setOfPred_isRoot hD, ?_⟩
  intro t ht
  let f := evalRingHom t
  have H : (Q.map f).Separable := by
    apply (isUnit_resultant_iff_isCoprime (hm.map f)).mp
    rw [changeD,isUnit_iff_ne_zero]
    exact ht
  exact (card_rootSet_eq_natDegree H (IsAlgClosed.splits _)).trans (hm.natDegree_map f)

private noncomputable def polyOfFiber (S : Finset ℂ) : ℂ[X] := ∏ z ∈ S, (X - C z)

private lemma roots_of_monic_on_fiber (S : Finset ℂ) (p : ℂ[X])
    (hm : p.Monic) (hr : ∀ t, t ∈ S ↔ p.eval t = 0) :
    S.val ≤ p.roots := by
  apply (Multiset.le_iff_subset S.nodup).2
  intro t ht
  exact (mem_roots hm.ne_zero).2 ((hr t).1 ht)

private lemma polyOfFiber_eq (S : Finset ℂ) (p : ℂ[X])
    (hm : p.Monic) (hr : ∀ t, t ∈ S ↔ p.eval t = 0) (hd : p.natDegree = S.card) :
    p = polyOfFiber S := by
  have ht := roots_of_monic_on_fiber S p hm hr
  have he : S.val = p.roots := Multiset.eq_of_le_of_card_le ht (by
    change p.roots.card ≤ S.card
    rw [← hd]
    exact card_roots' p)
  unfold polyOfFiber
  change p = (S.val.map fun z => X - C z).prod
  rw [he, ← one_mul ((p.roots.map fun z => X - C z).prod), ← Polynomial.C_1,
    ← hm.leadingCoeff]
  apply (C_leadingCoeff_mul_prod_multiset_X_sub_C _).symm
  rw [← he, hd]
  rfl

/-- Sufficient local polynomial data for reconstructing the affine zero locus:
squarefree generic fibers, monicity preserved upon evaluation, and total degree
bounded by the degree in the fiber variable. -/
def SectionFamily {d : ℕ} (R : (Fin d → ℂ) → Finset ℂ) : Prop :=
  ∀ u v : Fin d → ℂ, ∃ Q : ℂ[X][X],
    Q.Monic ∧ (Q.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable ∧
    (∀ i, (Q.coeff i).natDegree ≤ Q.natDegree - i) ∧
    ∀ t y : ℂ, y ∈ R (u + t • v) ↔ (Q.map (evalRingHom t)).eval y = 0

/-- The good base points on a line are precisely all but finitely many
parameters whenever that line contains a fiber with maximal cardinality. -/
private lemma sectionFamily_max {d r : ℕ} {R : (Fin d → ℂ) → Finset ℂ}
    (hR : ∀ x, (R x).card ≤ r) (h : SectionFamily R)
    (u v : Fin d → ℂ) (hh : ∃ t : ℂ, (R (u+t • v)).card = r) :
    ∃ B : Set ℂ, B.Finite ∧ ∃ Q : ℂ[X][X], Q.Monic ∧ Q.natDegree = r ∧
      (∀ i, (Q.coeff i).natDegree ≤ r-i) ∧
      (∀ t y : ℂ, y ∈ R (u+t • v) ↔ (Q.map (evalRingHom t)).eval y = 0) ∧
      (∀ t ∉ B, (R (u+t • v)).card = r) := by
  obtain ⟨Q,hQ,hsep,hcoeff,hroots⟩ := h u v
  obtain ⟨B,hB,hgen⟩ := generic_fibers Q hQ hsep
  have hcard (t : ℂ) (ht : t ∉ B) : (R (u+t • v)).card = Q.natDegree := by
    have H := hgen t ht
    have hset : (↑(R (u+t • v)) : Set ℂ) = (Q.map (evalRingHom t)).rootSet ℂ := by
      ext y
      change y ∈ R (u+t • v) ↔ _
      rw [mem_rootSet_of_ne (hQ.map _).ne_zero]
      exact hroots t y
    have hc : Set.ncard ((Q.map (evalRingHom t)).rootSet ℂ) = Q.natDegree := by
      change Nat.card ↥((Q.map (evalRingHom t)).rootSet ℂ) = Q.natDegree
      rwa [Nat.card_eq_fintype_card]
    simpa [← hset] using hc
  obtain ⟨t, ht⟩ := hh
  have hm := roots_of_monic_on_fiber _ (Q.map (evalRingHom t)) (hQ.map _) (hroots t)
  have hlo : r ≤ Q.natDegree := by
    calc
      r = (R (u+t • v)).card := ht.symm
      _ ≤ (Q.map (evalRingHom t)).roots.card := Multiset.card_le_card hm
      _ ≤ Q.natDegree := Q.card_roots_map_le_natDegree
  obtain ⟨s,hs⟩ := hB.exists_notMem
  have hhi := hR (u+s • v)
  rw [hcard s hs] at hhi
  have he := le_antisymm hhi hlo
  exact ⟨B,hB,Q,hQ,he,by simpa [he] using hcoeff,hroots,fun t ht => (hcard t ht).trans he⟩

theorem affine_fiber_reconstruction {d r : ℕ} (R : (Fin d → ℂ) → Finset ℂ)
    (hR : ∀ x, (R x).card ≤ r) (hmax : ∃ x, (R x).card = r) (h : SectionFamily R) :
    ∃ P : Polynomial (MvPolynomial (Fin d) ℂ), P.Monic ∧ P.natDegree = r ∧
      (∀ i, (P.coeff i).totalDegree ≤ r-i) ∧
      ∀ x y, y ∈ R x ↔ (P.map (MvPolynomial.eval x)).eval y = 0 := by
  classical
  let G : Set (Fin d → ℂ) := {x | (R x).card = r}
  let f (i : ℕ) (x : Fin d → ℂ) := (polyOfFiber (R x)).coeff i
  have hl (i : ℕ) : LineData (r-i) G (f i) := by
    intro u v hh
    obtain ⟨B,hB,Q,hQ,hdeg,hcoeff,hroots,hgood⟩ := sectionFamily_max hR h u v hh
    refine ⟨B,hB,hgood,Q.coeff i,hcoeff i,?_⟩
    intro t ht
    change (R (u+t • v)).card = r at ht
    have hs : (Q.map (evalRingHom t)).natDegree = (R (u+t • v)).card :=
      (hQ.natDegree_map _).trans (hdeg.trans ht.symm)
    have he := polyOfFiber_eq _ _ (hQ.map _) (hroots t) hs
    simpa only [coeff_map, coe_evalRingHom, f] using congrArg (fun p : ℂ[X] => p.coeff i) he
  have hex (i : ℕ) : ∃ q : MvPolynomial (Fin d) ℂ, q.totalDegree ≤ r-i ∧
      ∀ x ∈ G, MvPolynomial.eval x q = f i x :=
    interpolation_totalDegree G hmax _ (hl i)
  let a (i : ℕ) : MvPolynomial (Fin d) ℂ :=
    if i = r then 1 else if i < r then (hex i).choose else 0
  have ha (i : ℕ) (x : Fin d → ℂ) (hx : x ∈ G) :
      MvPolynomial.eval x (a i) = f i x := by
    have hm : (polyOfFiber (R x)).Monic := monic_prod_X_sub_C _ _
    have hd : (polyOfFiber (R x)).natDegree = r := (natDegree_finsetProd_X_sub_C_eq_card ..).trans hx
    by_cases hie : i = r
    · subst i
      simpa [a, f, ← hd] using hm.coeff_natDegree.symm
    · by_cases hi : i < r
      · simpa [a, hie, hi] using (hex i).choose_spec.2 x hx
      · have hir : r < i := by omega
        have hzero := coeff_eq_zero_of_natDegree_lt (hd.trans_lt hir)
        simp [a, hie, hi, f, hzero]
  let P : Polynomial (MvPolynomial (Fin d) ℂ) := ∑ i ∈ Finset.range (r+1), monomial i (a i)
  have hc (i : ℕ) : P.coeff i = a i := by
    simp only [P, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · have h₁ : i ≠ r := by omega
      have h₂ : ¬ i < r := by omega
      simp [a,h₁,h₂]
  have hdeg : P.natDegree = r := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.2
      intro i hi
      rw [hc]
      simp [a, hi.ne', not_lt_of_ge hi.le]
    · apply le_natDegree_of_ne_zero
      simp [hc,a]
  have hm : P.Monic := by
    rw [Monic, leadingCoeff, hdeg, hc]
    simp [a]
  refine ⟨P,hm,hdeg,?_,?_⟩
  · intro i
    rw [hc]
    by_cases h₁ : i = r
    · simp [a,h₁]
    by_cases h₂ : i < r
    · simpa [a,h₁,h₂] using (hex i).choose_spec.1
    · simp [a,h₁,h₂]
  · intro x y
    obtain ⟨u,hu⟩ := hmax
    let v := x-u
    have hx : u+ (1 : ℂ) • v = x := by simp [v]
    obtain ⟨B,hB,Q,hQ,hdegQ,hcoeff,hroots,hgood⟩ :=
      sectionFamily_max hR h u v ⟨0, by simpa using hu⟩
    have hpoly (i : ℕ) : along u v (a i) = Q.coeff i := by
      apply Polynomial.eq_of_infinite_eval_eq
      apply hB.infinite_compl.mono
      intro t ht
      change (along u v (a i)).eval t = (Q.coeff i).eval t
      have ht' := hgood t ht
      have hdeg' := (hQ.natDegree_map (evalRingHom t)).trans (hdegQ.trans ht'.symm)
      have he := polyOfFiber_eq _ _ (hQ.map _) (hroots t) hdeg'
      rw [along_eval, ha i _ ht']
      simpa only [f, coeff_map, coe_evalRingHom] using congrArg (fun p : ℂ[X] => p.coeff i) he.symm
    have hp : P.map (MvPolynomial.eval x) = Q.map (evalRingHom 1) := by
      ext i
      rw [coeff_map,coeff_map,hc,← hpoly i,coe_evalRingHom,along_eval,hx]
    rw [hp]
    simpa only [hx] using hroots 1 y

end S93


open Polynomial UniqueFactorizationMonoid

namespace S93

private abbrev Biv := ℂ[X][X]

/-- Passing to the monic squarefree part over the fraction field descends
to the original polynomial ring and preserves zero sets after specialization. -/
theorem squarefree_monic_model (P : Biv) (hP : P.Monic) :
    ∃ Q : Biv, Q.Monic ∧ (Q.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable ∧
      Q ∣ P ∧ ∃ N : ℕ, P ∣ Q ^ N := by
  classical
  let f := algebraMap ℂ[X] (RatFunc ℂ)
  let p := P.map f
  let q := normalize (radical p)
  have hp : p ≠ 0 := (hP.map f).ne_zero
  have ha : Associated (radical p) q := associated_normalize _
  have hq : q.Monic := monic_normalize radical_ne_zero
  have hqd : q ∣ p := ha.dvd'.trans radical_dvd_self
  obtain ⟨Q,hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc ℂ) hP hqd
  have he : Q.map f = q := by simpa [hq.leadingCoeff] using hQ
  have hf : Function.Injective f := IsFractionRing.injective _ _
  have hm : Q.Monic := hf.monic_map_iff.mpr (he.symm ▸ hq)
  have hdiv : Q ∣ P := (map_dvd_map f hf hm).mp (he.symm ▸ hqd)
  have hs : q.Separable := PerfectField.separable_iff_squarefree.mpr
    (ha.squarefree_iff.mp squarefree_radical)
  obtain ⟨N,hn⟩ := exists_dvd_radical_self_pow hp
  have hn' : p ∣ q ^ N := hn.trans (pow_dvd_pow_of_dvd ha.dvd N)
  refine ⟨Q,hm,he.symm ▸ hs,hdiv,N,(map_dvd_map f hf hP).mp ?_⟩
  rw [Polynomial.map_pow,he]
  exact hn'

private noncomputable def bivEquiv : Biv ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm).trans
    (MvPolynomial.finSuccEquiv ℂ 1).symm

private lemma bipoly_coeff (P : Biv) (m : Fin 1 →₀ ℕ) (i : ℕ) :
    (bivEquiv P).coeff (m.cons i) = (P.coeff i).coeff (m 0) := by
  rw [← MvPolynomial.finSuccEquiv_coeff_coeff m (bivEquiv P) i]
  simp only [bivEquiv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, Polynomial.coe_mapAlgEquiv,
    Polynomial.coeff_map]
  change ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (P.coeff i)).coeff m = _
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
  rfl

private lemma bivTerm_degree (i : ℕ) (m : Fin 1 →₀ ℕ) :
    (m.cons i).degree = i + m 0 := by
  change (m.cons i).sum (fun _ e => e) = _
  rw [Finsupp.sum_cons, Finsupp.sum_fintype]
  · simp
  · simp

private lemma bivTotal_le (P : Biv)
    (h : ∀ i, (P.coeff i).natDegree ≤ P.natDegree-i) :
    (bivEquiv P).totalDegree ≤ P.natDegree := by
  classical
  apply Finset.sup_le
  intro s hs
  rw [← Finsupp.cons_tail s] at hs ⊢
  change (s.tail.cons (s 0)).degree ≤ P.natDegree
  rw [bivTerm_degree]
  have hne := MvPolynomial.mem_support_iff.mp hs
  rw [bipoly_coeff] at hne
  have hi : s 0 ≤ P.natDegree := le_natDegree_of_ne_zero (fun hz => hne (by simp [hz]))
  have hj : s.tail 0 ≤ (P.coeff (s 0)).natDegree := le_natDegree_of_ne_zero hne
  have := h (s 0)
  omega

private lemma bound_bivTerm (P : Biv) (i j : ℕ) (h : (P.coeff i).coeff j ≠ 0) :
    i+j ≤ (bivEquiv P).totalDegree := by
  let m : Fin 1 →₀ ℕ := Finsupp.single 0 j
  have hp : m.cons i ∈ (bivEquiv P).support := by
    apply MvPolynomial.mem_support_iff.mpr
    rw [bipoly_coeff]
    simpa [m] using h
  have hD := MvPolynomial.le_totalDegree hp
  change (m.cons i).degree ≤ _ at hD
  rw [bivTerm_degree] at hD
  simpa [m] using hD

private lemma bivTotal_ge (P : Biv) : P.natDegree ≤ (bivEquiv P).totalDegree := by
  by_cases h : P = 0
  · simp [h]
  let i := P.natDegree
  have hi : P.coeff i ≠ 0 := by simpa [i, coeff_natDegree] using leadingCoeff_ne_zero.mpr h
  have hh : (P.coeff i).coeff (P.coeff i).natDegree ≠ 0 := by
    rw [coeff_natDegree, leadingCoeff_ne_zero]
    exact hi
  exact Nat.le_trans (Nat.le_add_right _ _) (bound_bivTerm _ _ _ hh)

private lemma bivBounds_of_dvd {P Q : Biv} (hP : P ≠ 0) (h : Q ∣ P)
    (hdeg : ∀ i, (P.coeff i).natDegree ≤ P.natDegree-i) :
    ∀ i, (Q.coeff i).natDegree ≤ Q.natDegree-i := by
  obtain ⟨R,rfl⟩ := h
  have hQ : Q ≠ 0 := (mul_ne_zero_iff.mp hP).1
  have hR : R ≠ 0 := (mul_ne_zero_iff.mp hP).2
  have hb := bivTotal_le (Q*R) hdeg
  have hq : bivEquiv Q ≠ 0 := fun hz => hQ (bivEquiv.injective (hz.trans (map_zero _).symm))
  have hr : bivEquiv R ≠ 0 := fun hz => hR (bivEquiv.injective (hz.trans (map_zero _).symm))
  rw [map_mul, MvPolynomial.totalDegree_mul_of_isDomain hq hr,
    natDegree_mul hQ hR] at hb
  have hQdeg : (bivEquiv Q).totalDegree ≤ Q.natDegree := by
    have := bivTotal_ge R
    omega
  intro i
  by_cases hi : Q.coeff i = 0
  · simp [hi]
  have hbound := bound_bivTerm Q i (Q.coeff i).natDegree
    (by rwa [coeff_natDegree, leadingCoeff_ne_zero])
  omega

theorem reduced_plane_section (P : Biv) (hP : P.Monic)
    (hdeg : ∀ i, (P.coeff i).natDegree ≤ P.natDegree-i) :
    ∃ Q : Biv, Q.Monic ∧ (Q.map (algebraMap ℂ[X] (RatFunc ℂ))).Separable ∧
      (∀ i, (Q.coeff i).natDegree ≤ Q.natDegree-i) ∧
      ∀ t y : ℂ, (P.map (evalRingHom t)).eval y = 0 ↔
        (Q.map (evalRingHom t)).eval y = 0 := by
  obtain ⟨Q,hQ,hsep,hd,N,hpow⟩ := squarefree_monic_model P hP
  refine ⟨Q,hQ,hsep,bivBounds_of_dvd hP.ne_zero hd hdeg,?_⟩
  intro t y
  let ev : Biv →+* ℂ := (evalRingHom y).comp (Polynomial.mapRingHom (evalRingHom t))
  change ev P = 0 ↔ ev Q = 0
  constructor
  · intro hp
    have h := map_dvd ev hpow
    rw [map_pow, hp, zero_dvd_iff] at h
    exact eq_zero_of_pow_eq_zero h
  · intro hq
    have h := map_dvd ev hd
    rwa [hq, zero_dvd_iff] at h

end S93


open OMA.S_mo_413598

theorem mo413598_exists_exterior_point {n k : ℕ} (hn : 3 ≤ n)
    {X : Set (ComplexProjectiveSpace n)}
    (sections : ∀ (ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ),
      ℓ ≠ 0 → IsDegreeHypersurface n k (hyperplaneSection X ℓ)) :
    ∃ center, center ∉ X := by
  let ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  have hℓ : ℓ ≠ 0 := by
    intro hz
    exact one_ne_zero (show (1 : ℂ) = 0 from
      LinearMap.congr_fun hz (fun _ => 1))
  obtain ⟨e, p, hp, _, hsection⟩ := sections ℓ hℓ
  by_contra! h
  apply hp
  apply MvPolynomial.funext
  let Z : Set (Fin n → ℂ) := {v | MvPolynomial.eval v p = 0}
  have hclosed : IsClosed Z :=
    isClosed_eq p.continuous_eval continuous_const
  have hsubset : ({0} : Set (Fin n → ℂ))ᶜ ⊆ Z := by
    intro v hv
    have hv' : v ≠ 0 := hv
    have hw : e.symm v ≠ 0 := by
      intro he
      apply hv'
      simpa using congrArg e he
    have hmem : Projectivization.mk ℂ (e.symm v) hw ∈ hyperplaneSection X ℓ :=
      h _
    simpa [Z] using (hsection _ hw).mp hmem
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdense : Dense (({0} : Set (Fin n → ℂ))ᶜ) := dense_compl_singleton 0
  have hall := closure_minimal hsubset hclosed
  rw [hdense.closure_eq] at hall
  intro v
  simpa using (show MvPolynomial.eval v p = 0 from hall (Set.mem_univ v))
theorem mo413598_section_equation {n k : ℕ} {X : Set (ComplexProjectiveSpace n)}
    (ℓ : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (h : IsDegreeHypersurface n k (hyperplaneSection X ℓ)) :
    ∃ (d : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (p : MvPolynomial (Fin n) ℂ),
      p ≠ 0 ∧ p.IsHomogeneous k ∧
        ∀ (v : Fin (n + 1) → ℂ) (hv : v ≠ 0), ℓ v = 0 →
          (Projectivization.mk ℂ v hv ∈ X ↔ MvPolynomial.eval (d v) p = 0) := by
  obtain ⟨e, p, hp, hpHom, hsection⟩ := h
  obtain ⟨q, hq⟩ := (LinearMap.ker ℓ).exists_isCompl
  let r := (LinearMap.ker ℓ).projectionOnto q hq
  refine ⟨e.toLinearMap.comp r, p, hp, hpHom, ?_⟩
  intro v hv hℓv
  let w : LinearMap.ker ℓ := ⟨v, LinearMap.mem_ker.mpr hℓv⟩
  have hw : w ≠ 0 := by
    intro hz
    exact hv (congrArg Subtype.val hz)
  have heq := hsection w hw
  change Projectivization.map (LinearMap.ker ℓ).subtype
    (LinearMap.ker ℓ).subtype_injective (Projectivization.mk ℂ w hw) ∈ X ↔
      MvPolynomial.eval (e w) p = 0 at heq
  rw [Projectivization.map_mk] at heq
  have hrw : r v = w := Submodule.projectionOnto_apply_left hq w
  change Projectivization.mk ℂ v hv ∈ X ↔ MvPolynomial.eval (e (r v)) p = 0
  rw [hrw]
  exact heq



namespace S93

open Polynomial

private noncomputable def dropCoordinate : MvPolynomial (Fin 2) ℂ →+* ℂ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (Fin.cons 1 (fun _ : Fin 1 => Polynomial.X))

private lemma linear_eval_bound {d : ℕ} (p : MvPolynomial (Fin d) ℂ)
    (f : Fin d → ℂ[X]) (hf : ∀ i, (f i).natDegree ≤ 1) :
    (MvPolynomial.eval₂ Polynomial.C f p).natDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro s hs
  calc
    _ ≤ (C (p.coeff s)).natDegree + (∏ i ∈ s.support, f i ^ s i).natDegree :=
      natDegree_mul_le
    _ ≤ ∑ i ∈ s.support, (f i ^ s i).natDegree := by
      simp only [natDegree_C, zero_add]
      exact natDegree_prod_le _ _
    _ ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum fun i _ =>
      by simpa using natDegree_pow_le_of_le (s i) (hf i)
    _ ≤ p.totalDegree := MvPolynomial.le_totalDegree hs

private lemma dropCoordinate_degree (p : MvPolynomial (Fin 2) ℂ) :
    (dropCoordinate p).natDegree ≤ p.totalDegree := by
  apply linear_eval_bound
  intro i
  exact Fin.cases (by simp) (fun j => by simp) i

private lemma dropCoordinate_eval (p : MvPolynomial (Fin 2) ℂ) (t : ℂ) :
    (dropCoordinate p).eval t = MvPolynomial.eval (Fin.cons 1 (fun _ : Fin 1 => t)) p := by
  unfold dropCoordinate
  change (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C _ p) = _
  rw [MvPolynomial.eval₂_comp_left]
  change MvPolynomial.eval₂ _ _ p = MvPolynomial.eval₂ (RingHom.id _) _ p
  have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ :=
    RingHom.ext fun c => Polynomial.eval_C
  rw [hc]
  congr 1
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

private abbrev YAxis : Fin 3 → ℂ := Fin.cons 1 0

/-- Dehomogenizing with z=1 yields a monic polynomial in y if the equation
is nonzero at the y point at infinity. Its total degree equals its y degree. -/
theorem dehomogenized_monic {k : ℕ} (F : MvPolynomial (Fin 3) ℂ)
    (hF : F.IsHomogeneous k) (hAxis : F.eval YAxis ≠ 0) :
    ∃ P : ℂ[X][X], P.Monic ∧ P.natDegree = k ∧
      (∀ i, (P.coeff i).natDegree ≤ k-i) ∧
      ∀ t y : ℂ, (P.map (evalRingHom t)).eval y = 0 ↔
        F.eval (Fin.cons y (Fin.cons 1 fun _ : Fin 1 => t)) = 0 := by
  classical
  let G := MvPolynomial.finSuccEquiv ℂ 2 F
  have hbound (i : ℕ) (hi : G.coeff i ≠ 0) :
      (G.coeff i).totalDegree + i ≤ k :=
    (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le F i hi).trans hF.totalDegree_le
  have hzero (i : ℕ) (hi : k < i) : G.coeff i = 0 := by
    by_contra hne
    have := hbound i hne
    omega
  have hctr (i : ℕ) (hi : i ≠ k) : (G.coeff i).coeff 0 = 0 := by
    rw [MvPolynomial.finSuccEquiv_coeff_coeff]
    apply hF.coeff_eq_zero
    change (Finsupp.cons i (0 : Fin 2 →₀ ℕ)).degree ≠ k
    change (Finsupp.cons i (0 : Fin 2 →₀ ℕ)).sum (fun _ e => e) ≠ k
    rwa [Finsupp.sum_cons, Finsupp.sum_zero_index, add_zero]
  let c := (G.coeff k).coeff 0
  have hc : F.eval YAxis = c := by
    rw [MvPolynomial.eval_eq_eval_mv_eval' 0 1 F]
    change (G.map (MvPolynomial.eval 0)).eval 1 = c
    have he : G.map (MvPolynomial.eval 0) = monomial k c := by
      ext i
      rw [coeff_map, MvPolynomial.eval_zero, coeff_monomial]
      by_cases hi : i = k
      · subst i; simp [c, MvPolynomial.constantCoeff]
      · simp [c, Ne.symm hi, MvPolynomial.constantCoeff, hctr _ hi]
    rw [he]
    simp
  have hcn : c ≠ 0 := hc ▸ hAxis
  have hGk : G.coeff k = MvPolynomial.C c := by
    apply MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    have hne : G.coeff k ≠ 0 := fun h => hcn (by simp [c,h])
    have := hbound k hne
    omega
  let Q : ℂ[X][X] := G.map dropCoordinate
  let P : ℂ[X][X] := C (C (c⁻¹)) * Q
  have hcoeff (i : ℕ) : P.coeff i = C (c⁻¹) * dropCoordinate (G.coeff i) := by
    simp [P,Q,coeff_C_mul,coeff_map]
  have hPcoeff : P.coeff k = 1 := by
    rw [hcoeff,hGk]
    simp [dropCoordinate, ← C_mul, hcn]
  have hPdeg : P.natDegree = k := by
    apply le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.2
      intro i hi
      simp [hcoeff,hzero i hi]
    · apply le_natDegree_of_ne_zero
      simp [hPcoeff]
  refine ⟨P,by rw [Monic,leadingCoeff,hPdeg,hPcoeff],hPdeg,?_,?_⟩
  · intro i
    rw [hcoeff]
    by_cases h : G.coeff i = 0
    · simp [h]
    have H := hbound i h
    calc
      _ ≤ (C (c⁻¹)).natDegree + (dropCoordinate (G.coeff i)).natDegree := natDegree_mul_le
      _ ≤ (G.coeff i).totalDegree := by simpa using dropCoordinate_degree (G.coeff i)
      _ ≤ k-i := by omega
  · intro t y
    have hcomp : (evalRingHom t).comp dropCoordinate =
        MvPolynomial.eval (Fin.cons 1 (fun _ : Fin 1 => t)) :=
      RingHom.ext fun p => dropCoordinate_eval p t
    rw [show (P.map (evalRingHom t)).eval y = c⁻¹ *
        (G.map (MvPolynomial.eval (Fin.cons 1 (fun _ : Fin 1 => t)))).eval y by
      simp [P,Q, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hcomp]]
    rw [← MvPolynomial.eval_eq_eval_mv_eval']
    simp [hcn]

private abbrev Ambient (d : ℕ) := Fin (d+2) → ℂ

private def chartRep {d : ℕ} (T : Ambient d ≃ₗ[ℂ] Ambient d) (y : ℂ) (x : Fin d → ℂ) :
    Ambient d := T (Fin.cons y (Fin.cons 1 x))

private lemma chartRep_ne {d : ℕ} (T : Ambient d ≃ₗ[ℂ] Ambient d) (y : ℂ) (x : Fin d → ℂ) :
    chartRep T y x ≠ 0 := by
  intro h
  have h' : (Fin.cons y (Fin.cons 1 x) : Ambient d) = 0 := by
    apply T.injective
    simpa [chartRep] using h
  exact one_ne_zero (show (1 : ℂ) = 0 from congrFun h' (Fin.succ 0))

private def exteriorRep {d : ℕ} (T : Ambient d ≃ₗ[ℂ] Ambient d) : Ambient d :=
  T (Fin.cons 1 0)

private lemma exteriorRep_ne {d : ℕ} (T : Ambient d ≃ₗ[ℂ] Ambient d) : exteriorRep T ≠ 0 := by
  intro h
  have h' : (Fin.cons 1 0 : Ambient d) = 0 := by
    apply T.injective
    simpa [exteriorRep] using h
  exact one_ne_zero (show (1 : ℂ) = 0 from congrFun h' 0)

private lemma hyperplane_of_three {d : ℕ} (hd : 2 ≤ d) (x y z : Ambient d) :
    ∃ ℓ : Ambient d →ₗ[ℂ] ℂ, ℓ ≠ 0 ∧ ℓ x = 0 ∧ ℓ y = 0 ∧ ℓ z = 0 := by
  classical
  let v : Fin 3 → Ambient d := ![x,y,z]
  let S := Submodule.span ℂ (Set.range v)
  have hS : S < ⊤ := by
    refine lt_of_le_of_ne le_top (fun h => ?_)
    have H := finrank_le_of_span_eq_top h
    simp at H
    omega
  obtain ⟨ℓ,hℓ,hKer⟩ := S.exists_le_ker_of_lt_top hS
  have h (i : Fin 3) : ℓ (v i) = 0 := LinearMap.mem_ker.mp (hKer (Submodule.subset_span (Set.mem_range_self i)))
  exact ⟨ℓ,hℓ,h 0,h 1,h 2⟩

theorem affine_line_equation {d k : ℕ} (hd : 2 ≤ d) {X : Set (ComplexProjectiveSpace (d+1))}
    (sections : ∀ ℓ : Ambient d →ₗ[ℂ] ℂ, ℓ ≠ 0 → IsDegreeHypersurface (d+1) k (hyperplaneSection X ℓ))
    (T : Ambient d ≃ₗ[ℂ] Ambient d)
    (hEx : Projectivization.mk ℂ (exteriorRep T) (exteriorRep_ne T) ∉ X)
    (u v : Fin d → ℂ) :
    ∃ P : ℂ[X][X], P.Monic ∧ P.natDegree = k ∧
      (∀ i, (P.coeff i).natDegree ≤ k-i) ∧
      ∀ t y : ℂ, Projectivization.mk ℂ (chartRep T y (u+t • v)) (chartRep_ne T y _) ∈ X ↔
        (P.map (evalRingHom t)).eval y = 0 := by
  let a := exteriorRep T
  let b := chartRep T 0 u
  let c := T (Fin.cons 0 (Fin.cons 0 v))
  obtain ⟨ℓ,hℓ,ha,hb,hc⟩ := hyperplane_of_three hd a b c
  obtain ⟨L,p,_,hhom,hsec⟩ := mo413598_section_equation ℓ (sections ℓ hℓ)
  let coord (i : Fin (d+1)) : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C (L a i) * MvPolynomial.X 0 +
      MvPolynomial.C (L b i) * MvPolynomial.X 1 +
      MvPolynomial.C (L c i) * MvPolynomial.X 2
  let F : MvPolynomial (Fin 3) ℂ := MvPolynomial.eval₂ MvPolynomial.C coord p
  have hcoord (i : Fin (d+1)) : (coord i).IsHomogeneous 1 := by
    apply MvPolynomial.IsHomogeneous.add
    · exact (MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
    · exact MvPolynomial.isHomogeneous_C_mul_X _ _
  have hF : F.IsHomogeneous k := by
    simpa using hhom.eval₂ MvPolynomial.C coord (MvPolynomial.isHomogeneous_C _) hcoord
  have hFE (y z t : ℂ) :
      F.eval ![y,z,t] = p.eval (L (y • a + z • b + t • c)) := by
    unfold F
    rw [MvPolynomial.eval₂_comp_left]
    change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ (RingHom.id _) _ _
    rw [show (MvPolynomial.eval ![y,z,t]).comp MvPolynomial.C = RingHom.id ℂ from
      RingHom.ext fun x => MvPolynomial.eval_C x]
    congr 1
    funext i
    simp [coord, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hAxis : F.eval YAxis ≠ 0 := by
    have hEq : YAxis = ![1,0,0] := by ext i; fin_cases i <;> rfl
    rw [hEq, hFE]
    simp only [one_smul, zero_smul, add_zero]
    exact fun h => hEx ((hsec a (exteriorRep_ne T) ha).2 h)
  obtain ⟨P,hm,hdp,hcoeff,hP⟩ := dehomogenized_monic F hF hAxis
  refine ⟨P,hm,hdp,hcoeff,?_⟩
  intro t y
  have hEq : Fin.cons y (Fin.cons 1 fun _ : Fin 1 => t) = ![y,1,t] := by
    ext i; fin_cases i <;> rfl
  have hA : chartRep T y (u+t • v) = y • a + b + t • c := by
    change T (Fin.cons y (Fin.cons 1 (u+t • v))) =
      y • T (Fin.cons 1 0) + T (Fin.cons 0 (Fin.cons 1 u)) + t • T (Fin.cons 0 (Fin.cons 0 v))
    rw [← T.map_smul, ← T.map_smul]
    -- Combine the three standard-coordinate vectors before applying T.
    rw [← T.map_add, ← T.map_add]
    congr 1
    ext i
    refine Fin.cases (by simp) (fun j => ?_) i
    refine Fin.cases (by simp) (fun r => ?_) j
    simp [Pi.add_apply, Pi.smul_apply, Fin.cons_succ]
  have hzero : ℓ (chartRep T y (u+t • v)) = 0 := by simp [hA,ha,hb,hc]
  rw [hP t y, hEq, hFE, one_smul, ← hA]
  exact hsec _ (chartRep_ne T y _) hzero

end S93

namespace S93

open Polynomial

private lemma exterior_coordinates {d : ℕ} (p : Ambient d) (hp : p ≠ 0) :
    ∃ T : Ambient d ≃ₗ[ℂ] Ambient d, exteriorRep T = p := by
  classical
  have H : LinearIndepOn ℂ id {p} := (linearIndepOn_singleton_iff ℂ).mpr hp
  let I := ↥(H.extend (Set.subset_univ {p}))
  let B : Module.Basis I ℂ (Ambient d) := Module.Basis.extend H
  let _ : Fintype I := FiniteDimensional.fintypeBasisIndex B
  have hcard : Fintype.card (Fin (d+2)) = Fintype.card I := by
    rw [← Module.finrank_eq_card_basis B]
    simp [Ambient]
  let e : Fin (d+2) ≃ I := Fintype.equivOfCardEq hcard
  let j : I := ⟨p, Module.Basis.subset_extend H (Set.mem_singleton p)⟩
  let e' := (Equiv.swap 0 (e.symm j)).trans e
  have hE : e' 0 = j := by simp [e']
  let B' := B.reindex e'.symm
  have hB : B' 0 = p := by
    change (B.reindex e'.symm) 0 = p
    rw [Module.Basis.reindex_apply, Equiv.symm_symm, hE]
    exact Module.Basis.extend_apply_self H j
  refine ⟨B'.equivFun.symm, ?_⟩
  change B'.equivFun.symm (Fin.cons 1 0) = p
  apply B'.equivFun.injective
  rw [LinearEquiv.apply_symm_apply, ← hB]
  ext i
  rw [Module.Basis.equivFun_self]
  refine Fin.cases (by simp) (fun j => ?_) i
  simp [Fin.cons_succ, Ne.symm (Fin.succ_ne_zero j)]

theorem affine_reconstruction_of_sections {d k : ℕ} (hd : 2 ≤ d)
    {X : Set (ComplexProjectiveSpace (d+1))}
    (sections : ∀ ℓ : Ambient d →ₗ[ℂ] ℂ, ℓ ≠ 0 → IsDegreeHypersurface (d+1) k (hyperplaneSection X ℓ)) :
    ∃ (T : Ambient d ≃ₗ[ℂ] Ambient d) (r : ℕ)
      (P : Polynomial (MvPolynomial (Fin d) ℂ)), r ≤ k ∧ P.Monic ∧ P.natDegree = r ∧
        (∀ i, (P.coeff i).totalDegree ≤ r-i) ∧
        Projectivization.mk ℂ (exteriorRep T) (exteriorRep_ne T) ∉ X ∧
        (∃ u, (P.map (MvPolynomial.eval u)).Separable) ∧
        ∀ x y, Projectivization.mk ℂ (chartRep T y x) (chartRep_ne T y x) ∈ X ↔
          (P.map (MvPolynomial.eval x)).eval y = 0 := by
  classical
  obtain ⟨o,ho⟩ := mo413598_exists_exterior_point (by omega : 3 ≤ d+1) sections
  obtain ⟨T,hT⟩ := exterior_coordinates o.rep o.rep_nonzero
  have hEx : Projectivization.mk ℂ (exteriorRep T) (exteriorRep_ne T) ∉ X := by
    have H : Projectivization.mk ℂ (exteriorRep T) (exteriorRep_ne T) = o := by
      convert Projectivization.mk_rep o using 1
      congr
    rwa [H]
  let I (x : Fin d → ℂ) : Set ℂ := {y | Projectivization.mk ℂ (chartRep T y x) (chartRep_ne T y x) ∈ X}
  have hI (x : Fin d → ℂ) : (I x).Finite ∧ (I x).ncard ≤ k := by
    obtain ⟨P,hP,hdeg,_,hEq⟩ := affine_line_equation hd sections T hEx x 0
    let Q := P.map (evalRingHom (0:ℂ))
    have hQ : Q.Monic := hP.map _
    have hEq' : I x = Q.rootSet ℂ := by
      ext y
      change Projectivization.mk ℂ (chartRep T y x) (chartRep_ne T y x) ∈ X ↔ _
      rw [mem_rootSet_of_ne hQ.ne_zero]
      simpa using hEq 0 y
    rw [hEq']
    exact ⟨Q.rootSet_finite ℂ, (Q.ncard_rootSet_le ℂ).trans_eq ((hP.natDegree_map _).trans hdeg)⟩
  let R (x : Fin d → ℂ) : Finset ℂ := (hI x).1.toFinset
  have hR (x : Fin d → ℂ) : (R x).card ≤ k := by
    change ((hI x).1.toFinset).card ≤ k
    rw [← Set.ncard_eq_toFinset_card _ (hI x).1]
    exact (hI x).2
  have hFamily : SectionFamily R := by
    intro u v
    obtain ⟨P,hP,hdeg,hcoeff,hEq⟩ := affine_line_equation hd sections T hEx u v
    obtain ⟨Q,hQ,hsep,hqcoeff,hroots⟩ := reduced_plane_section P hP
      (by simpa only [hdeg] using hcoeff)
    refine ⟨Q,hQ,hsep,hqcoeff,?_⟩
    intro t y
    exact (by simpa [R,I] using hEq t y :
      y ∈ R (u+t • v) ↔ (P.map (evalRingHom t)).eval y = 0).trans (hroots t y)
  have ex : ∃ r : ℕ, ∀ x, (R x).card ≤ r := ⟨k,hR⟩
  let r := Nat.find ex
  have hr : ∀ x, (R x).card ≤ r := Nat.find_spec ex
  have hm : ∃ x, (R x).card = r := by
    by_contra! h
    have hlt : ∀ x, (R x).card < r := fun x => lt_of_le_of_ne (hr x) (h x)
    have hrpos : 0 < r := (Nat.zero_le _).trans_lt (hlt 0)
    have H : ∀ x, (R x).card ≤ r-1 := by intro x; have := hlt x; omega
    have := Nat.find_min' ex H
    change r ≤ r-1 at this
    omega
  obtain ⟨P,hP,hdeg,hcoeff,hroots⟩ := affine_fiber_reconstruction R hr hm hFamily
  refine ⟨T,r,P,Nat.find_min' ex hR,hP,hdeg,hcoeff,hEx,?_,?_⟩
  · obtain ⟨u,hu⟩ := hm
    let Q := P.map (MvPolynomial.eval u)
    have hQ : Q.Monic := hP.map _
    have hset : Q.rootSet ℂ = ↑(R u) := by
      ext y
      rw [mem_rootSet_of_ne hQ.ne_zero]
      exact (hroots u y).symm
    have hc : Fintype.card (Q.rootSet ℂ) = Q.natDegree := by
      calc
        Fintype.card (Q.rootSet ℂ) = Fintype.card (R u) := Fintype.card_congr (Set.equivOfEq hset)
        _ = r := by simpa using hu
        _ = Q.natDegree := ((hP.natDegree_map _).trans hdeg).symm
    exact ⟨u,(card_rootSet_eq_natDegree_iff_of_splits hQ.ne_zero (IsAlgClosed.splits _)).1 hc⟩
  intro x y
  simpa [R,I] using hroots x y

end S93

namespace S93

open Polynomial

private noncomputable def homogenizeAtHead {d : ℕ} (n : ℕ)
    (P : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin (d+1)) ℂ :=
  ∑ j ∈ Finset.range (n+1), MvPolynomial.X 0 ^ (n-j) *
    MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent j P)

private lemma homogenizeAtHead_homogeneous {d n : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    (homogenizeAtHead n P).IsHomogeneous n := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j hj
  have H := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin (d+1)) (n-j)).mul
    ((MvPolynomial.homogeneousComponent_isHomogeneous j P).rename_isHomogeneous (f := Fin.succ))
  simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hj))] using H

private lemma homogenizeAtHead_eval {d n : ℕ} (P : MvPolynomial (Fin d) ℂ)
    (hP : P.totalDegree ≤ n) (x : Fin d → ℂ) :
    (homogenizeAtHead n P).eval (Fin.cons 1 x) = P.eval x := by
  have hs : ∑ j ∈ Finset.range (n+1), MvPolynomial.homogeneousComponent j P = P := by
    calc
      _ = ∑ j ∈ Finset.range (P.totalDegree+1), MvPolynomial.homogeneousComponent j P := by
        symm
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hP))
        intro i _ hi
        apply MvPolynomial.homogeneousComponent_eq_zero
        simp only [Finset.mem_range, not_lt] at hi
        omega
      _ = P := MvPolynomial.sum_homogeneousComponent P
  unfold homogenizeAtHead
  simp only [map_sum, map_mul, map_pow, MvPolynomial.eval_X, Fin.cons_zero, one_pow, one_mul,
    MvPolynomial.eval_rename]
  change ∑ j ∈ Finset.range (n+1), MvPolynomial.eval x (MvPolynomial.homogeneousComponent j P) = _
  rw [← map_sum, hs]

private lemma homogeneous_eval_smul {d n : ℕ} {P : MvPolynomial (Fin d) ℂ} (hP : P.IsHomogeneous n)
    (a : ℂ) (x : Fin d → ℂ) :
    P.eval (a • x) = a^n * P.eval x := by
  change MvPolynomial.eval₂ (RingHom.id _) (a • x) P =
    a^n * MvPolynomial.eval₂ (RingHom.id _) x P
  simp only [MvPolynomial.eval₂_eq, RingHom.id_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, ← hP.degree_eq_sum_deg_support hs]
  ring

private lemma homogeneous_chart_extension {d n : ℕ} {P Q : MvPolynomial (Fin (d+1)) ℂ}
    (hP : P.IsHomogeneous n) (hQ : Q.IsHomogeneous n)
    (h : ∀ x : Fin d → ℂ, P.eval (Fin.cons 1 x) = Q.eval (Fin.cons 1 x)) : P = Q := by
  have hoff (a : ℂ) (ha : a ≠ 0) (x : Fin d → ℂ) :
      P.eval (Fin.cons a x) = Q.eval (Fin.cons a x) := by
    have H : a • Fin.cons 1 (a⁻¹ • x) = Fin.cons a x := by
      ext i
      refine Fin.cases (by simp [Pi.smul_apply]) (fun j => ?_) i
      simp [Pi.smul_apply, smul_eq_mul, ha]
    rw [← H, homogeneous_eval_smul hP, homogeneous_eval_smul hQ, h]
  apply MvPolynomial.funext
  intro x
  let u := Fin.cons 0 (Fin.tail x)
  let v : Fin (d+1) → ℂ := Fin.cons 1 0
  have huv (a : ℂ) : u + a • v = Fin.cons a (Fin.tail x) := by
    ext i
    exact Fin.cases (by simp [u,v,Pi.smul_apply, Pi.add_apply, smul_eq_mul])
      (fun j => by simp [u,v,Pi.smul_apply, Pi.add_apply, smul_eq_mul]) i
  have H : along u v P = along u v Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton (0 : ℂ)).infinite_compl.mono
    intro a ha
    change (along u v P).eval a = (along u v Q).eval a
    rw [along_eval, along_eval, huv]
    exact hoff a ha _
  have hx := congrArg (Polynomial.eval (x 0)) H
  simpa only [along_eval,huv,Fin.cons_self_tail] using hx

private lemma homogenizeAtHead_mul {d i j : ℕ} {P Q : MvPolynomial (Fin d) ℂ}
    (hP : P.totalDegree ≤ i) (hQ : Q.totalDegree ≤ j) :
    homogenizeAtHead (i+j) (P*Q) = homogenizeAtHead i P * homogenizeAtHead j Q := by
  apply homogeneous_chart_extension (homogenizeAtHead_homogeneous _)
    ((homogenizeAtHead_homogeneous P).mul (homogenizeAtHead_homogeneous Q))
  intro x
  rw [map_mul, homogenizeAtHead_eval _ hP, homogenizeAtHead_eval _ hQ,
    homogenizeAtHead_eval _ ((MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hP hQ)), map_mul]

private lemma homogenizeAtHead_pow {d n m : ℕ} {P : MvPolynomial (Fin d) ℂ}
    (hP : P.totalDegree ≤ n) :
    homogenizeAtHead (m*n) (P^m) = (homogenizeAtHead n P)^m := by
  have hdeg := (MvPolynomial.totalDegree_pow P m).trans (Nat.mul_le_mul_left m hP)
  apply homogeneous_chart_extension (homogenizeAtHead_homogeneous _)
    (by simpa [Nat.mul_comm] using (homogenizeAtHead_homogeneous (n := n) P).pow m)
  intro x
  rw [map_pow, homogenizeAtHead_eval _ hP, homogenizeAtHead_eval _ hdeg, map_pow]

end S93


namespace S93

open Polynomial OMA.S_mo_413598
open scoped Topology

private theorem close_root {P : ℂ[X]} (hP : P.Monic) {y : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hsmall : ‖P.eval y‖ < ε ^ P.natDegree) :
    ∃ a : ℂ, P.eval a = 0 ∧ dist y a < ε := by
  classical
  by_contra! h
  have hs : P.Splits := IsAlgClosed.splits _
  have bound (s : Multiset ℂ) (hc : ∀ a ∈ s, ε ≤ ‖y-a‖) :
      ε ^ s.card ≤ (s.map fun a => ‖y-a‖).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons]
      exact mul_le_mul (hc a (by simp)) (ih fun b hb => hc b (by simp [hb]))
        (by positivity) (norm_nonneg _)
  have prod_norm (s : Multiset ℂ) :
      ‖(s.map fun a => y-a).prod‖ = (s.map fun a => ‖y-a‖).prod := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [ih]
  have he : ‖P.eval y‖ = (P.roots.map fun a => ‖y-a‖).prod :=
    congrArg norm (hs.eval_eq_prod_roots_of_monic hP y) |>.trans (prod_norm _)
  rw [he, hs.natDegree_eq_card_roots] at hsmall
  exact hsmall.not_ge (bound _ fun a ha =>
    by simpa [dist_eq_norm] using h a ((mem_roots hP.ne_zero).mp ha))

private noncomputable def planeEval (P : Biv) (yz : ℂ × ℂ) : ℂ :=
  (P.map (evalRingHom yz.2)).eval yz.1

private theorem planeEval_cont (P : Biv) : Continuous (planeEval P) := by
  have he (yz : ℂ × ℂ) : planeEval P yz =
      ∑ i ∈ P.support, (P.coeff i).eval yz.2 * yz.1 ^ i := by
    let f : Biv →+* ℂ := (evalRingHom yz.1).comp (Polynomial.mapRingHom (evalRingHom yz.2))
    have h := congrArg f P.as_sum_support
    rw [map_sum] at h
    simpa [f, planeEval, Polynomial.map_monomial, eval_monomial] using h
  rw [funext he]
  exact continuous_finsetSum _ (fun i _ =>
    ((P.coeff i).continuous.comp continuous_snd).mul (continuous_fst.pow i))

private theorem root_in_closure {P : Biv} (hP : P.Monic) {y : ℂ}
    (hy : planeEval P (y,0) = 0) :
    (y,0) ∈ closure {yz : ℂ × ℂ | yz.2 ≠ 0 ∧ planeEval P yz = 0} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpos : 0 < ε ^ P.natDegree := pow_pos hε _
  have hcont : Continuous fun z : ℂ => ‖planeEval P (y,z)‖ :=
    ((planeEval_cont P).comp (continuous_const.prodMk continuous_id)).norm
  have hmem : {z | ‖planeEval P (y,z)‖ < ε ^ P.natDegree} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt hcont continuous_const).mem_nhds (by simpa [hy] using hpos)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let z : ℂ := ((min δ ε / 2 : ℝ) : ℂ)
  have hmin : 0 < min δ ε := lt_min hδ hε
  have hz0 : 0 < min δ ε / 2 := by positivity
  have hz : z ≠ 0 := by
    change ((min δ ε / 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast hz0.ne' 
  have hdist : dist z 0 < min δ ε := by
    rw [dist_zero_right]
    change ‖((min δ ε / 2 : ℝ) : ℂ)‖ < _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]
    linarith
  have hzsmall : ‖planeEval P (y,z)‖ < ε ^ P.natDegree :=
    hball (Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _)))
  let Q : ℂ[X] := P.map (evalRingHom z)
  have hQ : Q.Monic := hP.map _
  have hdeg : Q.natDegree = P.natDegree := hP.natDegree_map _
  have hnorm : ‖Q.eval y‖ < ε ^ Q.natDegree := hdeg.symm ▸ hzsmall
  obtain ⟨a, ha, had⟩ := close_root hQ hε hnorm
  refine ⟨(a,z), ⟨hz,ha⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨had, by simpa [dist_comm] using hdist.trans_le (min_le_right δ ε)⟩

private theorem plane_roots_eq_at_zero {P Q : Biv} (hP : P.Monic) (hQ : Q.Monic)
    (h : ∀ z ≠ (0 : ℂ), ∀ y : ℂ, planeEval P (y,z) = 0 ↔ planeEval Q (y,z) = 0)
    (y : ℂ) : planeEval P (y,0) = 0 ↔ planeEval Q (y,0) = 0 := by
  have imp (A B : Biv) (hA : A.Monic)
      (hp : ∀ z ≠ (0 : ℂ), ∀ y : ℂ, planeEval A (y,z) = 0 → planeEval B (y,z) = 0)
      (ha : planeEval A (y,0) = 0) : planeEval B (y,0) = 0 := by
    have hc : IsClosed {yz | planeEval B yz = 0} :=
      isClosed_eq (planeEval_cont B) continuous_const
    refine closure_minimal ?_ hc (root_in_closure hA ha)
    rintro ⟨a,z⟩ ⟨hz,ha'⟩
    exact hp z hz a ha'
  exact ⟨imp P Q hP (fun z hz y => (h z hz y).1), imp Q P hQ (fun z hz y => (h z hz y).2)⟩

private noncomputable def projectivePolynomial {d : ℕ} (r : ℕ)
    (P : Polynomial (MvPolynomial (Fin d) ℂ)) : MvPolynomial (Fin (d+2)) ℂ :=
  ∑ i ∈ Finset.range (r+1), MvPolynomial.rename Fin.succ (homogenizeAtHead (r-i) (P.coeff i)) *
    MvPolynomial.X 0 ^ i

private theorem projectivePolynomial_homogeneous {d r : ℕ} (P : Polynomial (MvPolynomial (Fin d) ℂ)) :
    (projectivePolynomial r P).IsHomogeneous r := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  have H := ((homogenizeAtHead_homogeneous (n := r-i) (P.coeff i)).rename_isHomogeneous
    (f := Fin.succ)).mul (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin (d+2)) i)
  simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))] using H

private theorem projectivePolynomial_chart {d r : ℕ} {P : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hdeg : P.natDegree = r) (hc : ∀ i, (P.coeff i).totalDegree ≤ r-i)
    (x : Fin d → ℂ) (y : ℂ) :
    (projectivePolynomial r P).eval (Fin.cons y (Fin.cons 1 x)) =
      (P.map (MvPolynomial.eval x)).eval y := by
  have he : P = ∑ i ∈ Finset.range (r+1), monomial i (P.coeff i) := by
    exact (sum_monomial_eq P).symm.trans (sum_over_range' P (by simp) (r+1) (by omega))
  unfold projectivePolynomial
  simp only [map_sum, map_mul, MvPolynomial.eval_rename, Function.comp_def, Fin.cons_succ,
    map_pow, MvPolynomial.eval_X, Fin.cons_zero, homogenizeAtHead_eval _ (hc _)]
  let f : Polynomial (MvPolynomial (Fin d) ℂ) →+* ℂ :=
    (evalRingHom y).comp (Polynomial.mapRingHom (MvPolynomial.eval x))
  have h := congrArg f he
  rw [map_sum] at h
  simpa [f, Polynomial.map_monomial, eval_monomial] using h.symm

private theorem projectivePolynomial_axis {d r : ℕ} {P : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hm : P.Monic) (hdeg : P.natDegree = r) :
    (projectivePolynomial r P).eval (Fin.cons 1 0) = 1 := by
  unfold projectivePolynomial
  simp only [map_sum, map_mul, MvPolynomial.eval_rename, Function.comp_def, Fin.cons_succ,
    map_pow, MvPolynomial.eval_X, Fin.cons_zero, one_pow, mul_one]
  rw [Finset.sum_eq_single r]
  · have H : P.coeff r = 1 := hdeg ▸ hm.coeff_natDegree
    simp [homogenizeAtHead, H]
  · intro i hi hir
    have hpos : r-i ≠ 0 := by
      have := Finset.mem_range.mp hi
      omega
    let B := homogenizeAtHead (r-i) (P.coeff i)
    have hB := homogeneous_eval_smul (homogenizeAtHead_homogeneous (n := r-i) (P.coeff i))
      (0 : ℂ) (0 : Fin (d+1) → ℂ)
    simpa [B, zero_pow hpos] using hB
  · simp


private noncomputable def restrictThree {m : ℕ} (p : MvPolynomial (Fin m) ℂ)
    (a b c : Fin m → ℂ) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.eval₂ MvPolynomial.C (fun i =>
    MvPolynomial.C (a i) * MvPolynomial.X 0 +
      MvPolynomial.C (b i) * MvPolynomial.X 1 +
      MvPolynomial.C (c i) * MvPolynomial.X 2) p

private theorem restrictThree_homogeneous {m k : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp : p.IsHomogeneous k) (a b c : Fin m → ℂ) :
    (restrictThree p a b c).IsHomogeneous k := by
  let f (i : Fin m) : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.C (a i) * MvPolynomial.X 0 +
      MvPolynomial.C (b i) * MvPolynomial.X 1 +
      MvPolynomial.C (c i) * MvPolynomial.X 2
  have hf (i : Fin m) : (f i).IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_C_mul_X _ _).add
      (MvPolynomial.isHomogeneous_C_mul_X _ _)).add (MvPolynomial.isHomogeneous_C_mul_X _ _)
  simpa [restrictThree, f] using hp.eval₂ MvPolynomial.C f (MvPolynomial.isHomogeneous_C _) hf

private theorem restrictThree_eval {m : ℕ} (p : MvPolynomial (Fin m) ℂ) (a b c : Fin m → ℂ)
    (y z t : ℂ) :
    (restrictThree p a b c).eval ![y,z,t] = p.eval (y • a + z • b + t • c) := by
  unfold restrictThree
  rw [MvPolynomial.eval₂_comp_left]
  change MvPolynomial.eval₂ _ _ _ = MvPolynomial.eval₂ (RingHom.id _) _ _
  rw [show (MvPolynomial.eval ![y,z,t]).comp MvPolynomial.C = RingHom.id ℂ from
    RingHom.ext fun x => MvPolynomial.eval_C x]
  congr 1
  funext i
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem restrictThree_axis {m : ℕ} (p : MvPolynomial (Fin m) ℂ) (a b c : Fin m → ℂ) :
    (restrictThree p a b c).eval YAxis = p.eval a := by
  have he : YAxis = ![1,0,0] := by ext i; fin_cases i <;> rfl
  rw [he, restrictThree_eval]
  simp

private theorem monic_on_plane {m k : ℕ} {p : MvPolynomial (Fin m) ℂ}
    (hp : p.IsHomogeneous k) {a b c : Fin m → ℂ} (ha : p.eval a ≠ 0) :
    ∃ Q : Biv, Q.Monic ∧ Q.natDegree = k ∧
      ∀ y t : ℂ, planeEval Q (y,t) = 0 ↔ p.eval (y • a + b + t • c) = 0 := by
  let F := restrictThree p a b c
  have hF : F.IsHomogeneous k := restrictThree_homogeneous hp a b c
  have hAxis : F.eval YAxis ≠ 0 := by simpa [F,restrictThree_axis] using ha
  obtain ⟨Q,hQ,hdeg,_,hEq⟩ := dehomogenized_monic F hF hAxis
  refine ⟨Q,hQ,hdeg,fun y t => ?_⟩
  have he : Fin.cons y (Fin.cons 1 fun _ : Fin 1 => t) = ![y,1,t] := by
    ext i
    fin_cases i <;> rfl
  have hv : F.eval (Fin.cons y (Fin.cons 1 fun _ : Fin 1 => t)) =
      p.eval (y • a + b + t • c) := by
    change (restrictThree p a b c).eval _ = _
    rw [he, restrictThree_eval, one_smul]
  exact (hEq t y).trans (hv ▸ Iff.rfl)

private theorem section_on_plane {d k : ℕ} (hd : 2 ≤ d) {X : Set (ComplexProjectiveSpace (d+1))}
    (sections : ∀ ℓ : Ambient d →ₗ[ℂ] ℂ, ℓ ≠ 0 →
      IsDegreeHypersurface (d+1) k (hyperplaneSection X ℓ))
    {a b c : Ambient d} (ha : a ≠ 0) (hEx : Projectivization.mk ℂ a ha ∉ X)
    (hNe : ∀ y t : ℂ, y • a + b + t • c ≠ 0) :
    ∃ Q : Biv, Q.Monic ∧ Q.natDegree = k ∧
      ∀ y t : ℂ, Projectivization.mk ℂ (y • a + b + t • c) (hNe y t) ∈ X ↔
        planeEval Q (y,t) = 0 := by
  obtain ⟨ℓ,hℓ,hℓa,hℓb,hℓc⟩ := hyperplane_of_three hd a b c
  obtain ⟨L,p,_,hp,hsec⟩ := mo413598_section_equation ℓ (sections ℓ hℓ)
  have han : p.eval (L a) ≠ 0 := fun h => hEx ((hsec a ha hℓa).2 h)
  obtain ⟨Q,hQ,hdeg,hEq⟩ := monic_on_plane hp (b := L b) (c := L c) han
  refine ⟨Q,hQ,hdeg,fun y t => ?_⟩
  exact (hsec _ (hNe y t) (by simp [hℓa,hℓb,hℓc])).trans
    ((by simpa using hEq y t) : _ ↔ p.eval (L (y • a + b + t • c)) = 0).symm

private def coordVec {d : ℕ} (y z : ℂ) (x : Fin d → ℂ) : Ambient d :=
  Fin.cons y (Fin.cons z x)

private theorem coordVec_ne_of_tail {d : ℕ} (y z : ℂ) {x : Fin d → ℂ} (hx : x ≠ 0) :
    coordVec y z x ≠ 0 := by
  intro he
  apply hx
  funext i
  simpa [coordVec] using congrFun he i.succ.succ

private theorem coordVec_exterior_plane {d : ℕ} (x : Fin d → ℂ) (y z : ℂ) :
    y • (Fin.cons 1 0 : Ambient d) + coordVec 0 0 x + z • coordVec 0 1 0 = coordVec y z x := by
  ext i
  refine Fin.cases (by simp [coordVec,Pi.smul_apply,Pi.add_apply]) (fun j => ?_) i
  refine Fin.cases (by simp [coordVec,Pi.smul_apply,Pi.add_apply]) (fun k => ?_) j
  simp [coordVec,Pi.smul_apply,Pi.add_apply]

private theorem coordVec_smul_chart {d : ℕ} (y z : ℂ) (hz : z ≠ 0) (x : Fin d → ℂ) :
    coordVec y z x = z • coordVec (y/z) 1 (z⁻¹ • x) := by
  ext i
  refine Fin.cases (by simp [coordVec,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv, hz,mul_left_comm])
    (fun j => ?_) i
  refine Fin.cases (by simp [coordVec,Pi.smul_apply]) (fun k => ?_) j
  simp [coordVec,Pi.smul_apply,smul_eq_mul,hz]

private theorem off_infinity {d r : ℕ} {X : Set (ComplexProjectiveSpace (d+1))}
    (T : Ambient d ≃ₗ[ℂ] Ambient d) {P : Polynomial (MvPolynomial (Fin d) ℂ)}
    (hdeg : P.natDegree = r) (hc : ∀ i, (P.coeff i).totalDegree ≤ r-i)
    (haff : ∀ x y, Projectivization.mk ℂ (chartRep T y x) (chartRep_ne T y x) ∈ X ↔
          (P.map (MvPolynomial.eval x)).eval y = 0)
    (x : Fin d → ℂ) (y z : ℂ) (hz : z ≠ 0) (hNe : T (coordVec y z x) ≠ 0) :
    Projectivization.mk ℂ (T (coordVec y z x)) hNe ∈ X ↔
      (projectivePolynomial r P).eval (coordVec y z x) = 0 := by
  have hscale := coordVec_smul_chart y z hz x
  have he : Projectivization.mk ℂ (T (coordVec y z x)) hNe =
      Projectivization.mk ℂ (chartRep T (y/z) (z⁻¹ • x)) (chartRep_ne T _ _) := by
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    refine ⟨z, ?_⟩
    change z • T (coordVec (y/z) 1 (z⁻¹ • x)) = T (coordVec y z x)
    rw [← T.map_smul, ← hscale]
  have hh := homogeneous_eval_smul (projectivePolynomial_homogeneous (r := r) P) z
    (coordVec (y/z) 1 (z⁻¹ • x))
  calc
    _ ↔ (P.map (MvPolynomial.eval (z⁻¹ • x))).eval (y/z) = 0 :=
      he ▸ haff (z⁻¹ • x) (y/z)
    _ ↔ _ := by
      conv_rhs => rw [hscale, hh]
      rw [coordVec, projectivePolynomial_chart hdeg hc]
      simp [hz]

theorem projective_reconstruction_from_affine {d k r : ℕ} (hd : 2 ≤ d)
    {X : Set (ComplexProjectiveSpace (d+1))}
    (sections : ∀ ℓ : Ambient d →ₗ[ℂ] ℂ, ℓ ≠ 0 →
      IsDegreeHypersurface (d+1) k (hyperplaneSection X ℓ))
    (T : Ambient d ≃ₗ[ℂ] Ambient d) (P : Polynomial (MvPolynomial (Fin d) ℂ))
    (hm : P.Monic) (hdeg : P.natDegree = r)
    (hcoeff : ∀ i, (P.coeff i).totalDegree ≤ r-i)
    (hEx : Projectivization.mk ℂ (exteriorRep T) (exteriorRep_ne T) ∉ X)
    (haff : ∀ x y, Projectivization.mk ℂ (chartRep T y x) (chartRep_ne T y x) ∈ X ↔
      (P.map (MvPolynomial.eval x)).eval y = 0) :
    IsDegreeHypersurface (d+2) r X := by
  let F := projectivePolynomial r P
  have hFaxis : F.eval (Fin.cons 1 0) = 1 := projectivePolynomial_axis hm hdeg
  have hFhom : F.IsHomogeneous r := projectivePolynomial_homogeneous P
  refine ⟨T.symm, F, ?_, hFhom, ?_⟩
  · intro h
    rw [h,map_zero] at hFaxis
    exact zero_ne_one hFaxis
  intro v hv
  let y := (T.symm v) 0
  let z := (Fin.tail (T.symm v)) 0
  let x := Fin.tail (Fin.tail (T.symm v))
  have he : coordVec y z x = T.symm v := by
    unfold coordVec y z x
    rw [Fin.cons_self_tail, Fin.cons_self_tail]
  change Projectivization.mk ℂ v hv ∈ X ↔ MvPolynomial.eval (T.symm v) F = 0
  rw [← he]
  have htv : T (coordVec y z x) = v := by rw [he, T.apply_symm_apply]
  have htne : T (coordVec y z x) ≠ 0 := htv ▸ hv
  have hvEq : Projectivization.mk ℂ v hv =
      Projectivization.mk ℂ (T (coordVec y z x)) htne := by
    apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
    exact ⟨1,by simpa using htv⟩
  rw [hvEq]
  by_cases hz : z = 0
  · by_cases hx : x = 0
    · have hscale : coordVec y z x = y • (Fin.cons 1 0 : Ambient d) := by
        ext i
        refine Fin.cases (by simp [coordVec,Pi.smul_apply]) (fun j => ?_) i
        refine Fin.cases (by simp [coordVec,Pi.smul_apply,hz]) (fun k => ?_) j
        simp [coordVec,Pi.smul_apply,hx]
      have hyn : y ≠ 0 := by
        intro hy
        apply htne
        rw [hscale,hy,zero_smul,map_zero]
      have hpp : Projectivization.mk ℂ (T (coordVec y z x)) htne =
          Projectivization.mk ℂ (exteriorRep T) (exteriorRep_ne T) := by
        apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
        exact ⟨y,by rw [exteriorRep,←T.map_smul,hscale]⟩
      rw [hpp,hscale,homogeneous_eval_smul hFhom,hFaxis,mul_one]
      exact ⟨fun h => (hEx h).elim,fun h => (pow_ne_zero _ hyn h).elim⟩
    · let a : Ambient d := Fin.cons 1 0
      let b : Ambient d := coordVec 0 0 x
      let c : Ambient d := coordVec 0 1 0
      have hVec (u t : ℂ) : u • T a + T b + t • T c = T (coordVec u t x) := by
        rw [← T.map_smul,← T.map_smul,← T.map_add,← T.map_add]
        exact congrArg T (coordVec_exterior_plane x u t)
      have hpn (u t : ℂ) : T (coordVec u t x) ≠ 0 :=
        fun h => coordVec_ne_of_tail u t hx (T.injective (h.trans (T.map_zero).symm))
      obtain ⟨Q,hQ,_,hQEq⟩ := section_on_plane hd sections (a := T a) (b := T b) (c := T c)
        (exteriorRep_ne T) hEx (fun u t => hVec u t ▸ hpn u t)
      have hQEq' (u t : ℂ) :
          Projectivization.mk ℂ (T (coordVec u t x)) (hpn u t) ∈ X ↔ planeEval Q (u,t) = 0 := by
        have hpp : Projectivization.mk ℂ (u • T a + T b + t • T c) (hVec u t ▸ hpn u t) =
            Projectivization.mk ℂ (T (coordVec u t x)) (hpn u t) := by
          apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
          exact ⟨1,by simpa using (hVec u t).symm⟩
        rw [← hpp]
        exact hQEq u t
      obtain ⟨R,hR,_,hREq⟩ := monic_on_plane hFhom (a := a) (b := b) (c := c) (by simp [a,hFaxis])
      have hREq' (u t : ℂ) : planeEval R (u,t) = 0 ↔ F.eval (coordVec u t x) = 0 := by
        simpa [a,b,c,coordVec_exterior_plane x] using hREq u t
      have hBoth (t : ℂ) (ht : t ≠ 0) (u : ℂ) : planeEval Q (u,t) = 0 ↔ planeEval R (u,t) = 0 :=
        (hQEq' u t).symm.trans ((off_infinity T hdeg hcoeff haff x u t ht (hpn u t)).trans (hREq' u t).symm)
      have hf := (hQEq' y 0).trans ((plane_roots_eq_at_zero hQ hR hBoth y).trans (hREq' y 0))
      simpa only [hz] using hf
  · exact off_infinity T hdeg hcoeff haff x y z hz htne

end S93

namespace S93

open Polynomial UniqueFactorizationMonoid

private theorem swap_coeff {R : Type*} [CommRing R] (P : R[X][X]) (j i : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff j).coeff i = (P.coeff i).coeff j := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp [hp,hq]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add,coeff_add] using congrArg₂ (· + ·) ha hb
    | monomial m a =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      by_cases hj : m = j <;> by_cases hi : n = i <;> simp [coeff_monomial,hj,hi]

private theorem swap_map_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : R[X][X]) :
    Polynomial.Bivariate.swap (P.map (mapRingHom f)) =
      (Polynomial.Bivariate.swap P).map (mapRingHom f) := by
  ext j i
  simp [swap_coeff,coeff_map]

private theorem swap_eval {R : Type*} [CommRing R] (P : R[X][X]) (t : R) :
    (Polynomial.Bivariate.swap P).eval (C t) = P.map (evalRingHom t) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp [hp,hq,Polynomial.map_add]
  | monomial n a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simpa [map_add,Polynomial.map_add] using congrArg₂ (· + ·) ha hb
    | monomial m a =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [eval_monomial, map_monomial, coe_evalRingHom]
      rw [← C_pow, monomial_mul_C]

private theorem coeff_mul_succ_ends {R : Type*} [CommRing R] (Q T : R[X]) (n : ℕ) :
    (Q*T).coeff (n+1) =
      Q.coeff 0 * T.coeff (n+1) + Q.coeff (n+1) * T.coeff 0 +
        ∑ i : Fin n, Q.coeff (i+1) * T.coeff (n-i) := by
  rw [coeff_mul]
  have h := Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (f := fun i j => Q.coeff i * T.coeff j) (n+1)
  rw [h, Fin.sum_univ_eq_sum_range (fun i : ℕ => Q.coeff (i+1) * T.coeff (n-i))]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [Nat.sub_zero, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
  abel

private noncomputable def factorJets {R : Type*} [CommRing R] (F : R[X][X])
    (a b U : R[X]) (j : ℕ) : R[X] × R[X] :=
  match j with
  | 0 => (a,b)
  | n+1 =>
      let cross := ∑ i : Fin n,
        (factorJets F a b U (i.val+1)).1 * (factorJets F a b U (n-i.val)).2
      let E := F.coeff (n+1) - cross
      let q := (E*U) %ₘ a
      (q, (E-q*b) /ₘ a)
termination_by j
decreasing_by all_goals omega

private theorem factorJets_match {R : Type*} [CommRing R] (F : R[X][X]) (a b U : R[X])
    (ha : a.Monic) (μ : R →+* ℂ) {Q T : ℂ[X][X]}
    (he : F.map (mapRingHom μ) = Q*T) (ha0 : a.map μ = Q.coeff 0) (hb0 : b.map μ = T.coeff 0)
    (hU : (Q.coeff 0) ∣ U.map μ * T.coeff 0 - 1)
    (hdeg : ∀ j > 0, (Q.coeff j).degree < (Q.coeff 0).degree) :
    ∀ j, (factorJets F a b U j).1.map μ = Q.coeff j ∧
      (factorJets F a b U j).2.map μ = T.coeff j := by
  let φ := Polynomial.mapRingHom μ
  change ∀ j, φ (factorJets F a b U j).1 = Q.coeff j ∧
    φ (factorJets F a b U j).2 = T.coeff j
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => rw [factorJets]; exact ⟨ha0,hb0⟩
    | succ n =>
      let cross := ∑ i : Fin n,
        (factorJets F a b U (i.val+1)).1 * (factorJets F a b U (n-i.val)).2
      let E := F.coeff (n+1) - cross
      let q := (E*U) %ₘ a
      have hE : φ E = Q.coeff 0 * T.coeff (n+1) + Q.coeff (n+1) * T.coeff 0 := by
        have hprod := congrArg (fun p : ℂ[X][X] => p.coeff (n+1)) he
        rw [coeff_mul_succ_ends,coeff_map] at hprod
        have hcross : φ cross = ∑ i : Fin n, Q.coeff (i.val+1) * T.coeff (n-i.val) := by
          unfold cross
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [map_mul, (ih _ (by have := i.isLt; omega)).1, (ih _ (by omega)).2]
        unfold E
        rw [map_sub,hprod,hcross]
        abel
      have hmono : (Q.coeff 0).Monic := ha0 ▸ ha.map μ
      have hQ : φ q = Q.coeff (n+1) := by
        unfold q
        change ((E*U) %ₘ a).map μ = _
        rw [map_modByMonic μ ha]
        change φ (E*U) %ₘ φ a = _
        rw [map_mul, show φ a = Q.coeff 0 from ha0,hE]
        suffices hdvd : Q.coeff 0 ∣
            (Q.coeff 0 * T.coeff (n+1) + Q.coeff (n+1) * T.coeff 0) * φ U - Q.coeff (n+1) by
          rw [modByMonic_eq_of_dvd_sub hmono hdvd, (modByMonic_eq_self_iff hmono).2 (hdeg _ (by omega))]
        have hring :
            (Q.coeff 0 * T.coeff (n+1) + Q.coeff (n+1) * T.coeff 0) * φ U - Q.coeff (n+1) =
              Q.coeff 0 * (T.coeff (n+1) * φ U) +
                Q.coeff (n+1) * (φ U * T.coeff 0 - 1) := by ring
        rw [hring]
        exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right hU _)
      have hT : φ ((E-q*b) /ₘ a) = T.coeff (n+1) := by
        change ((E-q*b) /ₘ a).map μ = _
        rw [map_divByMonic μ ha]
        change φ (E-q*b) /ₘ φ a = _
        rw [map_sub,map_mul, show φ a = Q.coeff 0 from ha0,
          show φ b = T.coeff 0 from hb0,hE,hQ,add_sub_cancel_right]
        simpa [mul_comm] using (mul_divByMonic_cancel_left (T.coeff (n+1)) hmono)
      rw [factorJets]
      exact ⟨hQ,hT⟩

private theorem swapped_coeff_degree_lt {Q : Biv} (hQ : Q.Monic) (j : ℕ) (hj : 0 < j) :
    ((Polynomial.Bivariate.swap Q).coeff j).degree <
      ((Polynomial.Bivariate.swap Q).coeff 0).degree := by
  have he : (Polynomial.Bivariate.swap Q).coeff 0 = Q.map (evalRingHom 0) := by
    simpa [← coeff_zero_eq_eval_zero] using swap_eval Q 0
  rw [he, degree_eq_natDegree (hQ.map (evalRingHom (0 : ℂ))).ne_zero, hQ.natDegree_map]
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rw [swap_coeff]
  by_cases he : i = Q.natDegree
  · subst i
    rw [hQ.coeff_natDegree, coeff_one]
    exact if_neg hj.ne'
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hi (Ne.symm he))]
    simp

private theorem swapped_degree_le {Q : Biv} {r : ℕ}
    (h : ∀ i, (Q.coeff i).natDegree ≤ r) :
    (Polynomial.Bivariate.swap Q).natDegree ≤ r := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  ext i
  rw [swap_coeff,coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt ((h i).trans_lt hj)

end S93

namespace S93

open Polynomial UniqueFactorizationMonoid

private abbrev Base (d : ℕ) := MvPolynomial (Fin d) ℂ

private noncomputable def lineAt {d : ℕ} (u v : Fin d → ℂ) : Base d →+* ℂ[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => C (u i) + X * C (v i - u i))

private noncomputable def genericLine {d : ℕ} (u : Fin d → ℂ) : Base d →+* (Base d)[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) (fun i =>
    Polynomial.C (MvPolynomial.C (u i)) +
      X * Polynomial.C (MvPolynomial.X i - MvPolynomial.C (u i)))

private theorem genericLine_specialize {d : ℕ} (u v : Fin d → ℂ) :
    (Polynomial.mapRingHom (MvPolynomial.eval v)).comp (genericLine u) = lineAt u v := by
  apply MvPolynomial.ringHom_ext <;>
    intro a <;> simp [genericLine,lineAt,MvPolynomial.eval₂Hom_C]

private theorem lineAt_zero {d : ℕ} (u v : Fin d → ℂ) :
    (evalRingHom 0).comp (lineAt u v) = MvPolynomial.eval u := by
  apply MvPolynomial.ringHom_ext <;>
    intro a <;> simp [lineAt,MvPolynomial.eval₂Hom_C]

private theorem lineAt_one {d : ℕ} (u v : Fin d → ℂ) :
    (evalRingHom 1).comp (lineAt u v) = MvPolynomial.eval v := by
  apply MvPolynomial.ringHom_ext <;>
    intro a <;> simp [lineAt,MvPolynomial.eval₂Hom_C]

private theorem lineAt_self {d : ℕ} (u : Fin d → ℂ) :
    lineAt u u = Polynomial.C.comp (MvPolynomial.eval u) := by
  apply MvPolynomial.ringHom_ext <;>
    intro a <;> simp [lineAt,MvPolynomial.eval₂Hom_C]

private theorem lineAt_degree {d : ℕ} (u v : Fin d → ℂ) (p : Base d) :
    (lineAt u v p).natDegree ≤ p.totalDegree := by
  apply linear_eval_bound
  intro i
  exact (natDegree_add_le _ _).trans (by
    simp only [natDegree_C,zero_le,max_eq_right]
    exact natDegree_mul_le.trans (by simp))

private theorem sum_coeff_eq_eval_one {R : Type*} [CommRing R] (P : R[X]) {r : ℕ}
    (h : P.natDegree ≤ r) : (∑ j ∈ Finset.range (r+1), P.coeff j) = P.eval 1 := by
  rw [P.eval_eq_sum]
  simp only [one_pow,mul_one]
  exact (sum_over_range' P (f := fun _ a => a) (by simp) _ (by omega)).symm

private theorem finite_line_obstruction {d : ℕ} {P : (Base d)[X]} (hP : P.Monic)
    (hi : Irreducible P) (hwt : ∀ i, (P.coeff i).totalDegree ≤ P.natDegree-i)
    (u : Fin d → ℂ) {a b : ℂ[X]} (ha : a.Monic) (hb : b.Monic) (haN : ¬IsUnit a)
    (hbN : ¬IsUnit b) (hfac : P.map (MvPolynomial.eval u) = a*b)
    (hcop : IsCoprime a b) :
    ∃ D : Base d, D ≠ 0 ∧ ∀ (v : Fin d → ℂ) (Q T : Biv),
      Q.Monic → T.Monic → P.map (lineAt u v) = Q*T →
      Q.map (evalRingHom 0) = a → T.map (evalRingHom 0) = b → D.eval v = 0 := by
  classical
  obtain ⟨W,U,hU⟩ := hcop
  let A (q : ℂ[X]) : (Base d)[X] := q.map MvPolynomial.C
  let F : (Base d)[X][X] := Polynomial.Bivariate.swap (P.map (genericLine u))
  let J := factorJets F (A a) (A b) (A U)
  let Q₀ : (Base d)[X] := ∑ j ∈ Finset.range (P.natDegree+1), (J j).1
  let T₀ : (Base d)[X] := ∑ j ∈ Finset.range (P.natDegree+1), (J j).2
  have hc (v : Fin d → ℂ) (p : ℂ[X]) : (A p).map (MvPolynomial.eval v) = p := by
    rw [Polynomial.map_map]
    have h : (MvPolynomial.eval v).comp MvPolynomial.C = RingHom.id ℂ :=
      RingHom.ext (fun x => MvPolynomial.eval_C x)
    rw [h,Polynomial.map_id]
  have hmatch (v : Fin d → ℂ) (Q T : Biv) (hQ : Q.Monic) (hT : T.Monic)
      (heq : P.map (lineAt u v) = Q*T)
      (h0Q : Q.map (evalRingHom 0) = a) (h0T : T.map (evalRingHom 0) = b) :
      Q₀.map (MvPolynomial.eval v) = Q.map (evalRingHom 1) ∧
        T₀.map (MvPolynomial.eval v) = T.map (evalRingHom 1) := by
    let ψ := Polynomial.mapRingHom (MvPolynomial.eval v)
    let Q' := Polynomial.Bivariate.swap Q
    let T' := Polynomial.Bivariate.swap T
    have hF : F.map ψ = Q'*T' := by
      unfold F
      rw [← swap_map_map, Polynomial.map_map, genericLine_specialize, heq, map_mul]
    have hqa : Q'.coeff 0 = a := by
      simpa [Q', h0Q, ← coeff_zero_eq_eval_zero] using swap_eval Q 0
    have htb : T'.coeff 0 = b := by
      simpa [T', h0T, ← coeff_zero_eq_eval_zero] using swap_eval T 0
    have hu : Q'.coeff 0 ∣ ψ (A U) * T'.coeff 0 - 1 := by
      change Q'.coeff 0 ∣ (A U).map (MvPolynomial.eval v) * T'.coeff 0 - 1
      rw [hqa,htb,hc]
      refine ⟨-W, ?_⟩
      linear_combination hU
    have Hj := factorJets_match F (A a) (A b) (A U) (ha.map _)
      (MvPolynomial.eval v) hF (by simpa [hqa] using hc v a) (by simpa [htb] using hc v b)
      hu (swapped_coeff_degree_lt hQ)
    have hBound (i : ℕ) :
        ((P.map (lineAt u v)).coeff i).natDegree ≤
          (P.map (lineAt u v)).natDegree-i := by
      rw [coeff_map,hP.natDegree_map]
      exact (lineAt_degree u v _).trans (hwt i)
    have hQdvd : Q ∣ P.map (lineAt u v) := ⟨T,heq⟩
    have hTdvd : T ∣ P.map (lineAt u v) := ⟨Q,heq.trans (mul_comm _ _)⟩
    have hPne := (hP.map (lineAt u v)).ne_zero
    have hle (S : Biv) (hS : S ∣ P.map (lineAt u v)) :
        (Polynomial.Bivariate.swap S).natDegree ≤ P.natDegree := by
      apply swapped_degree_le
      intro i
      have hs := bivBounds_of_dvd hPne hS hBound i
      have hB := natDegree_le_of_dvd hS hPne
      rw [hP.natDegree_map] at hB
      omega
    constructor
    · have hmap : Q₀.map (MvPolynomial.eval v) =
          ∑ j ∈ Finset.range (P.natDegree+1), Q'.coeff j := by
        change ψ Q₀ = _
        unfold Q₀
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => (Hj j).1
      rw [hmap,sum_coeff_eq_eval_one Q' (hle Q hQdvd)]
      simpa using swap_eval Q 1
    · have hmap : T₀.map (MvPolynomial.eval v) =
          ∑ j ∈ Finset.range (P.natDegree+1), T'.coeff j := by
        change ψ T₀ = _
        unfold T₀
        rw [map_sum]
        exact Finset.sum_congr rfl fun j _ => (Hj j).2
      rw [hmap,sum_coeff_eq_eval_one T' (hle T hTdvd)]
      simpa using swap_eval T 1
  have hconstant : Q₀.map (MvPolynomial.eval u) = a ∧ T₀.map (MvPolynomial.eval u) = b := by
    have heq : P.map (lineAt u u) = (a.map C)*(b.map C) := by
      rw [lineAt_self,← Polynomial.map_map,hfac,Polynomial.map_mul]
    have hm (p : ℂ[X]) (t : ℂ) : (p.map C).map (evalRingHom t) = p := by
      rw [Polynomial.map_map]
      have h : (evalRingHom t).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ :=
        RingHom.ext fun x => eval_C
      rw [h,Polynomial.map_id]
    have H := hmatch u (a.map C) (b.map C) (ha.map _) (hb.map _) heq (hm a 0) (hm b 0)
    simpa [hm] using H
  have hdiff : Q₀*T₀-P ≠ 0 := by
    intro he
    have hmul := hi.isUnit_or_isUnit (sub_eq_zero.mp he).symm
    rcases hmul with h | h
    · exact haN (hconstant.1 ▸ h.map (Polynomial.mapRingHom (MvPolynomial.eval u)))
    · exact hbN (hconstant.2 ▸ h.map (Polynomial.mapRingHom (MvPolynomial.eval u)))
  obtain ⟨i,hi'⟩ : ∃ i, (Q₀*T₀-P).coeff i ≠ 0 := by
    by_contra! h
    apply hdiff
    apply Polynomial.ext
    intro i
    rw [coeff_zero]
    exact h i
  refine ⟨(Q₀*T₀-P).coeff i, hi', ?_⟩
  intro v Q T hQ hT hv hqa htb
  obtain ⟨hQ₀,hT₀⟩ := hmatch v Q T hQ hT hv hqa htb
  have he : (Q₀*T₀-P).map (MvPolynomial.eval v) = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_mul,hQ₀,hT₀,← Polynomial.map_mul,← hv,
      Polynomial.map_map,lineAt_one,sub_self]
  simpa only [coeff_map,coeff_zero] using congrArg (fun p : ℂ[X] => p.coeff i) he


private theorem normalize_monic_of_monic_dvd {R : Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R] {P Q : R[X]} (hP : P.Monic) (hQ : Q ∣ P) :
    (normalize Q).Monic := by
  rw [Monic.def,leadingCoeff_normalize]
  exact normalize_eq_one.mpr (hP.isUnit_leadingCoeff_of_dvd hQ)

private theorem nontrivial_monic_factorization {R : Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R] {P : R[X]} (hP : P.Monic) (hnu : ¬IsUnit P)
    (hi : ¬Irreducible P) :
    ∃ Q T : R[X], Q.Monic ∧ T.Monic ∧ ¬IsUnit Q ∧ ¬IsUnit T ∧ P = Q*T := by
  have he : ¬ ∀ Q T, P = Q*T → IsUnit Q ∨ IsUnit T :=
    fun h => hi ⟨hnu, fun {a b} => h a b⟩
  push Not at he
  obtain ⟨Q,T,hfac,hQu,hTu⟩ := he
  have hQ := normalize_monic_of_monic_dvd hP (show Q ∣ P from ⟨T,hfac⟩)
  have hT := normalize_monic_of_monic_dvd hP (show T ∣ P from ⟨Q,hfac.trans (mul_comm _ _)⟩)
  have H := (associated_normalize Q).mul_mul (associated_normalize T)
  refine ⟨normalize Q,normalize T,hQ,hT,?_,?_,eq_of_monic_of_associated hP (hQ.mul hT) (hfac.symm ▸ H)⟩
  · exact fun h => hQu ((associated_normalize Q).isUnit_iff.mpr h)
  · exact fun h => hTu ((associated_normalize T).isUnit_iff.mpr h)

private theorem monic_quotient {P Q : ℂ[X]} (hP : P.Monic) (hQ : Q.Monic) (hd : Q ∣ P) :
    P = Q*(P /ₘ Q) ∧ (P /ₘ Q).Monic := by
  have hz := (modByMonic_eq_zero_iff_dvd hQ).mpr hd
  have he : P = Q*(P /ₘ Q) := by simpa [hz] using (modByMonic_add_div P Q).symm
  have hc := congrArg leadingCoeff he
  rw [leadingCoeff_mul,hQ.leadingCoeff,one_mul,hP.leadingCoeff] at hc
  exact ⟨he,hc.symm⟩

/-- All bad lines through a separable fiber lie in the zero set of one
nonzero polynomial in the endpoint. -/
theorem irreducible_on_good_lines {d : ℕ} {P : (Base d)[X]} (hP : P.Monic)
    (hi : Irreducible P) (hwt : ∀ i, (P.coeff i).totalDegree ≤ P.natDegree-i)
    (u : Fin d → ℂ) (hs : (P.map (MvPolynomial.eval u)).Separable) :
    ∃ D : Base d, D ≠ 0 ∧
      ∀ v : Fin d → ℂ, D.eval v ≠ 0 → Irreducible (P.map (lineAt u v)) := by
  classical
  let P₀ := P.map (MvPolynomial.eval u)
  have hP₀ : P₀.Monic := hP.map _
  let I := {a : ℂ[X] // a.Monic ∧ a ∣ P₀}
  let _ : Fintype I := Polynomial.fintypeSubtypeMonicDvd P₀ hP₀.ne_zero
  let b (a : I) := P₀ /ₘ a.val
  have hb (a : I) : P₀ = a.val*b a ∧ (b a).Monic :=
    monic_quotient hP₀ a.property.1 a.property.2
  have hex (a : I) : ∃ D : Base d, D ≠ 0 ∧
      ∀ (v : Fin d → ℂ) (Q T : Biv), Q.Monic → T.Monic → P.map (lineAt u v) = Q*T →
        Q.map (evalRingHom 0) = a.val → T.map (evalRingHom 0) = b a →
        ¬IsUnit a.val → ¬IsUnit (b a) → D.eval v = 0 := by
    by_cases h : ¬IsUnit a.val ∧ ¬IsUnit (b a)
    · have hcop : IsCoprime a.val (b a) := Separable.isCoprime ((hb a).1 ▸ hs)
      obtain ⟨D,hD,hh⟩ := finite_line_obstruction hP hi hwt u a.property.1 (hb a).2
        h.1 h.2 (hb a).1 hcop
      exact ⟨D,hD,fun v Q T hQ hT he hqa htb _ _ => hh v Q T hQ hT he hqa htb⟩
    · exact ⟨1,one_ne_zero,fun _ _ _ _ _ _ _ _ ha ht => (h ⟨ha,ht⟩).elim⟩
  choose D hD hbad using hex
  refine ⟨∏ a : I, D a, Finset.prod_ne_zero_iff.mpr (fun a _ => hD a), ?_⟩
  intro v hv
  let L := P.map (lineAt u v)
  have hL : L.Monic := hP.map _
  have hn : ¬IsUnit L := by
    intro hu
    have H := hP.natDegree_pos_of_not_isUnit hi.not_isUnit
    have H' : L.natDegree = P.natDegree := hP.natDegree_map _
    have Hz : L.natDegree = 0 := by rw [hL.eq_one_of_isUnit hu,natDegree_one]
    omega
  by_contra hnot
  obtain ⟨Q,T,hQ,hT,hQu,hTu,hfac⟩ := nontrivial_monic_factorization hL hn hnot
  let A := Q.map (evalRingHom 0)
  let B := T.map (evalRingHom 0)
  have hA : A.Monic := hQ.map _
  have hB : B.Monic := hT.map _
  have hAB : P₀ = A*B := by
    simpa [P₀,A,B,L,Polynomial.map_mul,Polynomial.map_map,lineAt_zero] using
      congrArg (Polynomial.map (evalRingHom (0:ℂ))) hfac
  let a : I := ⟨A,hA,⟨B,hAB⟩⟩
  have hbEq : b a = B := by
    change P₀ /ₘ A = B
    rw [hAB,mul_divByMonic_cancel_left _ hA]
  have hAu : ¬IsUnit A := by
    intro h
    have hh := hQ.natDegree_pos_of_not_isUnit hQu
    have hd : A.natDegree = Q.natDegree := hQ.natDegree_map _
    have he : A.natDegree = 0 := by rw [hA.eq_one_of_isUnit h,natDegree_one]
    omega
  have hBu : ¬IsUnit B := by
    intro h
    have hh := hT.natDegree_pos_of_not_isUnit hTu
    have hd : B.natDegree = T.natDegree := hT.natDegree_map _
    have he : B.natDegree = 0 := by rw [hB.eq_one_of_isUnit h,natDegree_one]
    omega
  have hz := hbad a v Q T hQ hT hfac rfl hbEq.symm hAu (hbEq ▸ hBu)
  rw [map_prod] at hv
  exact hv (Finset.prod_eq_zero (Finset.mem_univ a) hz)

end S93

namespace S93

open Polynomial UniqueFactorizationMonoid OMA.S_mo_413598

private def Weighted {d : ℕ} (P : (Base d)[X]) : Prop :=
  ∀ i, (P.coeff i).totalDegree ≤ P.natDegree-i

private noncomputable abbrev affineEquiv (d : ℕ) :
    (Base d)[X] ≃ₐ[ℂ] MvPolynomial (Fin (d+1)) ℂ := (MvPolynomial.finSuccEquiv ℂ d).symm

private theorem affineEquiv_bound {d : ℕ} (P : (Base d)[X]) {i : ℕ} (hi : P.coeff i ≠ 0) :
    (P.coeff i).totalDegree + i ≤ (affineEquiv d P).totalDegree := by
  simpa only [affineEquiv,AlgEquiv.apply_symm_apply] using
    (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le (affineEquiv d P) i
      (by simpa only [affineEquiv,AlgEquiv.apply_symm_apply] using hi))

private theorem affineEquiv_natDegree_le {d : ℕ} (P : (Base d)[X]) :
    P.natDegree ≤ (affineEquiv d P).totalDegree := by
  by_cases h : P = 0
  · simp [h]
  have hw := affineEquiv_bound P (i := P.natDegree) (by rwa [coeff_natDegree,leadingCoeff_ne_zero])
  omega

private theorem weighted_iff_total {d : ℕ} (P : (Base d)[X]) :
    Weighted P ↔ (affineEquiv d P).totalDegree ≤ P.natDegree := by
  constructor
  · intro h
    apply Finset.sup_le
    intro s hs
    let i := s 0
    let t := s.tail
    have he : t.cons i = s := Finsupp.cons_tail s
    have hcoeff : (affineEquiv d P).coeff s = (P.coeff i).coeff t := by
      conv_lhs => rw [← he]
      rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
      simp
    have ht : t ∈ (P.coeff i).support := by
      apply MvPolynomial.mem_support_iff.mpr
      rwa [← hcoeff,← MvPolynomial.mem_support_iff]
    have hD := MvPolynomial.le_totalDegree ht
    change t.degree ≤ (P.coeff i).totalDegree at hD
    have hi : P.coeff i ≠ 0 := fun hzero => by simp [hzero] at ht
    have hir := le_natDegree_of_ne_zero hi
    have hsum : s.degree = t.degree + i := by
      rw [← he]
      change (t.cons i).sum (fun _ n => n) = t.sum (fun _ n => n) + i
      rw [Finsupp.sum_cons]
      omega
    change s.degree ≤ P.natDegree
    have hh := h i
    omega
  · intro h i
    by_cases hz : P.coeff i = 0
    · simp [hz]
    · have hD := affineEquiv_bound P hz
      omega

private theorem weighted_dvd {d : ℕ} {P Q : (Base d)[X]} (hP : P ≠ 0)
    (hw : Weighted P) (hdiv : Q ∣ P) : Weighted Q := by
  obtain ⟨T,rfl⟩ := hdiv
  have hQ : Q ≠ 0 := (mul_ne_zero_iff.mp hP).1
  have hT : T ≠ 0 := (mul_ne_zero_iff.mp hP).2
  have H := (weighted_iff_total (Q*T)).mp hw
  have hq : affineEquiv d Q ≠ 0 := fun hz => hQ ((affineEquiv d).injective (hz.trans (map_zero _).symm))
  have ht : affineEquiv d T ≠ 0 := fun hz => hT ((affineEquiv d).injective (hz.trans (map_zero _).symm))
  rw [map_mul,MvPolynomial.totalDegree_mul_of_isDomain hq ht,natDegree_mul hQ hT] at H
  apply (weighted_iff_total Q).mpr
  have := affineEquiv_natDegree_le T
  omega

private theorem weighted_mul {d : ℕ} {P Q : (Base d)[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hp : Weighted P) (hq : Weighted Q) : Weighted (P*Q) := by
  apply (weighted_iff_total (P*Q)).mpr
  rw [map_mul,natDegree_mul hP hQ]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    (Nat.add_le_add ((weighted_iff_total P).mp hp) ((weighted_iff_total Q).mp hq))

private theorem weighted_multiset_prod {d : ℕ} (M : Multiset ((Base d)[X]))
    (hM : ∀ p ∈ M, p.Monic) (hW : ∀ p ∈ M, Weighted p) : Monic M.prod ∧ Weighted M.prod := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨monic_one, (weighted_iff_total 1).mpr (by simp)⟩
  | cons p M ih =>
    obtain ⟨hm,hw⟩ := ih (fun q hq => hM q (by simp [hq])) (fun q hq => hW q (by simp [hq]))
    have hp := hM p (by simp)
    rw [Multiset.prod_cons]
    exact ⟨hp.mul hm,weighted_mul hp.ne_zero hm.ne_zero (hW p (by simp)) hw⟩

private theorem bivPlaneEval (P : Biv) (t y : ℂ) :
    (Polynomial.Bivariate.equivMvPolynomial ℂ P).eval ![t,y] = planeEval P (y,t) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp [planeEval, Polynomial.map_add, eval_add] at hp hq ⊢; rw [hp,hq]
  | monomial i p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [map_add, planeEval, Polynomial.map_add, eval_add] using congrArg₂ (· + ·) hp hq
    | monomial j a =>
      have he : (monomial i (monomial j a) : Biv) =
          C (C a) * (C X)^j * X^i := by
        rw [← map_pow, ← C_mul, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]
      rw [he]
      simp [planeEval, Polynomial.map_mul, Polynomial.map_pow, eval_mul, eval_pow]

private theorem dvd_pow_of_plane_zeros {P Q : Biv}
    (h : ∀ t y : ℂ, planeEval P (y,t) = 0 → planeEval Q (y,t) = 0) :
    ∃ n : ℕ, P ∣ Q^n := by
  let e := Polynomial.Bivariate.equivMvPolynomial ℂ
  have hmem : e Q ∈ (Ideal.span {e P}).radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) (Ideal.span {e P})]
    intro v hv
    have he : ![v 0,v 1] = v := by
      funext i
      fin_cases i <;> rfl
    have hp : (e P).eval v = 0 := hv _ (Ideal.subset_span (by simp))
    have hp' : planeEval P (v 1,v 0) = 0 := by
      rw [← bivPlaneEval,he]
      exact hp
    change (e Q).eval v = 0
    rw [← he,bivPlaneEval]
    exact h _ _ hp'
  obtain ⟨n,hn⟩ := Ideal.mem_radical_iff.mp hmem
  obtain ⟨W,hW⟩ := Ideal.mem_span_singleton.mp hn
  refine ⟨n,e.symm W,e.injective ?_⟩
  rw [map_pow,map_mul,AlgEquiv.apply_symm_apply]
  exact hW

private theorem lineAt_eval {d : ℕ} (u v : Fin d → ℂ) (t : ℂ) :
    (evalRingHom t).comp (lineAt u v) = MvPolynomial.eval (u+t • (v-u)) := by
  apply MvPolynomial.ringHom_ext <;>
    intro a <;> simp [lineAt, MvPolynomial.eval₂Hom_C,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]


private theorem factor_monic {R : Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R] {P Q : R[X]}
    (hP : P.Monic) (hQ : Q ∈ normalizedFactors P) : Q.Monic :=
  normalize_normalized_factor Q hQ ▸ normalize_monic_of_monic_dvd hP (dvd_of_mem_normalizedFactors hQ)

private theorem monic_product {R : Type*} [CommRing R] (M : Multiset R[X])
    (hM : ∀ F ∈ M, F.Monic) : M.prod.Monic := by
  induction M using Multiset.induction_on with
  | empty => exact monic_one
  | cons F M ih =>
    rw [Multiset.prod_cons]
    exact (hM F (by simp)).mul (ih fun G hG => hM G (by simp [hG]))

private theorem monic_factor_prod {R : Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R] {P : R[X]} (hp : P.Monic) :
    (normalizedFactors P).prod = P :=
  eq_of_monic_of_associated (monic_product (normalizedFactors P) fun _ h => factor_monic hp h)
    hp (prod_normalizedFactors hp.ne_zero)

private theorem factors_of_monic_irred_prod {R : Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R] (M : Multiset R[X])
    (hm : ∀ F ∈ M, F.Monic) (hi : ∀ F ∈ M, Irreducible F) :
    normalizedFactors M.prod = M := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons q U ih =>
    have hq := hi q (by simp)
    have hU : U.prod ≠ 0 :=
      (monic_product U fun F h => hm F (by simp [h])).ne_zero
    rw [Multiset.prod_cons,normalizedFactors_mul hq.ne_zero hU,
      normalizedFactors_irreducible hq,(hm q (by simp)).normalize_eq_self,
      ih (fun F h => hm F (by simp [h])) (fun F h => hi F (by simp [h]))]
    simp

private theorem irreducible_image_inj {d : ℕ} {P F G : (Base d)[X]}
    (hFm : F.Monic) (hGm : G.Monic) (hFi : Irreducible F) (hGi : Irreducible G)
    (hFd : F ∣ P) (hGd : G ∣ P) {u v : Fin d → ℂ}
    (hs : (P.map (MvPolynomial.eval u)).Separable)
    (he : F.map (lineAt u v) = G.map (lineAt u v)) : F = G := by
  by_contra hn
  have hc : IsRelPrime F G := by
    intro q hf hg
    by_contra hq
    have Hf := (hFi.dvd_iff.mp hf).resolve_left hq
    have Hg := (hGi.dvd_iff.mp hg).resolve_left hq
    exact hn (eq_of_monic_of_associated hFm hGm (Hf.trans Hg.symm))
  have hd := map_dvd (Polynomial.mapRingHom (MvPolynomial.eval u)) (hc.mul_dvd hFd hGd)
  have he' : F.map (MvPolynomial.eval u) = G.map (MvPolynomial.eval u) := by
    simpa only [Polynomial.map_map,lineAt_zero] using congrArg (Polynomial.map (evalRingHom (0:ℂ))) he
  change (F*G).map (MvPolynomial.eval u) ∣ P.map (MvPolynomial.eval u) at hd
  rw [Polynomial.map_mul,← he'] at hd
  have hu := isUnit_of_self_mul_dvd_separable hs hd
  apply hFi.not_isUnit
  have hp := hFm.natDegree_pos_of_not_isUnit hFi.not_isUnit
  have he := hFm.natDegree_map (MvPolynomial.eval u)
  have hz : (F.map (MvPolynomial.eval u)).natDegree = 0 := by
    rw [(hFm.map _).eq_one_of_isUnit hu,natDegree_one]
  omega

noncomputable local instance baseNormalization (d : ℕ) : NormalizationMonoid (Base d) :=
  (UniqueFactorizationMonoid.strongNormalizationMonoid (α := Base d)).toNormalizationMonoid

private theorem plane_factor_lift {d : ℕ} {P : (Base d)[X]} (hP : P.Monic) (hW : Weighted P)
    {u v : Fin d → ℂ} (hs : (P.map (MvPolynomial.eval u)).Separable)
    (hi : ∀ F ∈ normalizedFactors P, Irreducible (F.map (lineAt u v)))
    {Q : Biv} (hQ : Q.Monic)
    (hroots : ∀ t y : ℂ, planeEval (P.map (lineAt u v)) (y,t) = 0 ↔ planeEval Q (y,t) = 0) :
    ∃ R : (Base d)[X], R.Monic ∧ Weighted R ∧ R.natDegree = Q.natDegree ∧
      ∀ x y, (R.map (MvPolynomial.eval x)).eval y = 0 ↔
        (P.map (MvPolynomial.eval x)).eval y = 0 := by
  classical
  let f := Polynomial.mapRingHom (lineAt u v)
  let A := normalizedFactors P
  let B := normalizedFactors Q
  have hf (F : (Base d)[X]) (hF : F ∈ A) : (f F).Monic := (factor_monic hP hF).map _
  have hx : normalizedFactors (f P) = A.map f := by
    have he : f P = (A.map f).prod := by
      rw [← map_multiset_prod]
      exact congrArg f (monic_factor_prod hP).symm
    rw [he]
    apply factors_of_monic_irred_prod
    · intro q hq
      obtain ⟨F,hF,rfl⟩ := Multiset.mem_map.mp hq
      exact hf F hF
    · intro q hq
      obtain ⟨F,hF,rfl⟩ := Multiset.mem_map.mp hq
      exact hi F hF
  obtain ⟨n,hn⟩ := dvd_pow_of_plane_zeros (fun t y => (hroots t y).1)
  obtain ⟨m,hm⟩ := dvd_pow_of_plane_zeros (fun t y => (hroots t y).2)
  have hforward (F : (Base d)[X]) (hF : F ∈ A) : f F ∈ B := by
    have hfd : f F ∣ f P := map_dvd f (dvd_of_mem_normalizedFactors hF)
    have hdiv : f F ∣ Q := (hi F hF).prime.dvd_of_dvd_pow (hfd.trans hn)
    exact (mem_normalizedFactors_iff' hQ.ne_zero).mpr
      ⟨hi F hF,(hf F hF).normalize_eq_self,hdiv⟩
  have hback (q : Biv) (hq : q ∈ B) : ∃ F ∈ A, f F = q := by
    have hqi := irreducible_of_normalized_factor q hq
    have hqd : q ∣ f P := hqi.prime.dvd_of_dvd_pow ((dvd_of_mem_normalizedFactors hq).trans hm)
    have he : q ∈ normalizedFactors (f P) :=
      (mem_normalizedFactors_iff' (hP.map (lineAt u v)).ne_zero).mpr
        ⟨hqi,(factor_monic hQ hq).normalize_eq_self,hqd⟩
    rw [hx] at he
    exact Multiset.mem_map.mp he
  let lift (q : {q // q ∈ B}) : (Base d)[X] := (hback q.val q.property).choose
  have lift_mem (q : {q // q ∈ B}) : lift q ∈ A := (hback q.val q.property).choose_spec.1
  have lift_eq (q : {q // q ∈ B}) : f (lift q) = q.val := (hback q.val q.property).choose_spec.2
  let M := B.attach.map lift
  have hM (F : (Base d)[X]) : F ∈ M ↔ F ∈ A := by
    constructor
    · intro hF
      obtain ⟨q,_,rfl⟩ := Multiset.mem_map.mp hF
      exact lift_mem q
    · intro hF
      let q : {q // q ∈ B} := ⟨f F,hforward F hF⟩
      have hq : lift q = F := by
        exact irreducible_image_inj (factor_monic hP (lift_mem q)) (factor_monic hP hF)
          (irreducible_of_normalized_factor _ (lift_mem q)) (irreducible_of_normalized_factor _ hF)
          (dvd_of_mem_normalizedFactors (lift_mem q)) (dvd_of_mem_normalizedFactors hF)
          hs (lift_eq q)
      exact Multiset.mem_map.mpr ⟨q,Multiset.mem_attach _ _,hq⟩
  let R := M.prod
  obtain ⟨hRm,hRw⟩ := weighted_multiset_prod M
    (fun F hF => factor_monic hP ((hM F).mp hF))
    (fun F hF => weighted_dvd hP.ne_zero hW (dvd_of_mem_normalizedFactors ((hM F).mp hF)))
  have hRQ : f R = Q := by
    unfold R M
    rw [map_multiset_prod,Multiset.map_map]
    have he : (f ∘ lift) = Subtype.val := funext lift_eq
    rw [he,Multiset.attach_map_val]
    exact monic_factor_prod hQ
  have hRdeg : R.natDegree = Q.natDegree := by
    have hd : (f R).natDegree = R.natDegree := hRm.natDegree_map _
    exact hd.symm.trans (congrArg natDegree hRQ)
  refine ⟨R,hRm,hRw,hRdeg,?_⟩
  intro x y
  let ev : (Base d)[X] →+* ℂ := (evalRingHom y).comp (Polynomial.mapRingHom (MvPolynomial.eval x))
  change ev R = 0 ↔ ev P = 0
  have hp' : ev P = (A.map ev).prod := by
    rw [← map_multiset_prod]
    exact congrArg ev (monic_factor_prod hP).symm
  rw [show ev R = (M.map ev).prod from map_multiset_prod ev M, hp']
  simp only [Multiset.prod_eq_zero_iff,Multiset.mem_map]
  exact ⟨fun ⟨F,hF,h⟩ => ⟨F,(hM F).mp hF,h⟩,fun ⟨F,hF,h⟩ => ⟨F,(hM F).mpr hF,h⟩⟩

theorem exact_degree_reconstruction {d k : ℕ} (hd : 2 ≤ d)
    {X : Set (ComplexProjectiveSpace (d+1))}
    (sections : ∀ ℓ : Ambient d →ₗ[ℂ] ℂ, ℓ ≠ 0 →
      IsDegreeHypersurface (d+1) k (hyperplaneSection X ℓ)) :
    IsDegreeHypersurface (d+2) k X := by
  classical
  obtain ⟨T,r,P,_,hP,hdeg,hwt,hEx,⟨u,hu⟩,haff⟩ := affine_reconstruction_of_sections hd sections
  have hW : Weighted P := by simpa only [Weighted,hdeg] using hwt
  let A := (normalizedFactors P).toFinset
  have Hex (F : A) : ∃ D : Base d, D ≠ 0 ∧
      ∀ v : Fin d → ℂ, D.eval v ≠ 0 → Irreducible (F.val.map (lineAt u v)) := by
    have hF : F.val ∈ normalizedFactors P := Multiset.mem_toFinset.mp F.property
    have hf := dvd_of_mem_normalizedFactors hF
    exact irreducible_on_good_lines (factor_monic hP hF) (irreducible_of_normalized_factor _ hF)
      (weighted_dvd hP.ne_zero hW hf) u (hu.of_dvd (map_dvd (Polynomial.mapRingHom (MvPolynomial.eval u)) hf))
  choose D hD hgood using Hex
  let H : Base d := ∏ F : A, D F
  have hH : H ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun F _ => hD F)
  obtain ⟨v,hv⟩ : ∃ v, H.eval v ≠ 0 := by
    by_contra! hn
    apply hH
    apply MvPolynomial.funext
    intro x
    simpa only [map_zero] using hn x
  have hi (F : (Base d)[X]) (hF : F ∈ normalizedFactors P) :
      Irreducible (F.map (lineAt u v)) := by
    let a : A := ⟨F,Multiset.mem_toFinset.mpr hF⟩
    apply hgood a v
    intro he
    apply hv
    unfold H
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ a) he
  obtain ⟨Q,hQ,hQdeg,_,hQEq⟩ := affine_line_equation hd sections T hEx u (v-u)
  have hroots (t y : ℂ) : planeEval (P.map (lineAt u v)) (y,t) = 0 ↔ planeEval Q (y,t) = 0 := by
    unfold planeEval
    rw [Polynomial.map_map,lineAt_eval]
    exact (haff _ _).symm.trans (hQEq t y)
  obtain ⟨R,hR,hw,hr,hEq⟩ := plane_factor_lift hP hW hu hi hQ hroots
  have hRdeg := hr.trans hQdeg
  exact projective_reconstruction_from_affine hd sections T R hR hRdeg
    (by simpa only [Weighted, ← hRdeg] using hw) hEx
    (fun x y => (haff x y).trans (hEq x y).symm)

end S93

theorem OMA.solution : @OMA.S_mo_413598.claim := by
  intro n hn X _ k sections
  cases n with
  | zero => omega
  | succ d => exact S93.exact_degree_reconstruction (by omega : 2 ≤ d) sections
