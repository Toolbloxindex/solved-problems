module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# PolyRootCore: Reusable Real Polynomial Root-Counting and Cardinality Primitives

This module is a lean, domain-agnostic core for bounding positive steady-state counts
via polynomial elimination, intermediate-value root exclusion, multiplicity-2 factor
cancellation, and Hurwitz determinant sign constraints:

1. Cardinality transfer (`finite_and_ncard_le_of_injOn`, `finite_and_ncard_le_of_bijOn`,
   `finite_and_ncard_eq_of_bijOn`, `no_four_distinct_of_ncard_le_three`), strict-monotonicity
   uniqueness, set splitting, and forced-inadmissible-root subtraction.
2. Real polynomial root parity (`even_card_pos_roots`) and odd-degree positive root bounds
   (`posRoots_ncard_le_of_odd_deg`) via IVT induction, without requiring complex factorization.
3. Exact root-sign and derivative-sign alternation when the maximal even count of simple
   positive roots is attained (`odd_deg_max_pos_roots_deriv_signs`).
4. Nearest-root IVT interval lemmas (`exists_root_right_before_zero`,
   `exists_root_left_after_zero`) for forced inadmissible roots.
5. Multiplicity-2 factor subtraction (`posRoots_ne_ncard_le_of_sq_dvd`).
6. Monic real Hurwitz polynomial constant-term sign (`eval_zero_pos_of_monic_roots_re_neg`).
-/

@[expose] public section


namespace ConradiErk

open Polynomial

/-! ## 1. Cardinality Transfer, Monotonicity Uniqueness, and Root Subtraction -/

/-- If `S` is finite with `S.ncard ≤ k`, then no injective map from `Fin (k + 1)` lands in `S`. -/
lemma no_injective_into_of_ncard_le {α : Type*} {S : Set α} {k : ℕ}
    (hfin : S.Finite) (hcard : S.ncard ≤ k)
    (f : Fin (k + 1) → α) (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ S) : False := by
  have hsub : Set.range f ⊆ S := by
    rintro _ ⟨i, rfl⟩
    exact hmem i
  have hle : (Set.range f).ncard ≤ S.ncard := Set.ncard_le_ncard hsub hfin
  have hrange : (Set.range f).ncard = k + 1 := by
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  omega

/-- If `S` is finite with `S.ncard ≤ 3`, there do not exist 4 pairwise distinct elements in `S`. -/
lemma no_four_distinct_of_ncard_le_three {α : Type*} {S : Set α}
    (hfin : S.Finite) (hcard : S.ncard ≤ 3)
    {x₁ x₂ x₃ x₄ : α} (h1 : x₁ ∈ S) (h2 : x₂ ∈ S) (h3 : x₃ ∈ S) (h4 : x₄ ∈ S)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄)
    (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄) (h34 : x₃ ≠ x₄) : False := by
  let f : Fin 4 → α := ![x₁, x₂, x₃, x₄]
  refine no_injective_into_of_ncard_le hfin hcard f ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    · exact (h12 hij).elim
    · exact (h13 hij).elim
    · exact (h14 hij).elim
    · exact (h12 hij.symm).elim
    · exact (h23 hij).elim
    · exact (h24 hij).elim
    · exact (h13 hij.symm).elim
    · exact (h23 hij.symm).elim
    · exact (h34 hij).elim
    · exact (h14 hij.symm).elim
    · exact (h24 hij.symm).elim
    · exact (h34 hij.symm).elim
  · intro i
    fin_cases i <;> simp [f, h1, h2, h3, h4]

/-- Transfer `Finite` and `ncard ≤ k` backward along an injection `f : S → T`. -/
lemma finite_and_ncard_le_of_injOn {α β : Type*} {S : Set α} {T : Set β} {f : α → β}
    (hinj : Set.InjOn f S) (hmaps : Set.MapsTo f S T)
    (hfin : T.Finite) {k : ℕ} (hcard : T.ncard ≤ k) :
    S.Finite ∧ S.ncard ≤ k := by
  have hsub : f '' S ⊆ T := hmaps.image_subset
  have hSfin : S.Finite := Set.Finite.of_finite_image (hfin.subset hsub) hinj
  have hScard : S.ncard ≤ k := by
    calc S.ncard = (f '' S).ncard := (hinj.ncard_image).symm
      _ ≤ T.ncard := Set.ncard_le_ncard hsub hfin
      _ ≤ k := hcard
  exact ⟨hSfin, hScard⟩

/-- Transfer `Finite` and `ncard ≤ k` forward along a bijection `f : S ↔ T`. -/
lemma finite_and_ncard_le_of_bijOn {α β : Type*} {S : Set α} {T : Set β} {f : α → β}
    (hbij : Set.BijOn f S T) (hfin : S.Finite) {k : ℕ} (hcard : S.ncard ≤ k) :
    T.Finite ∧ T.ncard ≤ k := by
  have hT : T = f '' S := hbij.image_eq.symm
  rw [hT]
  refine ⟨hfin.image f, ?_⟩
  calc (f '' S).ncard = S.ncard := hbij.injOn.ncard_image
    _ ≤ k := hcard

/-- Transfer `Finite` and exact `ncard = k` forward along a bijection `f : S ↔ T`. -/
lemma finite_and_ncard_eq_of_bijOn {α β : Type*} {S : Set α} {T : Set β} {f : α → β}
    (hbij : Set.BijOn f S T) (hfin : S.Finite) {k : ℕ} (hcard : S.ncard = k) :
    T.Finite ∧ T.ncard = k := by
  have hT : T = f '' S := hbij.image_eq.symm
  rw [hT]
  refine ⟨hfin.image f, ?_⟩
  rw [hbij.injOn.ncard_image, hcard]

/-- A strictly increasing function on a domain `I ⊆ ℝ` takes any value `c` at most once. -/
lemma finite_and_ncard_le_one_of_strictMonoOn_eq {I : Set ℝ} {f : ℝ → ℝ}
    (hmono : StrictMonoOn f I) (c : ℝ) :
    {x ∈ I | f x = c}.Finite ∧ {x ∈ I | f x = c}.ncard ≤ 1 := by
  have hsub : {x ∈ I | f x = c}.Subsingleton := by
    intro x hx y hy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd (hx.2.trans hy.2.symm) (hmono hx.1 hy.1 hlt).ne
    · exact heq
    · exact absurd (hy.2.trans hx.2.symm) (hmono hy.1 hx.1 hgt).ne
  refine ⟨hsub.finite, ?_⟩
  rcases hsub.eq_empty_or_singleton with h | ⟨x, h⟩ <;> simp [h]

/-- Split a set by a predicate `p` and add cardinality bounds on the two pieces. -/
lemma finite_and_ncard_le_of_split {α : Type*} {S : Set α} (p : α → Prop) {k₁ k₂ : ℕ}
    (h1 : {x ∈ S | p x}.Finite ∧ {x ∈ S | p x}.ncard ≤ k₁)
    (h2 : {x ∈ S | ¬ p x}.Finite ∧ {x ∈ S | ¬ p x}.ncard ≤ k₂) :
    S.Finite ∧ S.ncard ≤ k₁ + k₂ := by
  have hEq : S = {x ∈ S | p x} ∪ {x ∈ S | ¬ p x} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  rw [hEq]
  refine ⟨h1.1.union h2.1, ?_⟩
  calc ({x ∈ S | p x} ∪ {x ∈ S | ¬ p x}).ncard
      ≤ {x ∈ S | p x}.ncard + {x ∈ S | ¬ p x}.ncard := Set.ncard_union_le _ _
    _ ≤ k₁ + k₂ := Nat.add_le_add h1.2 h2.2

/-- Forced-inadmissible-root subtraction: if `A ⊆ R`, `R` is finite with `R.ncard ≤ k`,
and some `r_bad ∈ R` does not lie in `A`, then `A.Finite ∧ A.ncard ≤ k - 1`. -/
lemma finite_and_ncard_le_sub_one_of_inadmissible {α : Type*} {A R : Set α} {k : ℕ}
    (hsub : A ⊆ R) (hfin : R.Finite) (hcard : R.ncard ≤ k)
    {r_bad : α} (hmem : r_bad ∈ R) (hnot : r_bad ∉ A) :
    A.Finite ∧ A.ncard ≤ k - 1 := by
  have hAfin : A.Finite := hfin.subset hsub
  have hins_sub : insert r_bad A ⊆ R := Set.insert_subset hmem hsub
  have hins_card : (insert r_bad A).ncard = A.ncard + 1 := Set.ncard_insert_of_notMem hnot hAfin
  have hle : (insert r_bad A).ncard ≤ R.ncard := Set.ncard_le_ncard hins_sub hfin
  exact ⟨hAfin, by omega⟩

/-- Three pairwise distinct elements inside `S` together with `S.ncard ≤ 3` force `S.ncard = 3`. -/
lemma ncard_eq_three_of_three_distinct {α : Type*} {S : Set α}
    (hfin : S.Finite) (hle : S.ncard ≤ 3)
    {x₁ x₂ x₃ : α} (h1 : x₁ ∈ S) (h2 : x₂ ∈ S) (h3 : x₃ ∈ S)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    S.ncard = 3 := by
  have hsub : ({x₁, x₂, x₃} : Set α) ⊆ S := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hge : ({x₁, x₂, x₃} : Set α).ncard ≤ S.ncard := Set.ncard_le_ncard hsub hfin
  have h3 : ({x₁, x₂, x₃} : Set α).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [h12, h13])]
    rw [Set.ncard_insert_of_notMem (by simp [h23])]
    rw [Set.ncard_singleton]
  omega

/-! ## 2. Real Polynomial Root Parity and Odd-Degree Positive Root Bounds -/

/-- A real polynomial with positive leading coefficient is eventually strictly positive. -/
lemma exists_eval_pos_of_leadingCoeff_pos {p : Polynomial ℝ} (hlead : 0 < p.leadingCoeff)
    (a : ℝ) : ∃ M : ℝ, a < M ∧ 0 < p.eval M := by
  by_cases hdeg : p.natDegree = 0
  · refine ⟨a + 1, by linarith, ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg]
    simpa [Polynomial.leadingCoeff, hdeg] using hlead
  · have hdeg_pos : 0 < p.natDegree := Nat.pos_of_ne_zero hdeg
    have hp_ne : p ≠ 0 := by intro h; simp [h] at hlead
    have hdeg1 : (0 : WithBot ℕ) < p.degree := by
      rw [Polynomial.degree_eq_natDegree hp_ne]
      exact_mod_cast hdeg_pos
    have htend : Filter.Tendsto (fun x : ℝ => p.eval x) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg1 hlead.le
    have hev1 : ∀ᶠ x : ℝ in Filter.atTop, a < x := Filter.eventually_gt_atTop a
    have hev2 : ∀ᶠ x : ℝ in Filter.atTop, 0 < p.eval x :=
      htend.eventually (Filter.eventually_gt_atTop 0)
    exact (hev1.and hev2).exists

/-- A real polynomial with positive value at `0` and positive leading coefficient has an
even number of positive roots counted with multiplicity. -/
theorem even_card_pos_roots :
    ∀ (n : ℕ) (p : Polynomial ℝ), p.natDegree ≤ n →
      0 < p.eval 0 → 0 < p.leadingCoeff →
      Even (p.roots.filter (0 < ·)).card
  | 0, p, hdeg, _, _ => by
    have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hroots : p.roots = 0 :=
      Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (by rw [← hp0]; exact Polynomial.card_roots' p))
    simp [hroots]
  | n + 1, p, hdeg, hp0, hlead => by
    have hp_ne : p ≠ 0 := by
      intro h; rw [h, Polynomial.eval_zero] at hp0; exact lt_irrefl 0 hp0
    by_cases hempty : (p.roots.filter (0 < ·)) = 0
    · simp [hempty]
    · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hempty
      rw [Multiset.mem_filter, Polynomial.mem_roots hp_ne] at ha
      rcases ha with ⟨ha_root, ha_pos⟩
      have hdvd : (X - C a) ∣ p := Polynomial.dvd_iff_isRoot.mpr ha_root
      rcases hdvd with ⟨q, hq⟩
      have hmon_a : (X - C a).Monic := Polynomial.monic_X_sub_C a
      have hq_ne : q ≠ 0 := by
        intro h; rw [h, mul_zero] at hq; exact hp_ne hq
      have hq_lead : 0 < q.leadingCoeff := by
        have hlc : p.leadingCoeff = (X - C a).leadingCoeff * q.leadingCoeff := by
          rw [hq, Polynomial.leadingCoeff_mul]
        rw [hmon_a.leadingCoeff, one_mul] at hlc
        linarith
      have hq0 : q.eval 0 < 0 := by
        have hev : p.eval 0 = (-a) * q.eval 0 := by
          rw [hq]; simp
        nlinarith
      obtain ⟨M, hM_pos, hqM⟩ := exists_eval_pos_of_leadingCoeff_pos hq_lead 0
      have hcont : ContinuousOn (fun x => q.eval x) (Set.Icc 0 M) :=
        q.continuous.continuousOn
      have h0mem : (0 : ℝ) ∈ Set.Icc (q.eval 0) (q.eval M) := ⟨hq0.le, hqM.le⟩
      obtain ⟨b, hb_Icc, hb_root⟩ := intermediate_value_Icc hM_pos.le hcont h0mem
      have hb_pos : 0 < b := by
        rcases eq_or_lt_of_le hb_Icc.1 with h0 | hlt
        · exfalso; rw [← h0] at hb_root; linarith
        · exact hlt
      have hdvd_b : (X - C b) ∣ q := Polynomial.dvd_iff_isRoot.mpr hb_root
      rcases hdvd_b with ⟨r, hr⟩
      have hmon_b : (X - C b).Monic := Polynomial.monic_X_sub_C b
      have hr_ne : r ≠ 0 := by
        intro h; rw [h, mul_zero] at hr; exact hq_ne hr
      have hr_lead : 0 < r.leadingCoeff := by
        have hlc : q.leadingCoeff = (X - C b).leadingCoeff * r.leadingCoeff := by
          rw [hr, Polynomial.leadingCoeff_mul]
        rw [hmon_b.leadingCoeff, one_mul] at hlc
        linarith
      have hr0 : 0 < r.eval 0 := by
        have hev : q.eval 0 = (-b) * r.eval 0 := by
          rw [hr]; simp
        nlinarith
      have hdeg_p : p.natDegree = r.natDegree + 2 := by
        have h1 : p.natDegree = (X - C a).natDegree + q.natDegree := by
          rw [hq, Polynomial.natDegree_mul hmon_a.ne_zero hq_ne]
        have h2 : q.natDegree = (X - C b).natDegree + r.natDegree := by
          rw [hr, Polynomial.natDegree_mul hmon_b.ne_zero hr_ne]
        rw [Polynomial.natDegree_X_sub_C] at h1 h2
        omega
      have hr_deg : r.natDegree ≤ n := by omega
      have hih : Even (r.roots.filter (0 < ·)).card :=
        even_card_pos_roots n r hr_deg hr0 hr_lead
      have hroots_p : p.roots = a ::ₘ b ::ₘ r.roots := by
        rw [hq, hr]
        have hmul1 : (X - C a) * ((X - C b) * r) ≠ 0 := by
          rw [← hr, ← hq]; exact hp_ne
        have hmul2 : (X - C b) * r ≠ 0 := by rw [← hr]; exact hq_ne
        rw [Polynomial.roots_mul hmul1, Polynomial.roots_mul hmul2,
          Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
        simpa [Multiset.singleton_add] using Multiset.cons_swap b a r.roots
      have hfilt : (p.roots.filter (0 < ·)).card = (r.roots.filter (0 < ·)).card + 2 := by
        rw [hroots_p, Multiset.filter_cons_of_pos _ ha_pos, Multiset.filter_cons_of_pos _ hb_pos]
        simp [Nat.add_assoc]
      rw [hfilt]
      exact hih.add (even_two)

/-- An odd-degree real polynomial with `p(0) > 0` and positive leading coefficient has at
most `p.natDegree - 1` positive roots counted with multiplicity. -/
theorem card_pos_roots_le_of_odd_deg {p : Polynomial ℝ}
    (hodd : Odd p.natDegree) (hp0 : 0 < p.eval 0) (hlead : 0 < p.leadingCoeff) :
    (p.roots.filter (0 < ·)).card ≤ p.natDegree - 1 := by
  have heven : Even (p.roots.filter (0 < ·)).card :=
    even_card_pos_roots p.natDegree p le_rfl hp0 hlead
  have hle : (p.roots.filter (0 < ·)).card ≤ p.natDegree := by
    calc (p.roots.filter (0 < ·)).card ≤ p.roots.card := Multiset.card_le_card (Multiset.filter_le _ _)
      _ ≤ p.natDegree := Polynomial.card_roots' p
  have hne : (p.roots.filter (0 < ·)).card ≠ p.natDegree := by
    intro heq
    rw [heq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven
  omega

/-- Distinct positive roots of an odd-degree real polynomial with `p(0) > 0` and positive
leading coefficient form a finite set of cardinality at most `p.natDegree - 1`. -/
theorem posRoots_ncard_le_of_odd_deg {p : Polynomial ℝ}
    (hodd : Odd p.natDegree) (hp0 : 0 < p.eval 0) (hlead : 0 < p.leadingCoeff) :
    {r : ℝ | 0 < r ∧ p.IsRoot r}.Finite ∧
    {r : ℝ | 0 < r ∧ p.IsRoot r}.ncard ≤ p.natDegree - 1 := by
  have hp_ne : p ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hp0; exact lt_irrefl 0 hp0
  let F : Finset ℝ := (p.roots.filter (0 < ·)).toFinset
  have hEq : {r : ℝ | 0 < r ∧ p.IsRoot r} = (F : Set ℝ) := by
    ext r
    simp [F, Polynomial.mem_roots hp_ne, and_comm]
  rw [hEq]
  refine ⟨F.finite_toSet, ?_⟩
  rw [Set.ncard_coe_finset]
  calc F.card ≤ (p.roots.filter (0 < ·)).card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree - 1 := card_pos_roots_le_of_odd_deg hodd hp0 hlead

/-! ## 3. Factorization When Maximal Even Count of Positive Roots Is Attained -/

/-- Factoring out a finite strictly increasing list of distinct roots `ρ : Fin k → ℝ` from `p`. -/
lemma prod_X_sub_C_dvd_of_isRoot {k : ℕ} {p : Polynomial ℝ} {ρ : Fin k → ℝ}
    (hmono : StrictMono ρ) (hroot : ∀ i, p.IsRoot (ρ i)) :
    (∏ i : Fin k, (X - C (ρ i))) ∣ p := by
  have hcop : Pairwise (fun i j : Fin k => IsCoprime (X - C (ρ i)) (X - C (ρ j))) := by
    intro i j hij
    exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr (hmono.injective.ne hij)))
  exact Finset.prod_dvd_of_coprime (fun i _ j _ hij => hcop hij)
    (fun i _ => Polynomial.dvd_iff_isRoot.mpr (hroot i))

/-- If an odd-degree polynomial `p` (`p.natDegree = 2 * k + 1`, `p(0) > 0`, `p.leadingCoeff > 0`)
has `2 * k` strictly increasing positive roots `ρ : Fin (2 * k) → ℝ`, then
`p = (∏ i, (X - C (ρ i))) * q` where `q.eval r > 0` for all `r ≥ 0`. -/
theorem odd_deg_max_pos_roots_factor {k : ℕ} {p : Polynomial ℝ}
    (hdeg : p.natDegree = 2 * k + 1) (hp0 : 0 < p.eval 0) (hlead : 0 < p.leadingCoeff)
    {ρ : Fin (2 * k) → ℝ} (hmono : StrictMono ρ)
    (hpos : ∀ i, 0 < ρ i) (hroot : ∀ i, p.IsRoot (ρ i)) :
    ∃ q : Polynomial ℝ,
      p = (∏ i : Fin (2 * k), (X - C (ρ i))) * q ∧
      ∀ r ≥ 0, 0 < q.eval r := by
  have hp_ne : p ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hp0; exact lt_irrefl 0 hp0
  obtain ⟨q, hq⟩ := prod_X_sub_C_dvd_of_isRoot hmono hroot
  let Pprod : Polynomial ℝ := ∏ i : Fin (2 * k), (X - C (ρ i))
  have hmon : Pprod.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (ρ i))
  have hq_ne : q ≠ 0 := by
    intro h; rw [h, mul_zero] at hq; exact hp_ne hq
  have hq_lead : 0 < q.leadingCoeff := by
    have hlc : p.leadingCoeff = Pprod.leadingCoeff * q.leadingCoeff := by
      rw [hq, Polynomial.leadingCoeff_mul]
    rw [hmon.leadingCoeff, one_mul] at hlc
    linarith
  have hPprod_0 : 0 < Pprod.eval 0 := by
    have hev : Pprod.eval 0 = ∏ i : Fin (2 * k), (-ρ i) := by
      simp [Pprod, Polynomial.eval_prod]
    rw [hev]
    have hprod_eq : ∏ i : Fin (2 * k), (-ρ i) = (-1 : ℝ) ^ (2 * k) * ∏ i : Fin (2 * k), ρ i := by
      rw [Finset.prod_neg]
      simp [Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq, Even.neg_one_pow (even_two_mul k), one_mul]
    exact Finset.prod_pos fun i _ => hpos i
  have hq0 : 0 < q.eval 0 := by
    have hev : p.eval 0 = Pprod.eval 0 * q.eval 0 := by
      rw [hq, Polynomial.eval_mul]
    nlinarith
  have hq_no_pos : ∀ r > 0, q.eval r ≠ 0 := by
    intro r hr hqr
    have hodd : Odd p.natDegree := ⟨k, hdeg⟩
    have hcard_le : (p.roots.filter (0 < ·)).card ≤ 2 * k := by
      have h := card_pos_roots_le_of_odd_deg hodd hp0 hlead
      omega
    have hroots_eq : p.roots = Pprod.roots + q.roots := by
      rw [hq, Polynomial.roots_mul (by rw [← hq]; exact hp_ne)]
    have hPprod_roots : Pprod.roots = Finset.univ.val.map ρ := by
      have hne_i : ∀ i : Fin (2 * k), X - C (ρ i) ≠ 0 := fun i => (Polynomial.monic_X_sub_C _).ne_zero
      change (∏ i ∈ (Finset.univ : Finset (Fin (2 * k))), (X - C (ρ i))).roots = _
      rw [Polynomial.roots_prod (fun i => X - C (ρ i)) Finset.univ
        (Finset.prod_ne_zero_iff.mpr fun i _ => hne_i i)]
      simp [Polynomial.roots_X_sub_C]
    have hfilt_P : (Pprod.roots.filter (0 < ·)).card = 2 * k := by
      rw [hPprod_roots, Multiset.filter_eq_self.mpr]
      · simp
      · intro x hx
        rcases Multiset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact hpos i
    have hr_mem : r ∈ q.roots.filter (0 < ·) := by
      rw [Multiset.mem_filter, Polynomial.mem_roots hq_ne]
      exact ⟨hqr, hr⟩
    have hq_card_pos : 1 ≤ (q.roots.filter (0 < ·)).card :=
      Nat.succ_le_of_lt (Multiset.card_pos_iff_exists_mem.mpr ⟨r, hr_mem⟩)
    have hsum : (p.roots.filter (0 < ·)).card =
        (Pprod.roots.filter (0 < ·)).card + (q.roots.filter (0 < ·)).card := by
      rw [hroots_eq, Multiset.filter_add, Multiset.card_add]
    omega
  refine ⟨q, hq, fun r hr => ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · exact hq0
  · by_contra hle
    have hle' : q.eval r ≤ 0 := not_lt.mp hle
    have hlt : q.eval r < 0 := lt_of_le_of_ne hle' (hq_no_pos r hr_pos)
    have hcont : ContinuousOn (fun x => q.eval x) (Set.Icc 0 r) := q.continuous.continuousOn
    obtain ⟨c, hc_Icc, hc_zero⟩ :=
      intermediate_value_Icc' hr_pos.le hcont ⟨hlt.le, hq0.le⟩
    have hc_pos : 0 < c := by
      rcases eq_or_lt_of_le hc_Icc.1 with h0 | hpos_c
      · exfalso; rw [← h0] at hc_zero; linarith
      · exact hpos_c
    exact hq_no_pos c hc_pos hc_zero

/-- Derivative value of a factored polynomial `(∏ i, (X - C (ρ i))) * q` at `ρ i`. -/
lemma derivative_eval_prod_X_sub_C_mul {k : ℕ} (ρ : Fin k → ℝ) (q : Polynomial ℝ) (i : Fin k) :
    ((∏ j : Fin k, (X - C (ρ j))) * q).derivative.eval (ρ i) =
      (∏ j ∈ Finset.univ.erase i, (ρ i - ρ j)) * q.eval (ρ i) := by
  have hsplit : (∏ j : Fin k, (X - C (ρ j))) =
      (X - C (ρ i)) * ∏ j ∈ Finset.univ.erase i, (X - C (ρ j)) :=
    (Finset.mul_prod_erase Finset.univ (fun j => X - C (ρ j)) (Finset.mem_univ i)).symm
  rw [hsplit, mul_assoc, Polynomial.derivative_mul]
  simp [Polynomial.eval_prod]

/-! ## 4. Nearest-Root IVT Lemmas for Forced Inadmissible Roots -/

/-- Right-side nearest-root IVT lemma: if `H(e) > 0`, `P(e) < 0`, `P.leadingCoeff > 0`,
and `P(h) > 0` at every root `h > e` of `H`, then there exists an open interval
`I = (e, b)` (with `b > e`) on which `H > 0` everywhere and `P` has a root in `I`. -/
theorem exists_inadmissible_interval_right {P H : Polynomial ℝ} {e : ℝ}
    (hHe : 0 < H.eval e) (hPe : P.eval e < 0) (hPlead : 0 < P.leadingCoeff)
    (hPH : ∀ h > e, H.IsRoot h → 0 < P.eval h) :
    ∃ b : ℝ, e < b ∧ (∀ r ∈ Set.Ioo e b, 0 < H.eval r) ∧
      ∃ r_bad ∈ Set.Ioo e b, P.IsRoot r_bad := by
  have hH_ne : H ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hHe; exact lt_irrefl 0 hHe
  let R_H : Finset ℝ := (H.roots.filter (fun r => e < r)).toFinset
  by_cases hne : R_H.Nonempty
  · let h := R_H.min' hne
    have hh_mem : h ∈ R_H := Finset.min'_mem R_H hne
    have hh_spec : H.IsRoot h ∧ e < h := by
      simpa [R_H, Polynomial.mem_roots hH_ne] using hh_mem
    have hH_pos_on : ∀ r ∈ Set.Ioo e h, 0 < H.eval r := by
      intro r hr
      by_contra hle
      have hle' : H.eval r ≤ 0 := not_lt.mp hle
      have hcont : ContinuousOn (fun x => H.eval x) (Set.Icc e r) := H.continuous.continuousOn
      obtain ⟨c, hc_Icc, hc_zero⟩ := intermediate_value_Icc' hr.1.le hcont ⟨hle', hHe.le⟩
      have hc_gt : e < c := by
        rcases eq_or_lt_of_le hc_Icc.1 with h0 | hlt
        · exfalso; rw [← h0] at hc_zero; linarith
        · exact hlt
      have hc_mem : c ∈ R_H := by
        simp [R_H, Polynomial.mem_roots hH_ne, hc_zero, hc_gt]
      have hmin : h ≤ c := Finset.min'_le R_H c hc_mem
      linarith [hc_Icc.2, hr.2]
    have hPh : 0 < P.eval h := hPH h hh_spec.2 hh_spec.1
    have hcontP : ContinuousOn (fun x => P.eval x) (Set.Icc e h) := P.continuous.continuousOn
    obtain ⟨r_bad, hr_Icc, hr_root⟩ :=
      intermediate_value_Icc hh_spec.2.le hcontP ⟨hPe.le, hPh.le⟩
    have hr_Ioo : r_bad ∈ Set.Ioo e h := by
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hr_Icc.1 with h0 | hlt
        · exfalso; rw [← h0] at hr_root; linarith
        · exact hlt
      · rcases eq_or_lt_of_le hr_Icc.2 with h0 | hlt
        · exfalso; rw [h0] at hr_root; linarith
        · exact hlt
    exact ⟨h, hh_spec.2, hH_pos_on, r_bad, hr_Ioo, hr_root⟩
  · have hH_no_root : ∀ r > e, H.eval r ≠ 0 := by
      intro r hr hHr
      exact hne ⟨r, by simp [R_H, Polynomial.mem_roots hH_ne, hHr, hr]⟩
    have hH_pos_all : ∀ r > e, 0 < H.eval r := by
      intro r hr
      by_contra hle
      have hle' : H.eval r ≤ 0 := not_lt.mp hle
      have hcont : ContinuousOn (fun x => H.eval x) (Set.Icc e r) := H.continuous.continuousOn
      obtain ⟨c, hc_Icc, hc_zero⟩ := intermediate_value_Icc' hr.le hcont ⟨hle', hHe.le⟩
      have hc_gt : e < c := by
        rcases eq_or_lt_of_le hc_Icc.1 with h0 | hlt
        · exfalso; rw [← h0] at hc_zero; linarith
        · exact hlt
      exact hH_no_root c hc_gt hc_zero
    obtain ⟨M, hMe, hPM⟩ := exists_eval_pos_of_leadingCoeff_pos hPlead e
    have hcontP : ContinuousOn (fun x => P.eval x) (Set.Icc e M) := P.continuous.continuousOn
    obtain ⟨r_bad, hr_Icc, hr_root⟩ :=
      intermediate_value_Icc hMe.le hcontP ⟨hPe.le, hPM.le⟩
    have hr_Ioo : r_bad ∈ Set.Ioo e M := by
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hr_Icc.1 with h0 | hlt
        · exfalso; rw [← h0] at hr_root; linarith
        · exact hlt
      · rcases eq_or_lt_of_le hr_Icc.2 with h0 | hlt
        · exfalso; rw [h0] at hr_root; linarith
        · exact hlt
    exact ⟨M, hMe, fun r hr => hH_pos_all r hr.1, r_bad, hr_Ioo, hr_root⟩

/-- Left-side nearest-root IVT lemma: if `e > 0`, `H(e) < 0`, `P(0) > 0`, `P(e) < 0`,
and `P(h) > 0` at every root `h ∈ (0, e)` of `H`, then there exists an open interval
`I = (a, e)` (with `0 ≤ a < e`) on which `H < 0` everywhere and `P` has a root in `I`. -/
theorem exists_inadmissible_interval_left {P H : Polynomial ℝ} {e : ℝ}
    (he : 0 < e) (hHe : H.eval e < 0) (hP0 : 0 < P.eval 0) (hPe : P.eval e < 0)
    (hPH : ∀ h, 0 < h → h < e → H.IsRoot h → 0 < P.eval h) :
    ∃ a : ℝ, 0 ≤ a ∧ a < e ∧ (∀ r ∈ Set.Ioo a e, H.eval r < 0) ∧
      ∃ r_bad ∈ Set.Ioo a e, P.IsRoot r_bad := by
  have hH_ne : H ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hHe; exact lt_irrefl 0 hHe
  let R_H : Finset ℝ := (H.roots.filter (fun r => 0 < r ∧ r < e)).toFinset
  by_cases hne : R_H.Nonempty
  · let h := R_H.max' hne
    have hh_mem : h ∈ R_H := Finset.max'_mem R_H hne
    have hh_spec : H.IsRoot h ∧ 0 < h ∧ h < e := by
      simpa [R_H, Polynomial.mem_roots hH_ne] using hh_mem
    have hH_neg_on : ∀ r ∈ Set.Ioo h e, H.eval r < 0 := by
      intro r hr
      by_contra hge
      have hge' : 0 ≤ H.eval r := not_lt.mp hge
      have hcont : ContinuousOn (fun x => H.eval x) (Set.Icc r e) := H.continuous.continuousOn
      obtain ⟨c, hc_Icc, hc_zero⟩ := intermediate_value_Icc' hr.2.le hcont ⟨hHe.le, hge'⟩
      have hc_lt : c < e := by
        rcases eq_or_lt_of_le hc_Icc.2 with h0 | hlt
        · exfalso; rw [h0] at hc_zero; linarith
        · exact hlt
      have hc_pos : 0 < c := by linarith [hh_spec.2.1, hr.1, hc_Icc.1]
      have hc_mem : c ∈ R_H := by
        simp [R_H, Polynomial.mem_roots hH_ne, hc_zero, hc_pos, hc_lt]
      have hmax : c ≤ h := Finset.le_max' R_H c hc_mem
      linarith [hc_Icc.1, hr.1]
    have hPh : 0 < P.eval h := hPH h hh_spec.2.1 hh_spec.2.2 hh_spec.1
    have hcontP : ContinuousOn (fun x => P.eval x) (Set.Icc h e) := P.continuous.continuousOn
    obtain ⟨r_bad, hr_Icc, hr_root⟩ :=
      intermediate_value_Icc' hh_spec.2.2.le hcontP ⟨hPe.le, hPh.le⟩
    have hr_Ioo : r_bad ∈ Set.Ioo h e := by
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hr_Icc.1 with h0 | hlt
        · exfalso; rw [← h0] at hr_root; linarith
        · exact hlt
      · rcases eq_or_lt_of_le hr_Icc.2 with h0 | hlt
        · exfalso; rw [h0] at hr_root; linarith
        · exact hlt
    exact ⟨h, hh_spec.2.1.le, hh_spec.2.2, hH_neg_on, r_bad, hr_Ioo, hr_root⟩
  · have hH_no_root : ∀ r, 0 < r → r < e → H.eval r ≠ 0 := by
      intro r hr0 hre hHr
      exact hne ⟨r, by simp [R_H, Polynomial.mem_roots hH_ne, hHr, hr0, hre]⟩
    have hH_neg_all : ∀ r ∈ Set.Ioo 0 e, H.eval r < 0 := by
      intro r hr
      by_contra hge
      have hge' : 0 ≤ H.eval r := not_lt.mp hge
      have hcont : ContinuousOn (fun x => H.eval x) (Set.Icc r e) := H.continuous.continuousOn
      obtain ⟨c, hc_Icc, hc_zero⟩ := intermediate_value_Icc' hr.2.le hcont ⟨hHe.le, hge'⟩
      have hc_lt : c < e := by
        rcases eq_or_lt_of_le hc_Icc.2 with h0 | hlt
        · exfalso; rw [h0] at hc_zero; linarith
        · exact hlt
      have hc_pos : 0 < c := lt_of_lt_of_le hr.1 hc_Icc.1
      exact hH_no_root c hc_pos hc_lt hc_zero
    have hcontP : ContinuousOn (fun x => P.eval x) (Set.Icc 0 e) := P.continuous.continuousOn
    obtain ⟨r_bad, hr_Icc, hr_root⟩ :=
      intermediate_value_Icc' he.le hcontP ⟨hPe.le, hP0.le⟩
    have hr_Ioo : r_bad ∈ Set.Ioo 0 e := by
      refine ⟨?_, ?_⟩
      · rcases eq_or_lt_of_le hr_Icc.1 with h0 | hlt
        · exfalso; rw [← h0] at hr_root; linarith
        · exact hlt
      · rcases eq_or_lt_of_le hr_Icc.2 with h0 | hlt
        · exfalso; rw [h0] at hr_root; linarith
        · exact hlt
    exact ⟨0, le_rfl, he, hH_neg_all, r_bad, hr_Ioo, hr_root⟩

/-! ## 5. Multiplicity-2 Factor Subtraction -/

/-- If `(X - C e) ^ 2 ∣ P` for `e > 0`, where `P` has degree `2 * m + 3`, `P(0) > 0`, and
positive leading coefficient, then the quotient `Ptilde` has degree `2 * m + 1`,
`Ptilde(0) > 0`, positive leading coefficient, and `P` has at most `2 * m` positive roots
distinct from `e`. -/
theorem quotient_of_sq_dvd {m : ℕ} {P : Polynomial ℝ} {e : ℝ}
    (he : 0 < e) (hdeg : P.natDegree = 2 * m + 3)
    (hP0 : 0 < P.eval 0) (hPlead : 0 < P.leadingCoeff)
    (hdvd : (X - C e) ^ 2 ∣ P) :
    ∃ Ptilde : Polynomial ℝ,
      P = (X - C e) ^ 2 * Ptilde ∧
      Ptilde.natDegree = 2 * m + 1 ∧
      0 < Ptilde.eval 0 ∧
      0 < Ptilde.leadingCoeff ∧
      {r : ℝ | 0 < r ∧ r ≠ e ∧ P.IsRoot r}.Finite ∧
      {r : ℝ | 0 < r ∧ r ≠ e ∧ P.IsRoot r}.ncard ≤ 2 * m := by
  rcases hdvd with ⟨Ptilde, hP⟩
  have hP_ne : P ≠ 0 := by
    intro h; rw [h, Polynomial.eval_zero] at hP0; exact lt_irrefl 0 hP0
  have hmon : ((X - C e) ^ 2).Monic := (Polynomial.monic_X_sub_C e).pow 2
  have hPt_ne : Ptilde ≠ 0 := by
    intro h; rw [h, mul_zero] at hP; exact hP_ne hP
  have hPt_deg : Ptilde.natDegree = 2 * m + 1 := by
    have hmul : P.natDegree = ((X - C e) ^ 2).natDegree + Ptilde.natDegree := by
      rw [hP, Polynomial.natDegree_mul hmon.ne_zero hPt_ne]
    have h2 : ((X - C e) ^ 2).natDegree = 2 := by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
    omega
  have hPt_lead : 0 < Ptilde.leadingCoeff := by
    have hlc : P.leadingCoeff = ((X - C e) ^ 2).leadingCoeff * Ptilde.leadingCoeff := by
      rw [hP, Polynomial.leadingCoeff_mul]
    rw [hmon.leadingCoeff, one_mul] at hlc
    linarith
  have hPt_0 : 0 < Ptilde.eval 0 := by
    have hev : P.eval 0 = e ^ 2 * Ptilde.eval 0 := by
      rw [hP]; simp
    have he2 : 0 < e ^ 2 := sq_pos_of_pos he
    nlinarith
  have hbound := posRoots_ncard_le_of_odd_deg (p := Ptilde) ⟨m, hPt_deg⟩ hPt_0 hPt_lead
  have hsub : {r : ℝ | 0 < r ∧ r ≠ e ∧ P.IsRoot r} ⊆ {r : ℝ | 0 < r ∧ Ptilde.IsRoot r} := by
    intro r ⟨hr_pos, hr_ne, hr_root⟩
    refine ⟨hr_pos, ?_⟩
    have hev : ((r - e) ^ 2) * Ptilde.eval r = 0 := by
      have h := hr_root
      rw [Polynomial.IsRoot, hP] at h
      simpa using h
    have hne : (r - e) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hr_ne)
    exact (mul_eq_zero.mp hev).resolve_left hne
  have hfin : {r : ℝ | 0 < r ∧ r ≠ e ∧ P.IsRoot r}.Finite := hbound.1.subset hsub
  have hcard : {r : ℝ | 0 < r ∧ r ≠ e ∧ P.IsRoot r}.ncard ≤ 2 * m := by
    calc {r : ℝ | 0 < r ∧ r ≠ e ∧ P.IsRoot r}.ncard
        ≤ {r : ℝ | 0 < r ∧ Ptilde.IsRoot r}.ncard := Set.ncard_le_ncard hsub hbound.1
      _ ≤ Ptilde.natDegree - 1 := hbound.2
      _ = 2 * m := by omega
  exact ⟨Ptilde, hP, hPt_deg, hPt_0, hPt_lead, hfin, hcard⟩

/-! ## 6. Monic Real Hurwitz Polynomial Constant-Term Sign -/

/-- Every monic real polynomial whose complex roots all lie in the open left half-plane
`Re(μ) < 0` has strictly positive constant term `p(0) > 0`. -/
theorem eval_zero_pos_of_monic_roots_re_neg :
    ∀ (n : ℕ) (p : Polynomial ℝ), p.natDegree ≤ n → p.Monic →
      (∀ μ : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot μ → μ.re < 0) →
      0 < p.eval 0
  | 0, p, hdeg, hmon, _ => by
    have h0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon h0
    simp [hp1]
  | n + 1, p, hdeg, hmon, hroots => by
    by_cases h0 : p.natDegree = 0
    · have hp1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmon h0
      simp [hp1]
    · have hdegC : (p.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective Complex.ofReal_injective,
          Polynomial.degree_eq_natDegree hmon.ne_zero]
        exact_mod_cast h0
      obtain ⟨μ, hμ_root⟩ := IsAlgClosed.exists_root (p.map (algebraMap ℝ ℂ)) hdegC
      have hμ_re : μ.re < 0 := hroots μ hμ_root
      by_cases him : μ.im = 0
      · have hμ_real : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [him])
        have ha_root : p.IsRoot μ.re := by
          rw [hμ_real, Polynomial.IsRoot, Polynomial.eval_map] at hμ_root
          have hmap : (↑μ.re : ℂ) = algebraMap ℝ ℂ μ.re := rfl
          rw [hmap, Polynomial.eval₂_at_apply] at hμ_root
          exact Complex.ofReal_eq_zero.mp hμ_root
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr ha_root
        have hmon_a : (X - C μ.re).Monic := Polynomial.monic_X_sub_C μ.re
        have hq_mon : q.Monic := hmon_a.of_mul_monic_left (hq.symm ▸ hmon)
        have hq_deg : q.natDegree ≤ n := by
          have h1 : p.natDegree = 1 + q.natDegree := by
            rw [hq, Polynomial.natDegree_mul hmon_a.ne_zero hq_mon.ne_zero,
              Polynomial.natDegree_X_sub_C]
          omega
        have hq_roots : ∀ ν : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot ν → ν.re < 0 := by
          intro ν hν
          refine hroots ν ?_
          rw [hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, hν, mul_zero]
        have hq0 : 0 < q.eval 0 :=
          eval_zero_pos_of_monic_roots_re_neg n q hq_deg hq_mon hq_roots
        rw [hq]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
          zero_sub]
        nlinarith
      · -- Complex conjugate pair `μ, star μ` with `μ.im ≠ 0`.
        let Q : Polynomial ℝ := X ^ 2 - C (2 * μ.re) * X + C (Complex.normSq μ)
        have hQ_mon : Q.Monic := by
          have hdeg1 : (-C (2 * μ.re) * X + C (Complex.normSq μ)).degree < (X ^ 2 : Polynomial ℝ).degree := by
            rw [Polynomial.degree_X_pow]
            refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
            · calc (-C (2 * μ.re) * X).degree
                  ≤ (-C (2 * μ.re)).degree + X.degree := Polynomial.degree_mul_le _ _
                _ ≤ 0 + 1 := by
                  rw [Polynomial.degree_neg, Polynomial.degree_X]
                  exact add_le_add Polynomial.degree_C_le le_rfl
                _ < 2 := by decide
            · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
          have hQeq : Q = X ^ 2 + (-C (2 * μ.re) * X + C (Complex.normSq μ)) := by
            simp only [Q]; ring
          rw [hQeq]
          exact (Polynomial.monic_X_pow 2).add_of_left hdeg1
        have hQ_map : Q.map (algebraMap ℝ ℂ) = (X - C μ) * (X - C (starRingEnd ℂ μ)) := by
          have hsum : μ + starRingEnd ℂ μ = ((2 * μ.re : ℝ) : ℂ) := by
            apply Complex.ext <;> simp [two_mul]
          have hprod : μ * starRingEnd ℂ μ = ((Complex.normSq μ : ℝ) : ℂ) :=
            Complex.mul_conj μ
          have hR : (X - C μ) * (X - C (starRingEnd ℂ μ)) =
              X ^ 2 - C (μ + starRingEnd ℂ μ) * X + C (μ * starRingEnd ℂ μ) := by
            simp only [map_add, map_mul]; ring
          rw [hR, hsum, hprod]
          simp [Q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]
        have hconj_root : (p.map (algebraMap ℝ ℂ)).IsRoot (starRingEnd ℂ μ) := by
          rw [Polynomial.IsRoot] at hμ_root ⊢
          have hconj := congr_arg (starRingEnd ℂ) hμ_root
          rw [map_zero] at hconj
          have hev : starRingEnd ℂ (Polynomial.eval μ (p.map (algebraMap ℝ ℂ))) =
              Polynomial.eval (starRingEnd ℂ μ) (p.map (algebraMap ℝ ℂ)) := by
            rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
            congr 1
            ext r
            simp
          rw [← hev, hconj]
        have hμ_ne_conj : μ ≠ starRingEnd ℂ μ := by
          intro h
          have him' := congr_arg Complex.im h
          simp at him'
          exact him (by linarith)
        have hdvdC : Q.map (algebraMap ℝ ℂ) ∣ p.map (algebraMap ℝ ℂ) := by
          rw [hQ_map]
          have hcop : IsCoprime (X - C μ) (X - C (starRingEnd ℂ μ)) :=
            Polynomial.isCoprime_X_sub_C_of_isUnit_sub
              (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hμ_ne_conj))
          exact hcop.mul_dvd (Polynomial.dvd_iff_isRoot.mpr hμ_root)
            (Polynomial.dvd_iff_isRoot.mpr hconj_root)
        have hdvdR : Q ∣ p := by
          rw [← Polynomial.modByMonic_eq_zero_iff_dvd hQ_mon]
          have hremC : (p %ₘ Q).map (algebraMap ℝ ℂ) = 0 := by
            rw [Polynomial.map_modByMonic (algebraMap ℝ ℂ) hQ_mon]
            exact (Polynomial.modByMonic_eq_zero_iff_dvd (hQ_mon.map _)).mpr hdvdC
          exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
            (by simpa using hremC)
        rcases hdvdR with ⟨q, hq⟩
        have hq_mon : q.Monic := hQ_mon.of_mul_monic_left (hq.symm ▸ hmon)
        have hQ_deg : Q.natDegree = 2 := by
          have hC := congr_arg Polynomial.natDegree hQ_map
          rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective,
            Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero
              (Polynomial.monic_X_sub_C _).ne_zero,
            Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at hC
          exact hC
        have hq_deg : q.natDegree ≤ n := by
          have h1 : p.natDegree = 2 + q.natDegree := by
            rw [hq, Polynomial.natDegree_mul hQ_mon.ne_zero hq_mon.ne_zero, hQ_deg]
          omega
        have hq_roots : ∀ ν : ℂ, (q.map (algebraMap ℝ ℂ)).IsRoot ν → ν.re < 0 := by
          intro ν hν
          refine hroots ν ?_
          rw [hq, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul, hν, mul_zero]
        have hq0 : 0 < q.eval 0 :=
          eval_zero_pos_of_monic_roots_re_neg n q hq_deg hq_mon hq_roots
        have hQ0 : 0 < Q.eval 0 := by
          have hμ_ne : μ ≠ 0 := by
            intro h; rw [h, Complex.zero_re] at hμ_re; exact lt_irrefl 0 hμ_re
          simp [Q, Complex.normSq_pos.mpr hμ_ne]
        rw [hq, Polynomial.eval_mul]
        exact mul_pos hQ0 hq0

end ConradiErk
