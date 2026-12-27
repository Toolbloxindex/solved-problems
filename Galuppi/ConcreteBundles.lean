module

public import Galuppi.AssociatedFrame

/-!
# Concrete Veronese Ulrich Bundles and Sylvester Resultant (Unconditional Inhabitants)

This module constructs 100% unconditional inhabitants of our core algebraic-geometric structures:
1. Monomial Čech cohomology of the line bundles `O_{ℙ^{n-1}}(t)` (`trivialBundle n`) for all
   `n ≥ 2` and `t : ℤ` via an explicit contracting cone homotopy on every Laurent exponent
   `α` having at least one nonnegative coordinate.
2. `veroneseUlrichBundle_n_two (d : ℕ) (hd : 2 ≤ d) : VeroneseUlrichBundle 2 d` (`E = O`, `r = 1`).
3. The Euler quotient bundle `quotientBundle m : StandardBundle (m + 1) m` on `ℙ^m`, its short
   exact sequence of Čech cochain complexes `0 → C^q(O(t - 1)) → C^q(O(t))^{m+1} → C^q(Q(t)) → 0`,
   and `veroneseUlrichBundle_n_three_d_two : VeroneseUlrichBundle 3 2` (the non-trivial rank-2
   Ulrich bundle `Q` on `ℙ^2`).
4. `macaulayResultant_n_two_d_two : MacaulayResultant 2 2` (the 4×4 Sylvester resultant of two
   binary quadratics, with complete algebraic proofs of vanishing equivalence and irreducibility).
-/

@[expose] public section

noncomputable section

open MvPolynomial Ideal Matrix
open scoped BigOperators

namespace Galuppi

/-! ## 1. The trivial line bundle `O_{ℙ^{n-1}}` and its monomial Čech cohomology -/

/-- Convert a degree-`k` monomial index `MonoIdx n k` into its nonnegative Laurent exponent. -/
def monoIdxToLaurentExp {n k : ℕ} (m : MonoIdx n k) : LaurentExp n :=
  fun i => (m.1 i : ℤ)

lemma monoIdxToLaurentExp_injective {n k : ℕ} :
    Function.Injective (@monoIdxToLaurentExp n k) := by
  intro a b h
  apply Subtype.ext; funext i
  exact Int.ofNat.inj (congr_fun h i)

lemma laurentDeg_monoIdxToLaurentExp {n k : ℕ} (m : MonoIdx n k) :
    laurentDeg (monoIdxToLaurentExp m) = (k : ℤ) := by
  unfold laurentDeg monoIdxToLaurentExp
  rw [← Nat.cast_sum, m.2]

/-- The trivial line bundle `O_{ℙ^{n-1}}` of rank `1`. -/
def trivialBundle (n : ℕ) : StandardBundle n 1 where
  g _ _ := 1
  g_self _ := rfl
  g_cocycle _ _ _ := by
    apply Matrix.ext; intro a b
    obtain rfl : a = 0 := Subsingleton.elim a 0
    obtain rfl : b = 0 := Subsingleton.elim b 0
    simp [Matrix.mul_apply]

lemma trivialBundle_gMat (n : ℕ) (i j : Fin n) :
    (trivialBundle n).gMat i j = 1 := by
  apply Matrix.ext; intro a b
  obtain rfl : a = 0 := Subsingleton.elim a 0
  obtain rfl : b = 0 := Subsingleton.elim b 0
  rfl

lemma cechDiff_trivial_val {n : ℕ} (t : ℤ) (q : ℕ)
    (ω : CechCochain (trivialBundle n) t q) (S : Simplex n (q + 1)) (a : Fin 1) :
    (cechDiff (trivialBundle n) t q ω S a).1 =
      ∑ x ∈ S.1.attach, altSign S.1 x.1 • (ω (eraseSimplex S x.1 x.2) 0).1 := by
  obtain rfl : a = 0 := Subsingleton.elim a 0
  rw [cechDiff_apply_val]
  refine Finset.sum_congr rfl fun x _ => congr_arg (altSign S.1 x.1 • ·) ?_
  simp [trivialBundle_gMat]

lemma cechDiff_trivial_coeff {n : ℕ} (t : ℤ) (q : ℕ)
    (ω : CechCochain (trivialBundle n) t q) (S : Simplex n (q + 1)) (α : LaurentExp n) :
    ((cechDiff (trivialBundle n) t q ω S 0).1).coeff α =
      ∑ x ∈ S.1.attach, altSign S.1 x.1 * ((ω (eraseSimplex S x.1 x.2) 0).1).coeff α := by
  rw [cechDiff_trivial_val, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

/-- Fundamental sign identity for inserting `i₀ ∉ S` and erasing `y ∈ S`. -/
lemma altSign_insert_erase_mul {n : ℕ} (S : Finset (Fin n)) {i₀ y : Fin n}
    (hi₀ : i₀ ∉ S) (hy : y ∈ S) :
    altSign (insert i₀ S) y * altSign (insert i₀ S) i₀ =
      -(altSign S y * altSign (insert i₀ (S.erase y)) i₀) := by
  have hne : i₀ ≠ y := fun h => hi₀ (h ▸ hy)
  simp only [altSign, ← pow_add, posIn_insert_self]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := posIn_insert_of_lt S hi₀ hlt
    have h2 := posIn_erase_of_gt S hlt
    exact neg_one_pow_succ_eq (by omega)
  · have h1 := posIn_insert_of_gt S hgt
    have h2 := posIn_erase_of_lt S hy hgt
    exact neg_one_pow_succ_eq (by omega)

/-- Pick a canonical index `i₀` with `0 ≤ α i₀`, if one exists. -/
def firstNonNeg {n : ℕ} (α : LaurentExp n) : Option (Fin n) :=
  if h : (Finset.univ.filter fun i : Fin n => 0 ≤ α i).Nonempty then
    some ((Finset.univ.filter fun i : Fin n => 0 ≤ α i).min' h)
  else
    none

lemma firstNonNeg_nonneg {n : ℕ} {α : LaurentExp n} {i₀ : Fin n}
    (h : firstNonNeg α = some i₀) : 0 ≤ α i₀ := by
  unfold firstNonNeg at h
  split_ifs at h with hne
  have heq := Option.some.inj h
  subst heq
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2

lemma firstNonNeg_isSome_of_exists {n : ℕ} {α : LaurentExp n} (h : ∃ i : Fin n, 0 ≤ α i) :
    ∃ i₀ : Fin n, firstNonNeg α = some i₀ := by
  rcases h with ⟨i, hi⟩
  have hne : (Finset.univ.filter fun j : Fin n => 0 ≤ α j).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨(Finset.univ.filter fun j : Fin n => 0 ≤ α j).min' hne, ?_⟩
  simp [firstNonNeg, hne]

/-- Project a Laurent polynomial onto exponents whose `firstNonNeg` equals `some i₀`. -/
def filterFirstNonNeg {n : ℕ} (i₀ : Fin n) (p : LaurentPoly n) : LaurentPoly n :=
  ∑ α ∈ p.coeff.support.filter (fun α => firstNonNeg α = some i₀),
    AddMonoidAlgebra.single α (p.coeff α)

lemma filterFirstNonNeg_coeff {n : ℕ} (i₀ : Fin n) (p : LaurentPoly n) (α : LaurentExp n) :
    (filterFirstNonNeg i₀ p).coeff α = if firstNonNeg α = some i₀ then p.coeff α else 0 := by
  unfold filterFirstNonNeg
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases h1 : firstNonNeg α = some i₀
  · rw [ite_eq_left h1]
    by_cases hmem : α ∈ p.coeff.support
    · rw [Finset.sum_eq_single α]
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro β _ hne
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨hmem, h1⟩) hnot
    · rw [Finsupp.notMem_support_iff.mp hmem]
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hne : β ≠ α := fun heq => hmem (heq ▸ (Finset.mem_filter.mp hβ).1)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne]
  · rw [ite_eq_right h1]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hne : β ≠ α := fun heq => h1 (heq ▸ (Finset.mem_filter.mp hβ).2)
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne]

/-- Insert a vertex `x ∉ T` into a `q`-simplex to get a `(q+1)`-simplex. -/
def insertSimplex {n q : ℕ} (T : Simplex n q) (x : Fin n) (hx : x ∉ T.1) : Simplex n (q + 1) :=
  ⟨insert x T.1, by rw [Finset.card_insert_of_notMem hx, T.2]⟩

/-- Contracting cone homotopy for `O_{ℙ^{n-1}}(t)`: any `(q+1)`-cocycle `ω` whose supported
exponents all have at least one nonnegative coordinate is a Čech coboundary. -/
theorem cech_exact_trivial_of_exists_nonneg {n : ℕ} (t : ℤ) (q : ℕ)
    (ω : CechCochain (trivialBundle n) t (q + 1))
    (hcoc : cechDiff (trivialBundle n) t (q + 1) ω = 0)
    (hsupp : ∀ (S : Simplex n (q + 1)) (α : LaurentExp n),
      α ∈ (ω S 0).1.coeff.support → ∃ i : Fin n, 0 ≤ α i) :
    ω ∈ LinearMap.range (cechDiff (trivialBundle n) t q) := by
  let η : CechCochain (trivialBundle n) t q := fun T _ =>
    ⟨∑ x ∈ T.1ᶜ.attach,
        altSign (insert x.1 T.1) x.1 •
          filterFirstNonNeg x.1
            (ω (insertSimplex T x.1 (Finset.mem_compl.mp x.2)) 0).1, by
      intro α hα
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hα
      obtain ⟨x, _, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, filterFirstNonNeg_coeff] at hxne
      split_ifs at hxne with hfn
      · have hmem : α ∈ (ω (insertSimplex T x.1 (Finset.mem_compl.mp x.2)) 0).1.coeff.support :=
          Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hxne)
        have hdeg := (ω (insertSimplex T x.1 (Finset.mem_compl.mp x.2)) 0).2 α hmem
        refine ⟨hdeg.1, fun j hjT => ?_⟩
        by_cases hjx : j = x.1
        · subst hjx; exact firstNonNeg_nonneg hfn
        · exact hdeg.2 j (fun hmem' => by
            rcases Finset.mem_insert.mp hmem' with rfl | hjT'
            · exact hjx rfl
            · exact hjT hjT')
      · simp at hxne⟩
  have hη_coeff : ∀ (T : Simplex n q) (α : LaurentExp n) (i₀ : Fin n),
      firstNonNeg α = some i₀ →
      ((η T 0).1).coeff α =
        if hi : i₀ ∉ T.1 then
          altSign (insert i₀ T.1) i₀ * ((ω (insertSimplex T i₀ hi) 0).1).coeff α
        else 0 := by
    intro T α i₀ hfn
    change (∑ x ∈ T.1ᶜ.attach, altSign (insert x.1 T.1) x.1 •
      filterFirstNonNeg x.1 (ω (insertSimplex T x.1 (Finset.mem_compl.mp x.2)) 0).1).coeff α = _
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hi : i₀ ∉ T.1
    · rw [dite_eq_left hi]
      have hmem : (⟨i₀, Finset.mem_compl.mpr hi⟩ : { x // x ∈ T.1ᶜ }) ∈ T.1ᶜ.attach :=
        Finset.mem_attach _ _
      rw [Finset.sum_eq_single ⟨i₀, Finset.mem_compl.mpr hi⟩]
      · rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
          filterFirstNonNeg_coeff, ite_eq_left hfn]
      · intro x _ hne
        have hne' : x.1 ≠ i₀ := fun h => hne (Subtype.ext h)
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
          filterFirstNonNeg_coeff, ite_eq_right (by rw [hfn]; exact fun h => hne' (Option.some.inj h).symm),
          mul_zero]
      · intro hnot; exact absurd hmem hnot
    · rw [dite_eq_right hi]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne' : x.1 ≠ i₀ := fun h => (Finset.mem_compl.mp x.2) (h ▸ not_not.mp hi)
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        filterFirstNonNeg_coeff, ite_eq_right (by rw [hfn]; exact fun h => hne' (Option.some.inj h).symm),
        mul_zero]
  refine ⟨η, ?_⟩
  funext S a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  apply Subtype.ext
  ext α
  rw [cechDiff_trivial_coeff]
  by_cases hex : ∃ i : Fin n, 0 ≤ α i
  · obtain ⟨i₀, hfn⟩ := firstNonNeg_isSome_of_exists hex
    by_cases hiS : i₀ ∈ S.1
    · rw [Finset.sum_eq_single ⟨i₀, hiS⟩]
      · have hnot : i₀ ∉ (eraseSimplex S i₀ hiS).1 := Finset.notMem_erase i₀ S.1
        rw [hη_coeff (eraseSimplex S i₀ hiS) α i₀ hfn, dite_eq_left hnot]
        have hins : insertSimplex (eraseSimplex S i₀ hiS) i₀ hnot = S :=
          Subtype.ext (Finset.insert_erase hiS)
        have hset : insert i₀ (eraseSimplex S i₀ hiS).1 = S.1 := Finset.insert_erase hiS
        rw [hins, hset, ← mul_assoc, altSign_mul_self, one_mul]
      · intro x _ hne
        have hne' : x.1 ≠ i₀ := fun h => hne (Subtype.ext h)
        have hmem_er : i₀ ∈ (eraseSimplex S x.1 x.2).1 :=
          Finset.mem_erase.mpr ⟨hne'.symm, hiS⟩
        rw [hη_coeff (eraseSimplex S x.1 x.2) α i₀ hfn, dite_eq_right (not_not.mpr hmem_er), mul_zero]
      · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
    · let S' : Simplex n (q + 2) := insertSimplex S i₀ hiS
      have hcoc0 : ((cechDiff (trivialBundle n) t (q + 1) ω S' 0).1).coeff α = 0 := by
        rw [hcoc]; rfl
      rw [cechDiff_trivial_coeff] at hcoc0
      have hiS' : i₀ ∈ S'.1 := Finset.mem_insert_self i₀ S.1
      have hsplit :
          (∑ x ∈ S'.1.attach, altSign S'.1 x.1 * ((ω (eraseSimplex S' x.1 x.2) 0).1).coeff α) =
          altSign S'.1 i₀ * ((ω S 0).1).coeff α +
          ∑ y ∈ S.1.attach,
            altSign S'.1 y.1 *
              ((ω (insertSimplex (eraseSimplex S y.1 y.2) i₀
                (fun h => hiS (Finset.mem_of_mem_erase h))) 0).1).coeff α := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_attach S'.1 ⟨i₀, hiS'⟩)]
        congr 1
        · have her : eraseSimplex S' i₀ hiS' = S :=
            Subtype.ext (Finset.erase_insert hiS)
          rw [her]
        · refine Finset.sum_bij
            (fun x hx => ⟨x.1, by
              have hne : x.1 ≠ i₀ := fun h => (Finset.ne_of_mem_erase hx) (Subtype.ext h)
              exact (Finset.mem_insert.mp x.2).resolve_left hne⟩)
            (fun _ _ => Finset.mem_attach _ _)
            (fun x₁ _ x₂ _ h => Subtype.ext (Subtype.mk.inj h))
            (fun y _ => ⟨⟨y.1, Finset.mem_insert_of_mem y.2⟩,
              Finset.mem_erase.mpr ⟨fun h => hiS ((Subtype.mk.inj h) ▸ y.2),
                Finset.mem_attach _ _⟩, rfl⟩)
            (fun x hx => by
              have hne : x.1 ≠ i₀ := fun h => (Finset.ne_of_mem_erase hx) (Subtype.ext h)
              have hxS : x.1 ∈ S.1 := (Finset.mem_insert.mp x.2).resolve_left hne
              congr 1
              have hsimp : eraseSimplex S' x.1 x.2 =
                  insertSimplex (eraseSimplex S x.1 hxS) i₀
                    (fun h => hiS (Finset.mem_of_mem_erase h)) := by
                apply Subtype.ext
                change (insert i₀ S.1).erase x.1 = insert i₀ (S.1.erase x.1)
                exact Finset.erase_insert_of_ne hne.symm
              rw [hsimp])
      rw [hsplit] at hcoc0
      have hmul0 : altSign S'.1 i₀ *
          (altSign S'.1 i₀ * ((ω S 0).1).coeff α +
          ∑ y ∈ S.1.attach,
            altSign S'.1 y.1 *
              ((ω (insertSimplex (eraseSimplex S y.1 y.2) i₀
                (fun h => hiS (Finset.mem_of_mem_erase h))) 0).1).coeff α) = 0 := by
        rw [hcoc0, mul_zero]
      rw [mul_add, ← mul_assoc, altSign_mul_self, one_mul, Finset.mul_sum] at hmul0
      have hterm : ∀ y ∈ S.1.attach,
          altSign S'.1 i₀ *
            (altSign S'.1 y.1 *
              ((ω (insertSimplex (eraseSimplex S y.1 y.2) i₀
                (fun h => hiS (Finset.mem_of_mem_erase h))) 0).1).coeff α) =
          -(altSign S.1 y.1 * ((η (eraseSimplex S y.1 y.2) 0).1).coeff α) := by
        intro y _
        have hnot_er : i₀ ∉ (eraseSimplex S y.1 y.2).1 :=
          fun h => hiS (Finset.mem_of_mem_erase h)
        rw [hη_coeff (eraseSimplex S y.1 y.2) α i₀ hfn, dite_eq_left hnot_er]
        have hsign := altSign_insert_erase_mul S.1 hiS y.2
        change altSign (insert i₀ S.1) i₀ *
            (altSign (insert i₀ S.1) y.1 * _) =
          -(altSign S.1 y.1 * (altSign (insert i₀ (S.1.erase y.1)) i₀ * _))
        calc altSign (insert i₀ S.1) i₀ * (altSign (insert i₀ S.1) y.1 *
              ((ω (insertSimplex (eraseSimplex S y.1 y.2) i₀ hnot_er) 0).1).coeff α)
            = (altSign (insert i₀ S.1) y.1 * altSign (insert i₀ S.1) i₀) *
                ((ω (insertSimplex (eraseSimplex S y.1 y.2) i₀ hnot_er) 0).1).coeff α := by ring
          _ = -(altSign S.1 y.1 * altSign (insert i₀ (S.1.erase y.1)) i₀) *
                ((ω (insertSimplex (eraseSimplex S y.1 y.2) i₀ hnot_er) 0).1).coeff α := by rw [hsign]
          _ = -(altSign S.1 y.1 * (altSign (insert i₀ (S.1.erase y.1)) i₀ *
                ((ω (insertSimplex (eraseSimplex S y.1 y.2) i₀ hnot_er) 0).1).coeff α)) := by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib] at hmul0
      linear_combination -hmul0
  · have hnone : firstNonNeg α = none := by
      unfold firstNonNeg
      rw [dite_eq_right]
      rintro ⟨i, hi⟩
      exact hex ⟨i, (Finset.mem_filter.mp hi).2⟩
    have hω0 : ((ω S 0).1).coeff α = 0 := by
      by_contra hne
      exact hex (hsupp S α (Finsupp.mem_support_iff.mpr hne))
    rw [hω0]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hη0 : ((η (eraseSimplex S x.1 x.2) 0).1).coeff α = 0 := by
      change (∑ y ∈ (eraseSimplex S x.1 x.2).1ᶜ.attach,
        altSign (insert y.1 (eraseSimplex S x.1 x.2).1) y.1 •
          filterFirstNonNeg y.1 (ω (insertSimplex (eraseSimplex S x.1 x.2) y.1
            (Finset.mem_compl.mp y.2)) 0).1).coeff α = 0
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, filterFirstNonNeg_coeff,
        ite_eq_right (by rw [hnone]; simp), mul_zero]
    rw [hη0, mul_zero]

/-- Vanishing of intermediate Čech cohomology `H^{q+1}(ℙ^{n-1}, O(t)) = 0` for all `q + 1 ≤ n - 2`
and ALL twists `t : ℤ`. -/
theorem cech_exact_trivial_mid {n : ℕ} (t : ℤ) (q : ℕ) (hq : q + 1 ≤ n - 2) :
    LinearMap.ker (cechDiff (trivialBundle n) t (q + 1)) ≤
      LinearMap.range (cechDiff (trivialBundle n) t q) := by
  intro ω hω
  refine cech_exact_trivial_of_exists_nonneg t q ω (LinearMap.mem_ker.mp hω) fun S α hα => ?_
  have hlt : S.1.card < (Finset.univ : Finset (Fin n)).card := by
    rw [S.2, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨i, _, hiS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨i, ((ω S 0).2 α hα).2 i hiS⟩

/-- Vanishing of top Čech cohomology `H^{n-1}(ℙ^{n-1}, O(t)) = 0` whenever `-(n : ℤ) < t`. -/
theorem cech_exact_trivial_top_of_gt {n : ℕ} (hn : 2 ≤ n) (t : ℤ) (ht : -(n : ℤ) < t) :
    LinearMap.ker (cechDiff (trivialBundle n) t ((n - 2) + 1)) ≤
      LinearMap.range (cechDiff (trivialBundle n) t (n - 2)) := by
  intro ω _
  refine cech_exact_trivial_of_exists_nonneg t (n - 2) ω
    (cechDiff_top_eq_zero (trivialBundle n) t ω hn) fun S α hα => ?_
  by_contra hall
  push Not at hall
  have hle : ∀ i : Fin n, α i ≤ -1 := fun i => by have := hall i; omega
  have hsum : laurentDeg α ≤ -(n : ℤ) := by
    calc laurentDeg α = ∑ i : Fin n, α i := rfl
      _ ≤ ∑ _i : Fin n, (-1 : ℤ) := Finset.sum_le_sum fun i _ => hle i
      _ = -(n : ℤ) := by simp
  have hdeg := ((ω S 0).2 α hα).1
  omega

/-- Global sections of `O_{ℙ^{n-1}}(t)` vanish for every negative twist `t < 0` (`n ≥ 2`). -/
theorem cechH0_trivial_eq_bot_of_neg {n : ℕ} (hn : 2 ≤ n) (t : ℤ) (ht : t < 0) :
    LinearMap.ker (cechDiff (trivialBundle n) t 0) = ⊥ := by
  rw [eq_bot_iff]
  intro ω hω
  rw [Submodule.mem_bot]
  funext S a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  obtain ⟨i, hiS⟩ : ∃ i : Fin n, S = singletonSimplex i := by
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp S.2
    exact ⟨i, Subtype.ext hi⟩
  subst hiS
  apply Subtype.ext
  ext α
  change ((ω (singletonSimplex i) 0).1).coeff α = 0
  by_contra hne
  have hsupp : α ∈ (ω (singletonSimplex i) 0).1.coeff.support :=
    Finsupp.mem_support_iff.mpr hne
  have hdeg := ((ω (singletonSimplex i) 0).2 α hsupp).1
  have hconst : ∀ j : Fin n, (ω (singletonSimplex j) 0).1 = (ω (singletonSimplex i) 0).1 := by
    intro j
    by_cases hij : j = i
    · subst hij; rfl
    · let S2 : Simplex n 1 := ⟨{i, j}, Finset.card_pair (Ne.symm hij)⟩
      have h0 : (cechDiff (trivialBundle n) t 0 ω S2 0).1 = 0 := by
        rw [LinearMap.mem_ker.mp hω]; rfl
      rw [cechDiff_trivial_val] at h0
      have hpair : ∑ x ∈ S2.1.attach, altSign S2.1 x.1 • (ω (eraseSimplex S2 x.1 x.2) 0).1 =
          altSign S2.1 i • (ω (singletonSimplex j) 0).1 +
          altSign S2.1 j • (ω (singletonSimplex i) 0).1 := by
        have hi_mem : i ∈ S2.1 := Finset.mem_insert_self i {j}
        have hj_mem : j ∈ S2.1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_attach S2.1 ⟨i, hi_mem⟩)]
        have her_i : eraseSimplex S2 i hi_mem = singletonSimplex j := by
          apply Subtype.ext; change ({i, j} : Finset (Fin n)).erase i = {j}
          exact Finset.erase_insert (by simp [Ne.symm hij])
        rw [her_i]
        congr 1
        have hsing : S2.1.attach.erase ⟨i, hi_mem⟩ = {⟨j, hj_mem⟩} := by
          ext x; simp only [Finset.mem_erase, Finset.mem_attach, Finset.mem_singleton, and_true]
          constructor
          · intro hne_x
            have hx : x.1 = i ∨ x.1 = j := by
              have := x.2; simp only [S2, Finset.mem_insert, Finset.mem_singleton] at this; exact this
            rcases hx with h1 | h2
            · exact absurd (Subtype.ext h1) hne_x
            · exact Subtype.ext h2
          · rintro rfl; exact fun h => hij (congr_arg Subtype.val h)
        rw [hsing, Finset.sum_singleton]
        have her_j : eraseSimplex S2 j hj_mem = singletonSimplex i := by
          apply Subtype.ext; change ({i, j} : Finset (Fin n)).erase j = {i}
          rw [Finset.pair_comm]; exact Finset.erase_insert (by simp [hij])
        rw [her_j]
      rw [hpair] at h0
      have hsigns : altSign S2.1 j = -altSign S2.1 i := by
        simp only [altSign]
        rcases lt_or_gt_of_ne hij with hji | hij'
        · have hpj : posIn S2.1 j = 0 := by
            simp only [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx
            have hx' : x = i ∨ x = j := by simpa [S2] using hx
            rcases hx' with rfl | rfl
            · exact not_lt.mpr (le_of_lt hji)
            · exact lt_irrefl _
          have hpi : posIn S2.1 i = 1 := by
            simp only [posIn]
            have hfilt : S2.1.filter (· < i) = {j} := by
              ext x; simp only [S2, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hlt⟩
                · exact absurd hlt (lt_irrefl _)
                · rfl
              · rintro rfl; exact ⟨Or.inr rfl, hji⟩
            rw [hfilt, Finset.card_singleton]
          rw [hpj, hpi]; norm_num
        · have hpi : posIn S2.1 i = 0 := by
            simp only [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x hx
            have hx' : x = i ∨ x = j := by simpa [S2] using hx
            rcases hx' with rfl | rfl
            · exact lt_irrefl _
            · exact not_lt.mpr (le_of_lt hij')
          have hpj : posIn S2.1 j = 1 := by
            simp only [posIn]
            have hfilt : S2.1.filter (· < j) = {i} := by
              ext x; simp only [S2, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hlt⟩
                · rfl
                · exact absurd hlt (lt_irrefl _)
              · rintro rfl; exact ⟨Or.inl rfl, hij'⟩
            rw [hfilt, Finset.card_singleton]
          rw [hpi, hpj]; norm_num
      rw [hsigns, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h0
      have hsign_ne : altSign S2.1 i ≠ 0 := by
        simp only [altSign]; exact pow_ne_zero _ (by norm_num)
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hsign_ne)
  have hall_nn : ∀ k : Fin n, 0 ≤ α k := by
    intro k
    have hex : ∃ j : Fin n, j ≠ k := by
      by_cases hk : k.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congr_arg Fin.val h; simp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congr_arg Fin.val h; simp at this; omega⟩
    obtain ⟨j, hjk⟩ := hex
    have hsupp_j : α ∈ (ω (singletonSimplex j) 0).1.coeff.support := by
      rw [hconst j]; exact hsupp
    exact ((ω (singletonSimplex j) 0).2 α hsupp_j).2 k (by simpa [singletonSimplex] using Ne.symm hjk)
  have hdeg_nn : 0 ≤ laurentDeg α := Finset.sum_nonneg fun k _ => hall_nn k
  omega

/-- Global sections of `O_{ℙ^{n-1}}(k)` (`k : ℕ`, `n ≥ 2`) are isomorphic to `(MonoIdx n k → ℂ)`. -/
def cechH0TrivialEquiv {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    CechH0 (trivialBundle n) (k : ℤ) ≃ₗ[ℂ] (MonoIdx n k → ℂ) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let toF : CechH0 (trivialBundle n) (k : ℤ) →ₗ[ℂ] (MonoIdx n k → ℂ) :=
    { toFun := fun ω m => ((ω.1 (singletonSimplex i₀) 0).1).coeff (monoIdxToLaurentExp m)
      map_add' := fun ω₁ ω₂ => by funext m; simp [AddMonoidAlgebra.coeff_add]
      map_smul' := fun c ω => by funext m; simp [AddMonoidAlgebra.coeff_smul] }
  let invF : (MonoIdx n k → ℂ) →ₗ[ℂ] CechH0 (trivialBundle n) (k : ℤ) :=
    { toFun := fun c =>
        let p : LaurentPoly n := ∑ m : MonoIdx n k, AddMonoidAlgebra.single (monoIdxToLaurentExp m) (c m)
        ⟨fun S _ => ⟨p, by
          intro α hα
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hα
          obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hm
          split_ifs at hm with heq
          · subst heq
            exact ⟨laurentDeg_monoIdxToLaurentExp m, fun j _ => Int.natCast_nonneg _⟩
          · exact absurd rfl hm⟩, by
          change _ ∈ LinearMap.ker (cechDiff (trivialBundle n) (k : ℤ) 0)
          rw [LinearMap.mem_ker]
          funext S a
          obtain rfl : a = 0 := Subsingleton.elim a 0
          apply Subtype.ext
          rw [cechDiff_trivial_val]
          change ∑ x ∈ S.1.attach, altSign S.1 x.1 • p = 0
          obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp S.2
          have hu : u ∈ S.1 := hS ▸ Finset.mem_insert_self u {v}
          have hv : v ∈ S.1 := hS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          rw [← Finset.add_sum_erase _ _ (Finset.mem_attach S.1 ⟨u, hu⟩)]
          have hsing : S.1.attach.erase ⟨u, hu⟩ = {⟨v, hv⟩} := by
            ext x; simp only [Finset.mem_erase, Finset.mem_attach, Finset.mem_singleton, and_true]
            constructor
            · intro hne
              have hx : x.1 = u ∨ x.1 = v := by
                have hx' : x.1 ∈ ({u, v} : Finset (Fin n)) := hS ▸ x.2
                simpa using hx'
              rcases hx with h1 | h2
              · exact absurd (Subtype.ext h1) hne
              · exact Subtype.ext h2
            · rintro rfl; exact fun h => huv (congr_arg Subtype.val h).symm
          rw [hsing, Finset.sum_singleton, ← add_smul]
          have hsign_sum : altSign S.1 u + altSign S.1 v = 0 := by
            simp only [altSign]
            rcases lt_or_gt_of_ne huv with hlt | hgt
            · have hpu : posIn S.1 u = 0 := by
                simp only [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro x hx; rw [hS] at hx
                rcases (by simpa using hx : x = u ∨ x = v) with rfl | rfl
                · exact lt_irrefl _
                · exact not_lt.mpr (le_of_lt hlt)
              have hpv : posIn S.1 v = 1 := by
                simp only [posIn]
                have hf : S.1.filter (· < v) = {u} := by
                  ext x; rw [hS]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, h⟩
                    · rfl
                    · exact absurd h (lt_irrefl _)
                  · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
                rw [hf, Finset.card_singleton]
              rw [hpu, hpv]; norm_num
            · have hpv : posIn S.1 v = 0 := by
                simp only [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro x hx; rw [hS] at hx
                rcases (by simpa using hx : x = u ∨ x = v) with rfl | rfl
                · exact not_lt.mpr (le_of_lt hgt)
                · exact lt_irrefl _
              have hpu : posIn S.1 u = 1 := by
                simp only [posIn]
                have hf : S.1.filter (· < u) = {v} := by
                  ext x; rw [hS]; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl, h⟩
                    · exact absurd h (lt_irrefl _)
                    · rfl
                  · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
                rw [hf, Finset.card_singleton]
              rw [hpu, hpv]; norm_num
          rw [hsign_sum, zero_smul]⟩
      map_add' := fun c₁ c₂ => by
        apply Subtype.ext; funext S a; obtain rfl : a = 0 := Subsingleton.elim a 0; apply Subtype.ext
        change ∑ m : MonoIdx n k, AddMonoidAlgebra.single (monoIdxToLaurentExp m) (c₁ m + c₂ m) =
          (∑ m : MonoIdx n k, AddMonoidAlgebra.single (monoIdxToLaurentExp m) (c₁ m)) +
          (∑ m : MonoIdx n k, AddMonoidAlgebra.single (monoIdxToLaurentExp m) (c₂ m))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => AddMonoidAlgebra.single_add _ _ _
      map_smul' := fun r c => by
        apply Subtype.ext; funext S a; obtain rfl : a = 0 := Subsingleton.elim a 0; apply Subtype.ext
        change ∑ m : MonoIdx n k, AddMonoidAlgebra.single (monoIdxToLaurentExp m) (r * c m) =
          r • ∑ m : MonoIdx n k, AddMonoidAlgebra.single (monoIdxToLaurentExp m) (c m)
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m _ => by
          rw [← smul_eq_mul, ← AddMonoidAlgebra.smul_single] }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply LinearMap.ext; intro c; funext m
    change (∑ m' : MonoIdx n k, AddMonoidAlgebra.single (monoIdxToLaurentExp m') (c m')).coeff
        (monoIdxToLaurentExp m) = c m
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro m' _ hne
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      exact fun h => hne (monoIdxToLaurentExp_injective h)
    · intro h; exact absurd (Finset.mem_univ m) h
  · apply LinearMap.ext; intro ω
    have hconst : ∀ j : Fin n, (ω.1 (singletonSimplex j) 0).1 = (ω.1 (singletonSimplex i₀) 0).1 := by
      intro j
      by_cases hij : j = i₀
      · subst hij; rfl
      · let S2 : Simplex n 1 := ⟨{i₀, j}, Finset.card_pair (Ne.symm hij)⟩
        have h0 : (cechDiff (trivialBundle n) (k : ℤ) 0 ω.1 S2 0).1 = 0 := by
          rw [LinearMap.mem_ker.mp ω.2]; rfl
        rw [cechDiff_trivial_val] at h0
        have hi_mem : i₀ ∈ S2.1 := Finset.mem_insert_self i₀ {j}
        have hj_mem : j ∈ S2.1 := Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_attach S2.1 ⟨i₀, hi_mem⟩)] at h0
        have her_i : eraseSimplex S2 i₀ hi_mem = singletonSimplex j := by
          apply Subtype.ext; change ({i₀, j} : Finset (Fin n)).erase i₀ = {j}
          exact Finset.erase_insert (by simp [Ne.symm hij])
        rw [her_i] at h0
        have hsing : S2.1.attach.erase ⟨i₀, hi_mem⟩ = {⟨j, hj_mem⟩} := by
          ext x; simp only [Finset.mem_erase, Finset.mem_attach, Finset.mem_singleton, and_true]
          constructor
          · intro hne_x
            have hx : x.1 = i₀ ∨ x.1 = j := by
              have := x.2; simp only [S2, Finset.mem_insert, Finset.mem_singleton] at this; exact this
            rcases hx with h1 | h2
            · exact absurd (Subtype.ext h1) hne_x
            · exact Subtype.ext h2
          · rintro rfl; exact fun h => hij (congr_arg Subtype.val h)
        rw [hsing, Finset.sum_singleton] at h0
        have her_j : eraseSimplex S2 j hj_mem = singletonSimplex i₀ := by
          apply Subtype.ext; change ({i₀, j} : Finset (Fin n)).erase j = {i₀}
          rw [Finset.pair_comm]; exact Finset.erase_insert (by simp [hij])
        rw [her_j] at h0
        have hlt : i₀ < j := by
          have : j.1 ≠ 0 := fun h => hij (Fin.ext h)
          change 0 < j.1; omega
        have hpi : posIn S2.1 i₀ = 0 := by
          simp only [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx
          rcases (by simpa [S2] using hx : x = i₀ ∨ x = j) with rfl | rfl
          · exact lt_irrefl _
          · exact not_lt.mpr (le_of_lt hlt)
        have hpj : posIn S2.1 j = 1 := by
          simp only [posIn]
          have hf : S2.1.filter (· < j) = {i₀} := by
            ext x; simp only [S2, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · rfl
              · exact absurd h (lt_irrefl _)
            · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
          rw [hf, Finset.card_singleton]
        simp only [altSign, hpi, hpj, pow_zero, pow_one, one_smul, neg_one_smul] at h0
        exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    apply Subtype.ext; funext S a; obtain rfl : a = 0 := Subsingleton.elim a 0; apply Subtype.ext
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, S = singletonSimplex j := by
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp S.2
      exact ⟨j, Subtype.ext hj⟩
    change ∑ m : MonoIdx n k, AddMonoidAlgebra.single (monoIdxToLaurentExp m)
        (((ω.1 (singletonSimplex i₀) 0).1).coeff (monoIdxToLaurentExp m)) =
      (ω.1 (singletonSimplex j) 0).1
    rw [hconst j]
    ext α
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hsupp : α ∈ (ω.1 (singletonSimplex i₀) 0).1.coeff.support
    · have hnn : ∀ r : Fin n, 0 ≤ α r := by
        intro r
        have hex : ∃ u : Fin n, u ≠ r := by
          by_cases hr : r.1 = 0
          · exact ⟨⟨1, by omega⟩, fun h => by have := congr_arg Fin.val h; simp at this; omega⟩
          · exact ⟨⟨0, by omega⟩, fun h => by have := congr_arg Fin.val h; simp at this; omega⟩
        obtain ⟨u, hur⟩ := hex
        have hsupp_u : α ∈ (ω.1 (singletonSimplex u) 0).1.coeff.support := by
          rw [hconst u]; exact hsupp
        exact ((ω.1 (singletonSimplex u) 0).2 α hsupp_u).2 r (by simpa [singletonSimplex] using Ne.symm hur)
      have hdeg := ((ω.1 (singletonSimplex i₀) 0).2 α hsupp).1
      let m0 : MonoIdx n k :=
        ⟨fun r => (α r).toNat, by
          have hsumZ : ((∑ r : Fin n, (α r).toNat : ℕ) : ℤ) = (k : ℤ) := by
            rw [Nat.cast_sum]
            calc ∑ r : Fin n, ((α r).toNat : ℤ) = ∑ r : Fin n, α r :=
                  Finset.sum_congr rfl fun r _ => Int.toNat_of_nonneg (hnn r)
              _ = laurentDeg α := rfl
              _ = k := hdeg
          exact_mod_cast hsumZ⟩
      have hm0 : monoIdxToLaurentExp m0 = α := by
        funext r
        change ((α r).toNat : ℤ) = α r
        exact Int.toNat_of_nonneg (hnn r)
      rw [Finset.sum_eq_single m0]
      · rw [hm0, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro m' _ hne
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
        intro heq
        exact hne (monoIdxToLaurentExp_injective (heq.trans hm0.symm))
      · intro h; exact absurd (Finset.mem_univ m0) h
    · rw [Finsupp.notMem_support_iff.mp hsupp]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with heq
      · subst heq; exact Finsupp.notMem_support_iff.mp hsupp
      · rfl

lemma finDim_cechH0_trivial {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    FiniteDimensional ℂ (CechH0 (trivialBundle n) (k : ℤ)) :=
  (cechH0TrivialEquiv hn k).symm.finiteDimensional

lemma finrank_cechH0_trivial {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    Module.finrank ℂ (CechH0 (trivialBundle n) (k : ℤ)) = Fintype.card (MonoIdx n k) := by
  rw [(cechH0TrivialEquiv hn k).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- The unique top simplex `Finset.univ : Simplex n ((n - 2) + 1)` when `n ≥ 2`. -/
def topSimplex (n : ℕ) (hn : 2 ≤ n) : Simplex n ((n - 2) + 1) :=
  ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega⟩

lemma eq_topSimplex {n : ℕ} (hn : 2 ≤ n) (S : Simplex n ((n - 2) + 1)) :
    S = topSimplex n hn := by
  apply Subtype.ext
  exact Finset.eq_univ_of_card S.1 (by rw [S.2, Fintype.card_fin]; omega)

/-- Strictly negative Laurent exponents of degree `t`: the monomial basis of `H^{n-1}(O(t))`. -/
abbrev NegMonoIdx (n : ℕ) (t : ℤ) :=
  { α : LaurentExp n // laurentDeg α = t ∧ ∀ j : Fin n, α j ≤ -1 }

/-- Bijection between `NegMonoIdx n t` and `MonoIdx n (-t - n).toNat` when `t ≤ -n`. -/
def negMonoIdxEquivMonoIdx {n : ℕ} {t : ℤ} (ht : t ≤ -(n : ℤ)) :
    NegMonoIdx n t ≃ MonoIdx n (-t - (n : ℤ)).toNat where
  toFun α :=
    ⟨fun j => (-1 - α.1 j).toNat, by
      have hsumZ : ((∑ j : Fin n, (-1 - α.1 j).toNat : ℕ) : ℤ) = -t - (n : ℤ) := by
        rw [Nat.cast_sum]
        calc ∑ j : Fin n, ((-1 - α.1 j).toNat : ℤ)
            = ∑ j : Fin n, (-1 - α.1 j) :=
              Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (by have := α.2.2 j; omega)
          _ = ∑ _j : Fin n, (-1 : ℤ) - ∑ j : Fin n, α.1 j := by rw [Finset.sum_sub_distrib]
          _ = -(n : ℤ) - t := by simp [← α.2.1, laurentDeg]
          _ = -t - (n : ℤ) := by ring
      have hnn : 0 ≤ -t - (n : ℤ) := by omega
      have : ((∑ j : Fin n, (-1 - α.1 j).toNat : ℕ) : ℤ) = ((-t - (n : ℤ)).toNat : ℤ) := by
        rw [hsumZ, Int.toNat_of_nonneg hnn]
      exact_mod_cast this⟩
  invFun m :=
    ⟨fun j => -1 - (m.1 j : ℤ), by
      refine ⟨?_, fun j => by dsimp only; omega⟩
      unfold laurentDeg
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_one]
      have hsumZ : (∑ j : Fin n, (m.1 j : ℤ)) = -t - (n : ℤ) := by
        rw [← Nat.cast_sum, m.2, Int.toNat_of_nonneg (by omega)]
      linarith⟩
  left_inv α := by
    apply Subtype.ext; funext j
    have hj := α.2.2 j
    change -1 - ((-1 - α.1 j).toNat : ℤ) = α.1 j
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  right_inv m := by
    apply Subtype.ext; funext j
    change (-1 - (-1 - (m.1 j : ℤ))).toNat = m.1 j
    have : (-1 - (-1 - (m.1 j : ℤ))) = (m.1 j : ℤ) := by ring
    rw [this]; simp

/-- Linear projection from top cochains `C^{n-1}(O(t))` to `(NegMonoIdx n t → ℂ)`. -/
def topNegProj (n : ℕ) (hn : 2 ≤ n) (t : ℤ) :
    CechCochain (trivialBundle n) t ((n - 2) + 1) →ₗ[ℂ] (NegMonoIdx n t → ℂ) where
  toFun ω α := ((ω (topSimplex n hn) 0).1).coeff α.1
  map_add' ω₁ ω₂ := by funext α; simp [AddMonoidAlgebra.coeff_add]
  map_smul' c ω := by funext α; simp [AddMonoidAlgebra.coeff_smul]

lemma ker_topNegProj_eq_range {n : ℕ} (hn : 2 ≤ n) (t : ℤ) :
    LinearMap.ker (topNegProj n hn t) = LinearMap.range (cechDiff (trivialBundle n) t (n - 2)) := by
  apply le_antisymm
  · intro ω hω
    refine cech_exact_trivial_of_exists_nonneg t (n - 2) ω
      (cechDiff_top_eq_zero (trivialBundle n) t ω hn) fun S α hα => ?_
    rw [eq_topSimplex hn S] at hα
    by_contra hall
    push Not at hall
    have hneg : ∀ j : Fin n, α j ≤ -1 := fun j => by have := hall j; omega
    have hdeg := ((ω (topSimplex n hn) 0).2 α hα).1
    have h0 := congr_fun (LinearMap.mem_ker.mp hω) ⟨α, hdeg, hneg⟩
    exact (Finsupp.mem_support_iff.mp hα) h0
  · rintro _ ⟨η, rfl⟩
    rw [LinearMap.mem_ker]
    funext α
    change ((cechDiff (trivialBundle n) t (n - 2) η (topSimplex n hn) 0).1).coeff α.1 = 0
    rw [cechDiff_trivial_coeff]
    refine Finset.sum_eq_zero fun x _ => ?_
    have hnot : x.1 ∉ (eraseSimplex (topSimplex n hn) x.1 x.2).1 := Finset.notMem_erase _ _
    have h0 : ((η (eraseSimplex (topSimplex n hn) x.1 x.2) 0).1).coeff α.1 = 0 := by
      by_contra hne
      have hnn := ((η (eraseSimplex (topSimplex n hn) x.1 x.2) 0).2 α.1
        (Finsupp.mem_support_iff.mpr hne)).2 x.1 hnot
      have hneg := α.2.2 x.1
      omega
    rw [h0, mul_zero]

lemma surjective_topNegProj {n : ℕ} (hn : 2 ≤ n) (t : ℤ) (ht : t ≤ -(n : ℤ)) :
    Function.Surjective (topNegProj n hn t) := by
  let _instF : Fintype (NegMonoIdx n t) := Fintype.ofEquiv _ (negMonoIdxEquivMonoIdx ht).symm
  intro c
  let p : LaurentPoly n := ∑ α : NegMonoIdx n t, AddMonoidAlgebra.single α.1 (c α)
  let ω : CechCochain (trivialBundle n) t ((n - 2) + 1) := fun S _ =>
    ⟨p, by
      intro β hβ
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hβ
      obtain ⟨α, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
      split_ifs at hne with heq
      · subst heq
        refine ⟨α.2.1, fun j hj => ?_⟩
        exfalso
        rw [eq_topSimplex hn S] at hj
        exact hj (Finset.mem_univ j)
      · exact absurd rfl hne⟩
  refine ⟨ω, ?_⟩
  funext α
  change (∑ β : NegMonoIdx n t, AddMonoidAlgebra.single β.1 (c β)).coeff α.1 = c α
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  · intro β _ hne
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    exact fun h => hne (Subtype.ext h)
  · intro h; exact absurd (Finset.mem_univ α) h

/-- Canonical isomorphism `H^{n-1}(ℙ^{n-1}, O(t)) ≃ (NegMonoIdx n t → ℂ)` for `t ≤ -n`. -/
def cechTopHTrivialEquiv {n : ℕ} (hn : 2 ≤ n) (t : ℤ) (ht : t ≤ -(n : ℤ)) :
    CechTopH (trivialBundle n) t ≃ₗ[ℂ] (NegMonoIdx n t → ℂ) :=
  (Submodule.quotEquivOfEq _ _ (ker_topNegProj_eq_range hn t).symm).trans
    ((topNegProj n hn t).quotKerEquivOfSurjective (surjective_topNegProj hn t ht))

lemma finDim_cechTopH_trivial {n : ℕ} (hn : 2 ≤ n) (t : ℤ) (ht : t ≤ -(n : ℤ)) :
    FiniteDimensional ℂ (CechTopH (trivialBundle n) t) := by
  let _instF : Fintype (NegMonoIdx n t) := Fintype.ofEquiv _ (negMonoIdxEquivMonoIdx ht).symm
  exact (cechTopHTrivialEquiv hn t ht).symm.finiteDimensional

lemma finrank_cechTopH_trivial {n : ℕ} (hn : 2 ≤ n) (t : ℤ) (ht : t ≤ -(n : ℤ)) :
    Module.finrank ℂ (CechTopH (trivialBundle n) t) = Fintype.card (MonoIdx n (-t - (n : ℤ)).toNat) := by
  let _instF : Fintype (NegMonoIdx n t) := Fintype.ofEquiv _ (negMonoIdxEquivMonoIdx ht).symm
  rw [(cechTopHTrivialEquiv hn t ht).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_congr (negMonoIdxEquivMonoIdx ht)]

/-! ## 2. Unconditional Veronese Ulrich bundle for `n = 2` and all `d ≥ 2` -/

/-- Exact count of binary monomials of degree `k`: `|MonoIdx 2 k| = k + 1`. -/
lemma card_monoIdx_two (k : ℕ) : Fintype.card (MonoIdx 2 k) = k + 1 := by
  let e : MonoIdx 2 k ≃ Fin (k + 1) :=
    { toFun := fun m => ⟨m.1 0, by
        have hsum := m.2
        rw [Fin.sum_univ_two] at hsum
        omega⟩
      invFun := fun i =>
        ⟨![i.1, k - i.1], by
          rw [Fin.sum_univ_two]
          change i.1 + (k - i.1) = k
          omega⟩
      left_inv := fun m => by
        apply Subtype.ext; funext j
        have hsum := m.2
        rw [Fin.sum_univ_two] at hsum
        fin_cases j
        · rfl
        · change k - m.1 0 = m.1 1; omega
      right_inv := fun i => Fin.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- **Unconditional Veronese Ulrich bundle for `n = 2` and every `d ≥ 2`**:
`E = O_{ℙ^1}` (`rank = 1`), `F = O_{ℙ^1}(d - 1)`. -/
def veroneseUlrichBundle_n_two (d : ℕ) (hd : 2 ≤ d) : VeroneseUlrichBundle 2 d where
  rank := 1
  rank_pos := le_rfl
  E := trivialBundle 2
  globallyGenerated := fun i z hz w => by
    let c : ℂ := w 0
    let s : CechH0 (trivialBundle 2) 0 :=
      (cechH0TrivialEquiv (by omega) 0).symm (fun _ => c)
    refine ⟨s, fun a => ?_⟩
    obtain rfl : a = 0 := Subsingleton.elim a 0
    have hval : (s.1 (singletonSimplex i) 0).1 = AddMonoidAlgebra.single (0 : LaurentExp 2) c := by
      change ∑ m : MonoIdx 2 0, AddMonoidAlgebra.single (monoIdxToLaurentExp m) c = _
      let m0 : MonoIdx 2 0 := ⟨fun _ => 0, by simp⟩
      have huniv : (Finset.univ : Finset (MonoIdx 2 0)) = {m0} := by
        ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Subtype.ext; funext j
        have hsum := m.2
        rw [Fin.sum_univ_two] at hsum
        fin_cases j
        · show m.1 0 = 0; omega
        · show m.1 1 = 0; omega
      rw [huniv, Finset.sum_singleton]
      have h0 : monoIdxToLaurentExp m0 = 0 := by funext j; rfl
      rw [h0]
    have hdehom : dehomogLaurent i 0 (s.1 (singletonSimplex i) 0) = algebraMap ℂ (ChartRing 2 {i}) c := by
      apply Subtype.ext
      change (s.1 (singletonSimplex i) 0).1 * laurentXPow i 0 = AddMonoidAlgebra.single 0 c
      rw [hval, laurentXPow_zero, mul_one]
    rw [hdehom, AlgHom.commutes]
    rfl
  finDim_H0 := finDim_cechH0_trivial (by omega) (d - 1)
  finrank_H0 := by
    rw [twistDeg_zero, finrank_cechH0_trivial (by omega) (d - 1), card_monoIdx_two]
    simp only [Nat.reduceSub, pow_one, one_mul]
    omega
  acyclic_mid_H0 := fun j hj1 hj2 => by
    have hj : j = 1 := by omega
    subst hj
    rw [twistDeg_one (by omega)]
    exact cechH0_trivial_eq_bot_of_neg (by omega) (-1) (by omega)
  acyclic_mid := fun j q hj1 hj2 hq => by
    have hj : j = 1 := by omega
    have hq0 : q = 0 := by omega
    subst hj; subst hq0
    rw [twistDeg_one (by omega)]
    exact cech_exact_trivial_top_of_gt (n := 2) (by omega) (-1) (by omega)
  acyclic_top_low_H0 := by
    have ht : twistDeg d 2 < 0 := by simp only [twistDeg]; omega
    exact cechH0_trivial_eq_bot_of_neg (by omega) _ ht
  acyclic_top_low := fun q hq => by omega
  finDim_Hm := by
    have ht : twistDeg d 2 ≤ -((2 : ℕ) : ℤ) := by simp only [twistDeg]; omega
    exact finDim_cechTopH_trivial (by omega) _ ht
  finrank_Hm := by
    have ht : twistDeg d 2 ≤ -((2 : ℕ) : ℤ) := by simp only [twistDeg]; omega
    rw [finrank_cechTopH_trivial (by omega) _ ht, card_monoIdx_two]
    have hval : (-twistDeg d 2 - ((2 : ℕ) : ℤ)).toNat = d - 1 := by
      simp only [twistDeg]; omega
    rw [hval]
    simp only [Nat.reduceSub, pow_one, one_mul]
    omega

/-! ## 3. The Euler quotient bundle `Q` on `ℙ^m` and unconditional `VeroneseUlrichBundle 3 2` -/

/-- Euler quotient projection `π_i : O^{m+1} → Q|_{D_+(x_i)}`,
`(π_i u)_a = u_{i.succAbove a} - (x_{i.succAbove a} / x_i) u_i`. -/
def eulerProj (m : ℕ) (i : Fin (m + 1)) (u : Fin (m + 1) → LaurentPoly (m + 1)) (a : Fin m) :
    LaurentPoly (m + 1) :=
  u (i.succAbove a) - laurentX (i.succAbove a) * laurentXPow i (-1) * u i

/-- Local splitting `s_j : Q|_{D_+(x_j)} → O^{m+1}` placing `v_b` in slot `j.succAbove b`
and `0` in slot `j`. -/
def eulerSect (m : ℕ) (j : Fin (m + 1)) (v : Fin m → LaurentPoly (m + 1)) (k : Fin (m + 1)) :
    LaurentPoly (m + 1) :=
  ∑ b : Fin m, if j.succAbove b = k then v b else 0

lemma eulerSect_self (m : ℕ) (j : Fin (m + 1)) (v : Fin m → LaurentPoly (m + 1)) :
    eulerSect m j v j = 0 := by
  unfold eulerSect
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [ite_eq_right (Fin.succAbove_ne j b)]

lemma eulerSect_succAbove (m : ℕ) (j : Fin (m + 1)) (v : Fin m → LaurentPoly (m + 1)) (a : Fin m) :
    eulerSect m j v (j.succAbove a) = v a := by
  unfold eulerSect
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl]
  · intro b _ hba
    rw [ite_eq_right (fun h => hba (Fin.succAbove_right_injective h))]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma eulerProj_eulerSect_self (m : ℕ) (j : Fin (m + 1)) (v : Fin m → LaurentPoly (m + 1)) :
    eulerProj m j (eulerSect m j v) = v := by
  funext a
  simp [eulerProj, eulerSect_succAbove, eulerSect_self]

lemma laurentXPow_neg_one_mul_laurentX {n : ℕ} (i : Fin n) :
    laurentXPow i (-1) * laurentX i = 1 := by
  have h1 : laurentX i = laurentXPow i 1 := by simp [laurentX, laurentXPow]
  rw [h1, laurentXPow_add]
  simp [laurentXPow_zero]

lemma eulerProj_eulerIncl (m : ℕ) (i : Fin (m + 1)) (f : LaurentPoly (m + 1)) :
    eulerProj m i (fun k => laurentX k * f) = 0 := by
  funext a
  unfold eulerProj
  calc laurentX (i.succAbove a) * f -
        laurentX (i.succAbove a) * laurentXPow i (-1) * (laurentX i * f)
      = laurentX (i.succAbove a) * f -
        laurentX (i.succAbove a) * (laurentXPow i (-1) * laurentX i) * f := by ring
    _ = laurentX (i.succAbove a) * f - laurentX (i.succAbove a) * 1 * f := by
        rw [laurentXPow_neg_one_mul_laurentX]
    _ = 0 := by ring

lemma sub_eulerSect_eulerProj (m : ℕ) (j : Fin (m + 1))
    (u : Fin (m + 1) → LaurentPoly (m + 1)) (k : Fin (m + 1)) :
    u k - eulerSect m j (eulerProj m j u) k = laurentX k * (laurentXPow j (-1) * u j) := by
  by_cases hkj : k = j
  · subst hkj
    rw [eulerSect_self, sub_zero]
    calc u k = 1 * u k := (one_mul _).symm
      _ = (laurentXPow k (-1) * laurentX k) * u k := by rw [laurentXPow_neg_one_mul_laurentX]
      _ = laurentX k * (laurentXPow k (-1) * u k) := by ring
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hkj
    rw [eulerSect_succAbove]
    unfold eulerProj
    ring

lemma eulerProj_add (m : ℕ) (i : Fin (m + 1)) (u₁ u₂ : Fin (m + 1) → LaurentPoly (m + 1)) :
    eulerProj m i (fun k => u₁ k + u₂ k) = fun a => eulerProj m i u₁ a + eulerProj m i u₂ a := by
  funext a; unfold eulerProj; ring

lemma eulerProj_sub (m : ℕ) (i : Fin (m + 1)) (u₁ u₂ : Fin (m + 1) → LaurentPoly (m + 1)) :
    eulerProj m i (fun k => u₁ k - u₂ k) = fun a => eulerProj m i u₁ a - eulerProj m i u₂ a := by
  funext a; unfold eulerProj; ring

/-- Master cocycle identity for the Euler quotient bundle `Q` on `ℙ^m`. -/
lemma eulerProj_eulerSect_eulerProj (m : ℕ) (i j : Fin (m + 1))
    (u : Fin (m + 1) → LaurentPoly (m + 1)) :
    eulerProj m i (eulerSect m j (eulerProj m j u)) = eulerProj m i u := by
  funext a
  have hdiff : eulerProj m i (fun k => u k - eulerSect m j (eulerProj m j u) k) a = 0 := by
    have hfun : (fun k => u k - eulerSect m j (eulerProj m j u) k) =
        fun k => laurentX k * (laurentXPow j (-1) * u j) :=
      funext (sub_eulerSect_eulerProj m j u)
    rw [hfun]
    exact congr_fun (eulerProj_eulerIncl m i _) a
  rw [eulerProj_sub] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

lemma laurentX_mul_laurentXPow_neg_one_mem_chartRing {n : ℕ} (k i : Fin n) :
    laurentX k * laurentXPow i (-1) ∈ ChartRing n {i} := by
  intro α hα
  rw [laurentX, laurentXPow, AddMonoidAlgebra.single_mul_single, mul_one,
    AddMonoidAlgebra.coeff_single] at hα
  have heq : α = stdExp k + (-1 : ℤ) • stdExp i :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset hα)
  subst heq
  refine ⟨by rw [laurentDeg_add, laurentDeg_stdExp, laurentDeg_zsmul, laurentDeg_stdExp]; ring,
    fun j hj => ?_⟩
  have hji : j ≠ i := by simpa using hj
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdExp, Pi.single_eq_of_ne hji,
    mul_zero, add_zero, Pi.single_apply]
  split_ifs <;> norm_num

lemma laurentX_mul_laurentDeg {n : ℕ} {t : ℤ} {S : Finset (Fin n)} (k : Fin n) {p : LaurentPoly n}
    (hp : p ∈ LaurentDeg n (t - 1) S) : laurentX k * p ∈ LaurentDeg n t S := by
  intro α hα
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset (laurentX k) p hα)
  rw [laurentX, AddMonoidAlgebra.coeff_single] at hu
  have hu_eq : u = stdExp k := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst hu_eq
  have hv' := hp v hv
  refine ⟨by rw [laurentDeg_add, laurentDeg_stdExp, hv'.1]; ring, fun j hj => ?_⟩
  simp only [Pi.add_apply, stdExp, Pi.single_apply]
  have := hv'.2 j hj
  split_ifs <;> omega

lemma laurentXPow_neg_one_mul_laurentDeg {n : ℕ} {t : ℤ} {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) {p : LaurentPoly n} (hp : p ∈ LaurentDeg n t S) :
    laurentXPow i (-1) * p ∈ LaurentDeg n (t - 1) S := by
  intro α hα
  obtain ⟨u, hu, v, hv, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset (laurentXPow i (-1)) p hα)
  rw [laurentXPow, AddMonoidAlgebra.coeff_single] at hu
  have hu_eq : u = (-1 : ℤ) • stdExp i := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst hu_eq
  have hv' := hp v hv
  refine ⟨by rw [laurentDeg_add, laurentDeg_zsmul, laurentDeg_stdExp, hv'.1]; ring, fun j hj => ?_⟩
  have hji : j ≠ i := fun h => hj (h ▸ hi)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdExp, Pi.single_eq_of_ne hji,
    mul_zero, zero_add]
  exact hv'.2 j hj

/-- Linearity of `eulerProj` in `eulerSect` matrix expansion. -/
lemma eulerProj_eulerSect_eq_sum (m : ℕ) (i j : Fin (m + 1)) (v : Fin m → LaurentPoly (m + 1))
    (a : Fin m) :
    eulerProj m i (eulerSect m j v) a =
      ∑ b : Fin m, eulerProj m i (eulerSect m j (Pi.single b 1)) a * v b := by
  unfold eulerProj eulerSect
  simp_rw [Pi.single_apply]
  have h1 : ∀ k : Fin (m + 1),
      (∑ b : Fin m, if j.succAbove b = k then v b else 0) =
      ∑ b : Fin m, (∑ c : Fin m, if j.succAbove c = k then (if c = b then (1 : LaurentPoly (m + 1)) else 0) else 0) * v b := by
    intro k
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hcb; simp [hcb]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [h1 (i.succAbove a), h1 i, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- The tautological rank-`m` Euler quotient bundle `Q` on `ℙ^m`. -/
def quotientBundle (m : ℕ) : StandardBundle (m + 1) m where
  g i j := Matrix.of fun a b =>
    ⟨eulerProj m i (eulerSect m j (Pi.single b 1)) a, by
      unfold eulerProj eulerSect
      have hterm : ∀ k : Fin (m + 1),
          (∑ c : Fin m, if j.succAbove c = k then (Pi.single b (1 : LaurentPoly (m + 1))) c else 0) ∈
            ChartRing (m + 1) {i, j} := by
        intro k
        refine (ChartRing (m + 1) {i, j}).sum_mem fun c _ => ?_
        split_ifs
        · by_cases hcb : c = b
          · subst hcb; simp [(ChartRing (m + 1) {i, j}).one_mem]
          · simp [Pi.single_eq_of_ne hcb]
        · exact (ChartRing (m + 1) {i, j}).zero_mem
      have hratio : laurentX (i.succAbove a) * laurentXPow i (-1) ∈ ChartRing (m + 1) {i, j} :=
        chartRing_mono (by intro x hx; simp only [Finset.mem_singleton] at hx; simp [hx])
          (laurentX_mul_laurentXPow_neg_one_mem_chartRing (i.succAbove a) i)
      exact (ChartRing (m + 1) {i, j}).sub_mem (hterm _)
        ((ChartRing (m + 1) {i, j}).mul_mem hratio (hterm _))⟩
  g_self i := by
    apply Matrix.ext; intro a b
    apply Subtype.ext
    change eulerProj m i (eulerSect m i (Pi.single b 1)) a =
      (if a = b then (1 : ChartRing (m + 1) {i, i}) else 0).1
    rw [eulerProj_eulerSect_self, Pi.single_apply]
    split_ifs <;> rfl
  g_cocycle i j k := by
    apply Matrix.ext; intro a c
    change ∑ b : Fin m,
        eulerProj m i (eulerSect m j (Pi.single b 1)) a *
          eulerProj m j (eulerSect m k (Pi.single c 1)) b =
      eulerProj m i (eulerSect m k (Pi.single c 1)) a
    rw [← eulerProj_eulerSect_eq_sum m i j (eulerProj m j (eulerSect m k (Pi.single c 1))) a,
      eulerProj_eulerSect_eulerProj]

/-- First map in the Euler short exact sequence of Čech cochains:
`ι : C^q(O(t - 1)) → C^q(O(t))^{m+1}`, `ω ↦ (x_k · ω)_k`. -/
def eulerIncl (m : ℕ) (t : ℤ) (q : ℕ) :
    CechCochain (trivialBundle (m + 1)) (t - 1) q →ₗ[ℂ]
      (Fin (m + 1) → CechCochain (trivialBundle (m + 1)) t q) where
  toFun ω k S a := ⟨laurentX k * (ω S a).1, laurentX_mul_laurentDeg k (ω S a).2⟩
  map_add' ω₁ ω₂ := by
    funext k S a; apply Subtype.ext
    change laurentX k * ((ω₁ S a).1 + (ω₂ S a).1) = laurentX k * (ω₁ S a).1 + laurentX k * (ω₂ S a).1
    exact mul_add _ _ _
  map_smul' c ω := by
    funext k S a; apply Subtype.ext
    change laurentX k * (c • (ω S a).1) = c • (laurentX k * (ω S a).1)
    exact mul_smul_comm c _ _

/-- Second map in the Euler short exact sequence of Čech cochains:
`π : C^q(O(t))^{m+1} → C^q(Q(t))`. -/
def eulerQuo (m : ℕ) (t : ℤ) (q : ℕ) :
    (Fin (m + 1) → CechCochain (trivialBundle (m + 1)) t q) →ₗ[ℂ]
      CechCochain (quotientBundle m) t q where
  toFun u S a :=
    ⟨eulerProj m S.minIdx (fun k => (u k S 0).1) a, by
      unfold eulerProj
      have h1 := (u (S.minIdx.succAbove a) S 0).2
      have h2 := chartRing_mul_laurentDeg
        (chartRing_mono (Finset.singleton_subset_iff.mpr S.minIdx_mem)
          (laurentX_mul_laurentXPow_neg_one_mem_chartRing (S.minIdx.succAbove a) S.minIdx))
        (u S.minIdx S 0).2
      exact (LaurentDeg (m + 1) t S.1).sub_mem h1 h2⟩
  map_add' u₁ u₂ := by
    funext S a; apply Subtype.ext
    exact congr_fun (eulerProj_add m S.minIdx (fun k => (u₁ k S 0).1) (fun k => (u₂ k S 0).1)) a
  map_smul' c u := by
    funext S a; apply Subtype.ext
    change eulerProj m S.minIdx (fun k => c • (u k S 0).1) a =
      c • eulerProj m S.minIdx (fun k => (u k S 0).1) a
    unfold eulerProj
    rw [mul_smul_comm, smul_sub]

lemma eulerIncl_injective (m : ℕ) (t : ℤ) (q : ℕ) :
    Function.Injective (eulerIncl m t q) := by
  intro ω₁ ω₂ h
  funext S a; obtain rfl : a = 0 := Subsingleton.elim a 0; apply Subtype.ext
  have hk := congr_arg Subtype.val (congr_fun (congr_fun (congr_fun h S.minIdx) S) 0)
  change laurentX S.minIdx * (ω₁ S 0).1 = laurentX S.minIdx * (ω₂ S 0).1 at hk
  have hmul := congr_arg (laurentXPow S.minIdx (-1) * ·) hk
  simp only [← mul_assoc, laurentXPow_neg_one_mul_laurentX, one_mul] at hmul
  exact hmul

lemma eulerQuo_surjective (m : ℕ) (t : ℤ) (q : ℕ) :
    Function.Surjective (eulerQuo m t q) := by
  intro v
  let u : Fin (m + 1) → CechCochain (trivialBundle (m + 1)) t q := fun k S _ =>
    ⟨eulerSect m S.minIdx (fun b => (v S b).1) k, by
      unfold eulerSect
      refine (LaurentDeg (m + 1) t S.1).sum_mem fun b _ => ?_
      split_ifs
      · exact (v S b).2
      · exact (LaurentDeg (m + 1) t S.1).zero_mem⟩
  refine ⟨u, ?_⟩
  funext S a; apply Subtype.ext
  exact congr_fun (eulerProj_eulerSect_self m S.minIdx (fun b => (v S b).1)) a

lemma ker_eulerQuo_eq_range_eulerIncl (m : ℕ) (t : ℤ) (q : ℕ) :
    LinearMap.ker (eulerQuo m t q) = LinearMap.range (eulerIncl m t q) := by
  apply le_antisymm
  · intro u hu
    let ω : CechCochain (trivialBundle (m + 1)) (t - 1) q := fun S _ =>
      ⟨laurentXPow S.minIdx (-1) * (u S.minIdx S 0).1,
        laurentXPow_neg_one_mul_laurentDeg S.minIdx_mem (u S.minIdx S 0).2⟩
    refine ⟨ω, ?_⟩
    funext k S a; obtain rfl : a = 0 := Subsingleton.elim a 0; apply Subtype.ext
    have h0 : eulerProj m S.minIdx (fun r => (u r S 0).1) = 0 := by
      funext b
      exact congr_arg Subtype.val (congr_fun (congr_fun (LinearMap.mem_ker.mp hu) S) b)
    have hsub := sub_eulerSect_eulerProj m S.minIdx (fun r => (u r S 0).1) k
    rw [h0] at hsub
    have hsect0 : eulerSect m S.minIdx (0 : Fin m → LaurentPoly (m + 1)) k = 0 := by
      unfold eulerSect; simp
    rw [hsect0, sub_zero] at hsub
    exact hsub.symm
  · rintro _ ⟨ω, rfl⟩
    rw [LinearMap.mem_ker]
    funext S a; apply Subtype.ext
    exact congr_fun (eulerProj_eulerIncl m S.minIdx (ω S 0).1) a

lemma eulerIncl_comm_cechDiff (m : ℕ) (t : ℤ) (q : ℕ)
    (ω : CechCochain (trivialBundle (m + 1)) (t - 1) q) (k : Fin (m + 1)) :
    cechDiff (trivialBundle (m + 1)) t q (eulerIncl m t q ω k) =
      eulerIncl m t (q + 1) (cechDiff (trivialBundle (m + 1)) (t - 1) q ω) k := by
  funext S a; obtain rfl : a = 0 := Subsingleton.elim a 0; apply Subtype.ext
  rw [cechDiff_trivial_val]
  change ∑ x ∈ S.1.attach, altSign S.1 x.1 • (laurentX k * (ω (eraseSimplex S x.1 x.2) 0).1) =
    laurentX k * (cechDiff (trivialBundle (m + 1)) (t - 1) q ω S 0).1
  rw [cechDiff_trivial_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => (mul_smul_comm _ _ _).symm

lemma eulerQuo_comm_cechDiff (m : ℕ) (t : ℤ) (q : ℕ)
    (u : Fin (m + 1) → CechCochain (trivialBundle (m + 1)) t q) :
    cechDiff (quotientBundle m) t q (eulerQuo m t q u) =
      eulerQuo m t (q + 1) (fun k => cechDiff (trivialBundle (m + 1)) t q (u k)) := by
  funext S a; apply Subtype.ext
  rw [cechDiff_apply_val]
  have hterm : ∀ x ∈ S.1.attach,
      altSign S.1 x.1 •
        ∑ b : Fin m,
          (quotientBundle m).gMat S.minIdx (eraseSimplex S x.1 x.2).minIdx a b *
            (eulerQuo m t q u (eraseSimplex S x.1 x.2) b).1 =
      altSign S.1 x.1 •
        eulerProj m S.minIdx (fun k => (u k (eraseSimplex S x.1 x.2) 0).1) a := by
    intro x _
    congr 1
    change ∑ b : Fin m,
        eulerProj m S.minIdx (eulerSect m (eraseSimplex S x.1 x.2).minIdx (Pi.single b 1)) a *
          eulerProj m (eraseSimplex S x.1 x.2).minIdx (fun k => (u k (eraseSimplex S x.1 x.2) 0).1) b = _
    rw [← eulerProj_eulerSect_eq_sum, eulerProj_eulerSect_eulerProj]
  rw [Finset.sum_congr rfl hterm]
  change ∑ x ∈ S.1.attach, altSign S.1 x.1 •
      eulerProj m S.minIdx (fun k => (u k (eraseSimplex S x.1 x.2) 0).1) a =
    eulerProj m S.minIdx (fun k => (cechDiff (trivialBundle (m + 1)) t q (u k) S 0).1) a
  simp only [cechDiff_trivial_val, eulerProj, Finset.mul_sum, smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ => (mul_smul_comm _ _ _).symm

/-- Induced map on `H^0` from `eulerQuo`: `(Fin (m+1) → H^0(O(t))) → H^0(Q(t))`. -/
def eulerQuoH0 (m : ℕ) (t : ℤ) :
    (Fin (m + 1) → CechH0 (trivialBundle (m + 1)) t) →ₗ[ℂ] CechH0 (quotientBundle m) t where
  toFun u := ⟨eulerQuo m t 0 (fun k => (u k).1), by
    change _ ∈ LinearMap.ker (cechDiff (quotientBundle m) t 0)
    rw [LinearMap.mem_ker, eulerQuo_comm_cechDiff]
    have h0 : (fun k => cechDiff (trivialBundle (m + 1)) t 0 (u k).1) = 0 := by
      funext k; exact LinearMap.mem_ker.mp (u k).2
    rw [h0, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add (eulerQuo m t 0) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (eulerQuo m t 0) _ _)

/-- Induced map on `H^0` from `eulerIncl`: `H^0(O(t - 1)) → (Fin (m+1) → H^0(O(t)))`. -/
def eulerInclH0 (m : ℕ) (t : ℤ) :
    CechH0 (trivialBundle (m + 1)) (t - 1) →ₗ[ℂ]
      (Fin (m + 1) → CechH0 (trivialBundle (m + 1)) t) where
  toFun ω k := ⟨eulerIncl m t 0 ω.1 k, by
    change _ ∈ LinearMap.ker (cechDiff (trivialBundle (m + 1)) t 0)
    rw [LinearMap.mem_ker, eulerIncl_comm_cechDiff, LinearMap.mem_ker.mp ω.2]
    change eulerIncl m t 1 0 k = 0
    rw [map_zero]; rfl⟩
  map_add' _ _ := by funext k; exact Subtype.ext (congr_fun (map_add (eulerIncl m t 0) _ _) k)
  map_smul' _ _ := by funext k; exact Subtype.ext (congr_fun (map_smul (eulerIncl m t 0) _ _) k)

/-- Exactness of `0 → H^0(O(t-1)) → H^0(O(t))^{m+1} → H^0(Q(t)) → 0` when `H^1(O(t-1)) = 0` (`m ≥ 2`). -/
lemma eulerQuoH0_surjective {m : ℕ} (hm : 2 ≤ m) (t : ℤ) :
    Function.Surjective (eulerQuoH0 m t) := by
  intro v
  obtain ⟨u, hu⟩ := eulerQuo_surjective m t 0 v.1
  have hdu_ker : (fun k => cechDiff (trivialBundle (m + 1)) t 0 (u k)) ∈ LinearMap.ker (eulerQuo m t 1) := by
    rw [LinearMap.mem_ker, ← eulerQuo_comm_cechDiff, hu, LinearMap.mem_ker.mp v.2]
  rw [ker_eulerQuo_eq_range_eulerIncl] at hdu_ker
  obtain ⟨α, hα⟩ := hdu_ker
  have hα_coc : cechDiff (trivialBundle (m + 1)) (t - 1) 1 α = 0 := by
    apply eulerIncl_injective m t 2
    rw [map_zero]
    funext k
    rw [← eulerIncl_comm_cechDiff, hα]
    exact cechDiff_comp_cechDiff (trivialBundle (m + 1)) t 0 (u k)
  obtain ⟨β, hβ⟩ := cech_exact_trivial_mid (n := m + 1) (t - 1) 0 (by omega)
    (LinearMap.mem_ker.mpr hα_coc)
  let u' : Fin (m + 1) → CechH0 (trivialBundle (m + 1)) t := fun k =>
    ⟨u k - eulerIncl m t 0 β k, by
      change _ ∈ LinearMap.ker (cechDiff (trivialBundle (m + 1)) t 0)
      rw [LinearMap.mem_ker, map_sub, eulerIncl_comm_cechDiff, hβ]
      have hαk := congr_fun hα k
      exact sub_eq_zero.mpr hαk.symm⟩
  refine ⟨u', Subtype.ext ?_⟩
  change eulerQuo m t 0 (fun k => u k - eulerIncl m t 0 β k) = v.1
  have hsub : (fun k => u k - eulerIncl m t 0 β k) = u - eulerIncl m t 0 β := rfl
  rw [hsub, map_sub, hu]
  have h0 : eulerQuo m t 0 (eulerIncl m t 0 β) = 0 := by
    rw [← LinearMap.mem_ker, ker_eulerQuo_eq_range_eulerIncl]
    exact ⟨β, rfl⟩
  rw [h0, sub_zero]

lemma ker_eulerQuoH0_eq_range_eulerInclH0 (m : ℕ) (t : ℤ) :
    LinearMap.ker (eulerQuoH0 m t) = LinearMap.range (eulerInclH0 m t) := by
  apply le_antisymm
  · intro u hu
    have hker : (fun k => (u k).1) ∈ LinearMap.ker (eulerQuo m t 0) :=
      LinearMap.mem_ker.mpr (congr_arg Subtype.val (LinearMap.mem_ker.mp hu))
    rw [ker_eulerQuo_eq_range_eulerIncl] at hker
    obtain ⟨ω, hω⟩ := hker
    have hω_coc : cechDiff (trivialBundle (m + 1)) (t - 1) 0 ω = 0 := by
      apply eulerIncl_injective m t 1
      rw [map_zero]
      funext k
      rw [← eulerIncl_comm_cechDiff, hω]
      exact LinearMap.mem_ker.mp (u k).2
    refine ⟨⟨ω, LinearMap.mem_ker.mpr hω_coc⟩, ?_⟩
    funext k; exact Subtype.ext (congr_fun hω k)
  · rintro _ ⟨ω, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change eulerQuo m t 0 (eulerIncl m t 0 ω.1) = 0
    rw [← LinearMap.mem_ker, ker_eulerQuo_eq_range_eulerIncl]
    exact ⟨ω.1, rfl⟩

lemma eulerInclH0_injective (m : ℕ) (t : ℤ) : Function.Injective (eulerInclH0 m t) := by
  intro ω₁ ω₂ h
  apply Subtype.ext
  apply eulerIncl_injective m t 0
  funext k
  exact congr_arg Subtype.val (congr_fun h k)

/-- Induced map on top cohomology `H^2(O(t - 1)) → (Fin 3 → H^2(O(t)))` on `ℙ^2` (`m = 2`). -/
def eulerInclTop2 (t : ℤ) :
    CechTopH (trivialBundle 3) (t - 1) →ₗ[ℂ] (Fin 3 → CechTopH (trivialBundle 3) t) :=
  Submodule.liftQ _
    { toFun := fun ω k => Submodule.Quotient.mk (eulerIncl 2 t 2 ω k)
      map_add' := fun _ _ => by funext k; simp [map_add]
      map_smul' := fun _ _ => by funext k; simp [map_smul] }
    (by
      rintro _ ⟨η, rfl⟩
      rw [LinearMap.mem_ker]
      funext k
      change Submodule.Quotient.mk (eulerIncl 2 t 2 (cechDiff (trivialBundle 3) (t - 1) 1 η) k) =
        (0 : CechTopH (trivialBundle 3) t)
      rw [← eulerIncl_comm_cechDiff, Submodule.Quotient.mk_eq_zero]
      exact ⟨eulerIncl 2 t 1 η k, rfl⟩)

/-- Induced map on top cohomology `(Fin 3 → H^2(O(t))) → H^2(Q(t))` on `ℙ^2` (`m = 2`). -/
def eulerQuoTop2 (t : ℤ) :
    (Fin 3 → CechTopH (trivialBundle 3) t) →ₗ[ℂ] CechTopH (quotientBundle 2) t :=
  { toFun := fun u =>
      Submodule.Quotient.mk (eulerQuo 2 t 2 fun k => Quotient.out (u k))
    map_add' := fun u₁ u₂ => by
      change Submodule.Quotient.mk (eulerQuo 2 t 2 fun k => Quotient.out (u₁ k + u₂ k)) =
        Submodule.Quotient.mk (eulerQuo 2 t 2 fun k => Quotient.out (u₁ k)) +
        Submodule.Quotient.mk (eulerQuo 2 t 2 fun k => Quotient.out (u₂ k))
      rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, ← map_add, ← map_sub]
      have hmk : ∀ q : CechTopH (trivialBundle 3) t,
          (Submodule.Quotient.mk (Quotient.out q) : CechTopH (trivialBundle 3) t) = q :=
        fun q => Quotient.out_eq q
      have hdiff : ∀ k : Fin 3,
          Quotient.out (u₁ k + u₂ k) - (Quotient.out (u₁ k) + Quotient.out (u₂ k)) ∈
            LinearMap.range (cechDiff (trivialBundle 3) t 1) := by
        intro k
        rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_add, hmk, hmk, hmk]
      choose η hη using hdiff
      refine ⟨eulerQuo 2 t 1 η, ?_⟩
      rw [eulerQuo_comm_cechDiff]
      congr 1; funext k; exact hη k
    map_smul' := fun c u => by
      change Submodule.Quotient.mk (eulerQuo 2 t 2 fun k => Quotient.out (c • u k)) =
        c • Submodule.Quotient.mk (eulerQuo 2 t 2 fun k => Quotient.out (u k))
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, ← map_smul, ← map_sub]
      have hmk : ∀ q : CechTopH (trivialBundle 3) t,
          (Submodule.Quotient.mk (Quotient.out q) : CechTopH (trivialBundle 3) t) = q :=
        fun q => Quotient.out_eq q
      have hdiff : ∀ k : Fin 3,
          Quotient.out (c • u k) - c • Quotient.out (u k) ∈
            LinearMap.range (cechDiff (trivialBundle 3) t 1) := by
        intro k
        rw [← Submodule.Quotient.eq, Submodule.Quotient.mk_smul, hmk, hmk]
      choose η hη using hdiff
      refine ⟨eulerQuo 2 t 1 η, ?_⟩
      rw [eulerQuo_comm_cechDiff]
      congr 1; funext k; exact hη k }

lemma eulerQuoTop2_mk (t : ℤ) (u : Fin 3 → CechCochain (trivialBundle 3) t 2) :
    eulerQuoTop2 t (fun k => Submodule.Quotient.mk (u k)) =
      Submodule.Quotient.mk (eulerQuo 2 t 2 u) := by
  change Submodule.Quotient.mk (eulerQuo 2 t 2 fun k => Quotient.out (Submodule.Quotient.mk (u k))) =
    Submodule.Quotient.mk (eulerQuo 2 t 2 u)
  rw [Submodule.Quotient.eq, ← map_sub]
  have hdiff : ∀ k : Fin 3,
      Quotient.out (Submodule.Quotient.mk (u k) : CechTopH (trivialBundle 3) t) - u k ∈
        LinearMap.range (cechDiff (trivialBundle 3) t 1) := by
    intro k
    rw [← Submodule.Quotient.eq]
    exact Quotient.out_eq _
  choose η hη using hdiff
  refine ⟨eulerQuo 2 t 1 η, ?_⟩
  rw [eulerQuo_comm_cechDiff]
  congr 1; funext k; exact hη k

lemma eulerQuoTop2_surjective (t : ℤ) : Function.Surjective (eulerQuoTop2 t) := by
  intro y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  obtain ⟨u, hu⟩ := eulerQuo_surjective 2 t 2 v
  refine ⟨fun k => Submodule.Quotient.mk (u k), ?_⟩
  rw [eulerQuoTop2_mk, hu]

lemma ker_eulerQuoTop2_eq_range (t : ℤ) :
    LinearMap.ker (eulerQuoTop2 t) = LinearMap.range (eulerInclTop2 t) := by
  apply le_antisymm
  · intro y hy
    choose u hu using fun k => Submodule.Quotient.mk_surjective
      (LinearMap.range (cechDiff (trivialBundle 3) t 1)) (y k)
    have hy_eq : y = fun k => Submodule.Quotient.mk (u k) := funext fun k => (hu k).symm
    rw [hy_eq] at hy ⊢
    rw [LinearMap.mem_ker, eulerQuoTop2_mk, Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨β, hβ⟩ := hy
    obtain ⟨γ, hγ⟩ := eulerQuo_surjective 2 t 1 β
    have hker : (fun k => u k - cechDiff (trivialBundle 3) t 1 (γ k)) ∈
        LinearMap.ker (eulerQuo 2 t 2) := by
      rw [LinearMap.mem_ker]
      have hsub : (fun k => u k - cechDiff (trivialBundle 3) t 1 (γ k)) =
          u - (fun k => cechDiff (trivialBundle 3) t 1 (γ k)) := rfl
      rw [hsub, map_sub, ← eulerQuo_comm_cechDiff, hγ, hβ, sub_self]
    rw [ker_eulerQuo_eq_range_eulerIncl] at hker
    obtain ⟨α, hα⟩ := hker
    refine ⟨Submodule.Quotient.mk α, ?_⟩
    funext k
    change Submodule.Quotient.mk (eulerIncl 2 t 2 α k) = Submodule.Quotient.mk (u k)
    rw [Submodule.Quotient.eq]
    have hαk := congr_fun hα k
    have hdiff : eulerIncl 2 t 2 α k - u k = -(cechDiff (trivialBundle 3) t 1 (γ k)) := by
      rw [hαk]; abel
    rw [hdiff]
    exact (LinearMap.range _).neg_mem ⟨γ k, rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [LinearMap.mem_ker]
    change eulerQuoTop2 t (fun k => Submodule.Quotient.mk (eulerIncl 2 t 2 α k)) = 0
    rw [eulerQuoTop2_mk]
    have h0 : eulerQuo 2 t 2 (eulerIncl 2 t 2 α) = 0 := by
      rw [← LinearMap.mem_ker, ker_eulerQuo_eq_range_eulerIncl]
      exact ⟨α, rfl⟩
    rw [h0, Submodule.Quotient.mk_zero]

/-- Coefficient shift under multiplication by `laurentX k`. -/
lemma laurentX_mul_coeff {n : ℕ} (k : Fin n) (p : LaurentPoly n) (α : LaurentExp n) :
    (laurentX k * p).coeff (stdExp k + α) = p.coeff α := by
  have hp : p = ∑ β ∈ p.coeff.support, AddMonoidAlgebra.single β (p.coeff β) := by
    ext γ
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hγ : γ ∈ p.coeff.support
    · rw [Finset.sum_eq_single γ]
      · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro β _ hne; rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne]
      · intro hnot; exact absurd hγ hnot
    · rw [Finsupp.notMem_support_iff.mp hγ]
      symm
      refine Finset.sum_eq_zero fun β hβ => ?_
      have hne : β ≠ γ := fun h => hγ (h ▸ hβ)
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right hne]
  conv_lhs => rw [hp]
  rw [Finset.mul_sum (f := fun β => AddMonoidAlgebra.single β (p.coeff β)),
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  by_cases hα : α ∈ p.coeff.support
  · rw [Finset.sum_eq_single α]
    · rw [laurentX, AddMonoidAlgebra.single_mul_single, one_mul,
        AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    · intro β _ hne
      rw [laurentX, AddMonoidAlgebra.single_mul_single, one_mul,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
      exact fun h => hne (add_left_cancel h)
    · intro hnot; exact absurd hα hnot
  · rw [Finsupp.notMem_support_iff.mp hα]
    refine Finset.sum_eq_zero fun β hβ => ?_
    rw [laurentX, AddMonoidAlgebra.single_mul_single, one_mul,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right]
    exact fun h => hα ((add_left_cancel h) ▸ hβ)

/-- On `ℙ^2`, for every `t ≤ -3`, `eulerInclTop2 t : H^2(O(t - 1)) → H^2(O(t))^3` is injective! -/
lemma eulerInclTop2_injective (t : ℤ) (ht : t ≤ -3) :
    Function.Injective (eulerInclTop2 t) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  obtain ⟨ω, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero, ← ker_topNegProj_eq_range (by omega)]
  rw [LinearMap.mem_ker]
  funext α
  have hsum : α.1 0 + α.1 1 + α.1 2 = t - 1 := by
    have := α.2.1; unfold laurentDeg at this; rw [Fin.sum_univ_three] at this; exact this
  have hle2 : ∃ k : Fin 3, α.1 k ≤ -2 := by
    by_contra hall
    push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    omega
  obtain ⟨k, hk⟩ := hle2
  let β : NegMonoIdx 3 t :=
    ⟨stdExp k + α.1, by
      refine ⟨by rw [laurentDeg_add, laurentDeg_stdExp, α.2.1]; ring, fun j => ?_⟩
      simp only [Pi.add_apply, stdExp, Pi.single_apply]
      by_cases hjk : j = k
      · subst hjk; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right hjk]; have := α.2.2 j; omega⟩
  have h0k : Submodule.Quotient.mk (eulerIncl 2 t 2 ω k) = (0 : CechTopH (trivialBundle 3) t) :=
    congr_fun (LinearMap.mem_ker.mp hx) k
  rw [Submodule.Quotient.mk_eq_zero, ← ker_topNegProj_eq_range (by omega)] at h0k
  have hcoeff0 := congr_fun (LinearMap.mem_ker.mp h0k) β
  change (laurentX k * (ω (topSimplex 3 (by omega)) 0).1).coeff (stdExp k + α.1) = 0 at hcoeff0
  rwa [laurentX_mul_coeff] at hcoeff0

/-- Exactness of `H^1(Q(t)) = 0` on `ℙ^2` whenever `eulerInclTop2 t` is injective. -/
lemma cech_exact_quotient_mid_p2 (t : ℤ)
    (hinj : Function.Injective (eulerInclTop2 t)) :
    LinearMap.ker (cechDiff (quotientBundle 2) t 1) ≤
      LinearMap.range (cechDiff (quotientBundle 2) t 0) := by
  intro v hv
  obtain ⟨u, hu⟩ := eulerQuo_surjective 2 t 1 v
  have hdu_ker : (fun k => cechDiff (trivialBundle 3) t 1 (u k)) ∈ LinearMap.ker (eulerQuo 2 t 2) := by
    rw [LinearMap.mem_ker, ← eulerQuo_comm_cechDiff, hu, LinearMap.mem_ker.mp hv]
  rw [ker_eulerQuo_eq_range_eulerIncl] at hdu_ker
  obtain ⟨α, hα⟩ := hdu_ker
  have hα0 : eulerInclTop2 t (Submodule.Quotient.mk α) = 0 := by
    funext k
    change Submodule.Quotient.mk (eulerIncl 2 t 2 α k) = (0 : CechTopH (trivialBundle 3) t)
    rw [congr_fun hα k, Submodule.Quotient.mk_eq_zero]
    exact ⟨u k, rfl⟩
  have hα_mk0 : (Submodule.Quotient.mk α : CechTopH (trivialBundle 3) (t - 1)) = 0 :=
    hinj (hα0.trans (map_zero _).symm)
  rw [Submodule.Quotient.mk_eq_zero] at hα_mk0
  obtain ⟨β, hβ⟩ := hα_mk0
  have hcoc : ∀ k : Fin 3,
      u k - eulerIncl 2 t 1 β k ∈ LinearMap.ker (cechDiff (trivialBundle 3) t 1) := by
    intro k
    rw [LinearMap.mem_ker, map_sub, eulerIncl_comm_cechDiff, hβ, congr_fun hα k, sub_self]
  choose γ hγ using fun k => cech_exact_trivial_mid (n := 3) t 0 (by omega) (hcoc k)
  refine ⟨eulerQuo 2 t 0 γ, ?_⟩
  rw [eulerQuo_comm_cechDiff]
  have heq : (fun k => cechDiff (trivialBundle 3) t 0 (γ k)) = u - eulerIncl 2 t 1 β := by
    funext k; exact hγ k
  rw [heq, map_sub, hu]
  have h0 : eulerQuo 2 t 1 (eulerIncl 2 t 1 β) = 0 := by
    rw [← LinearMap.mem_ker, ker_eulerQuo_eq_range_eulerIncl]
    exact ⟨β, rfl⟩
  rw [h0, sub_zero]

/-- Explicit monomial counts on `ℙ^2` (`n = 3`). -/
lemma card_monoIdx_three (k : ℕ) : Fintype.card (MonoIdx 3 k) = (k + 2).choose 2 := by
  let S : Finset (Fin (k + 1) × Fin (k + 1)) :=
    Finset.univ.filter fun p => p.1.1 + p.2.1 ≤ k
  let e : MonoIdx 3 k ≃ { p : Fin (k + 1) × Fin (k + 1) // p ∈ S } :=
    { toFun := fun m =>
        have hsum : m.1 0 + m.1 1 + m.1 2 = k := by
          have := m.2; rw [Fin.sum_univ_three] at this; exact this
        ⟨(⟨m.1 0, by omega⟩, ⟨m.1 1, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩
      invFun := fun p =>
        have hle : p.1.1.1 + p.1.2.1 ≤ k := (Finset.mem_filter.mp p.2).2
        ⟨![p.1.1.1, p.1.2.1, k - (p.1.1.1 + p.1.2.1)], by
          rw [Fin.sum_univ_three]
          change p.1.1.1 + p.1.2.1 + (k - (p.1.1.1 + p.1.2.1)) = k
          omega⟩
      left_inv := fun m => by
        have hsum : m.1 0 + m.1 1 + m.1 2 = k := by
          have := m.2; rw [Fin.sum_univ_three] at this; exact this
        apply Subtype.ext; funext j
        fin_cases j
        · rfl
        · rfl
        · change k - (m.1 0 + m.1 1) = m.1 2; omega
      right_inv := fun p => by apply Subtype.ext; ext <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_coe]
  have hcard : S.card = ∑ a ∈ Finset.range (k + 1), (k + 1 - a) := by
    have hbij : S.card = (Finset.univ.sigma fun a : Fin (k + 1) =>
        Finset.univ.filter fun b : Fin (k + 1) => a.1 + b.1 ≤ k).card := by
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩)
        (fun p hp => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp])
        (fun p₁ _ p₂ _ h => by
          cases p₁; cases p₂; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
          exact Prod.ext h.1 h.2)
        (fun x hx => ⟨(x.1, x.2), by
          simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    rw [hbij, Finset.card_sigma]
    have hinner : ∀ a : Fin (k + 1),
        (Finset.univ.filter fun b : Fin (k + 1) => a.1 + b.1 ≤ k).card = k + 1 - a.1 := by
      intro a
      have heq : (Finset.univ.filter fun b : Fin (k + 1) => a.1 + b.1 ≤ k).image Fin.val =
          Finset.range (k + 1 - a.1) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨b, hb, rfl⟩; omega
        · intro hx; exact ⟨⟨x, by omega⟩, by dsimp only; omega, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun a => k + 1 - a)]
  rw [hcard]
  clear e S hcard
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]
    have hshift : ∀ a ∈ Finset.range (k + 1), k + 1 + 1 - (a + 1) = k + 1 - a := fun a _ => by omega
    rw [Finset.sum_congr rfl hshift, ih, Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right]
    ring

/-- Finrank of `Fin m → V` over `ℂ` equals `m * finrank ℂ V`. -/
private lemma finrank_fin_fun_ℂ (m : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] :
    Module.finrank ℂ (Fin m → V) = m * Module.finrank ℂ V := by
  let b := finBasisOfFinrankEqℂ V rfl
  let e : (Fin m → V) ≃ₗ[ℂ] (Fin m × Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun f p => b.equivFun (f p.1) p.2
      invFun := fun g i => b.equivFun.symm (fun j => g (i, j))
      map_add' := fun _ _ => by funext p; simp
      map_smul' := fun _ _ => by funext p; simp
      left_inv := fun f => by funext i; exact b.equivFun.symm_apply_apply (f i)
      right_inv := fun g => by funext ⟨i, j⟩; exact congr_fun (b.equivFun.apply_symm_apply (fun k => g (i, k))) j }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- Rank-nullity for surjective `ℂ`-linear maps between finite-dimensional spaces avoiding
`Pi.addCommMonoid` vs `AddCommGroup` diamonds. -/
private lemma finrank_add_finrank_ker_of_surjective {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (hsurj : Function.Surjective f) :
    Module.finrank ℂ W + Module.finrank ℂ (LinearMap.ker f) = Module.finrank ℂ V := by
  rw [← (f.quotKerEquivOfSurjective hsurj).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank (LinearMap.ker f)

/-- **Unconditional non-trivial rank-2 Veronese Ulrich bundle for `n = 3, d = 2`**:
`E = Q` (the tautological rank-2 Euler quotient bundle on `ℙ^2`), `F = Q(1)`. -/
def veroneseUlrichBundle_n_three_d_two : VeroneseUlrichBundle 3 2 where
  rank := 2
  rank_pos := by omega
  E := quotientBundle 2
  globallyGenerated := fun i z hz w => by
    let c : Fin 3 → ℂ := fun k => ∑ b : Fin 2, if i.succAbove b = k then w b else 0
    let u : Fin 3 → CechH0 (trivialBundle 3) 0 :=
      fun k => (cechH0TrivialEquiv (by omega) 0).symm (fun _ => c k)
    let s : CechH0 (quotientBundle 2) 0 := eulerQuoH0 2 0 u
    refine ⟨s, fun a => ?_⟩
    have hu_val : ∀ k : Fin 3,
        ((u k).1 (singletonSimplex i) 0).1 = AddMonoidAlgebra.single (0 : LaurentExp 3) (c k) := by
      intro k
      change ∑ m : MonoIdx 3 0, AddMonoidAlgebra.single (monoIdxToLaurentExp m) (c k) = _
      let m0 : MonoIdx 3 0 := ⟨fun _ => 0, by simp⟩
      have huniv : (Finset.univ : Finset (MonoIdx 3 0)) = {m0} := by
        ext m; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Subtype.ext; funext j
        have hsum := m.2
        rw [Fin.sum_univ_three] at hsum
        fin_cases j
        · show m.1 0 = 0; omega
        · show m.1 1 = 0; omega
        · show m.1 2 = 0; omega
      rw [huniv, Finset.sum_singleton]
      have h0 : monoIdxToLaurentExp m0 = 0 := by funext j; rfl
      rw [h0]
    have hs_val : (s.1 (singletonSimplex i) a).1 = AddMonoidAlgebra.single (0 : LaurentExp 3) (w a) := by
      change eulerProj 2 (singletonSimplex i).minIdx (fun k => ((u k).1 (singletonSimplex i) 0).1) a = _
      rw [singletonSimplex_minIdx]
      simp_rw [hu_val]
      have hc_i : c i = 0 := by
        simp only [c]
        refine Finset.sum_eq_zero fun b _ => ite_eq_right (Fin.succAbove_ne i b)
      have hc_sa : c (i.succAbove a) = w a := by
        simp only [c]
        rw [Finset.sum_eq_single a]
        · rw [ite_eq_left rfl]
        · intro b _ hba; rw [ite_eq_right (fun h => hba (Fin.succAbove_right_injective h))]
        · intro h; exact absurd (Finset.mem_univ a) h
      unfold eulerProj
      dsimp only
      rw [hc_i, hc_sa, AddMonoidAlgebra.single_zero, mul_zero, sub_zero]
    have hdehom : dehomogLaurent i 0 (s.1 (singletonSimplex i) a) =
        algebraMap ℂ (ChartRing 3 {i}) (w a) := by
      apply Subtype.ext
      change (s.1 (singletonSimplex i) a).1 * laurentXPow i 0 = AddMonoidAlgebra.single 0 (w a)
      rw [hs_val, laurentXPow_zero, mul_one]
    rw [hdehom, AlgHom.commutes]
    rfl
  finDim_H0 := by
    have _h1 : FiniteDimensional ℂ (CechH0 (trivialBundle 3) 1) := finDim_cechH0_trivial (n := 3) (by omega) 1
    exact Module.Finite.of_surjective (eulerQuoH0 2 1) (eulerQuoH0_surjective (by omega) 1)
  finrank_H0 := by
    rw [twistDeg_zero]
    let e1 : CechH0 (trivialBundle 3) 1 ≃ₗ[ℂ] (MonoIdx 3 1 → ℂ) :=
      cechH0TrivialEquiv (n := 3) (by omega) 1
    let e0 : CechH0 (trivialBundle 3) 0 ≃ₗ[ℂ] (MonoIdx 3 0 → ℂ) :=
      cechH0TrivialEquiv (n := 3) (by omega) 0
    let eDom : (Fin 3 → MonoIdx 3 1 → ℂ) ≃ₗ[ℂ] (Fin 3 → CechH0 (trivialBundle 3) 1) :=
      { toFun := fun c k => e1.symm (c k)
        invFun := fun u k => e1 (u k)
        map_add' := fun _ _ => by funext k; exact map_add e1.symm _ _
        map_smul' := fun _ _ => by funext k; exact map_smul e1.symm _ _
        left_inv := fun c => by funext k; exact e1.apply_symm_apply (c k)
        right_inv := fun u => by funext k; exact e1.symm_apply_apply (u k) }
    let g : (Fin 3 → MonoIdx 3 1 → ℂ) →ₗ[ℂ] CechH0 (quotientBundle 2) 1 :=
      (eulerQuoH0 2 1).comp eDom.toLinearMap
    have hgsurj : Function.Surjective g :=
      (eulerQuoH0_surjective (m := 2) (by omega) 1).comp eDom.surjective
    have hrange := finrank_range_eq_finrank_quotKer_monoid g
    rw [LinearMap.range_eq_top.mpr hgsurj, finrank_top] at hrange
    have hrn : Module.finrank ℂ (CechH0 (quotientBundle 2) 1) +
        Module.finrank ℂ (LinearMap.ker g) =
        Module.finrank ℂ (Fin 3 → MonoIdx 3 1 → ℂ) := by
      rw [hrange]
      exact Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
    let j : (MonoIdx 3 0 → ℂ) →ₗ[ℂ] (Fin 3 → MonoIdx 3 1 → ℂ) :=
      eDom.symm.toLinearMap.comp ((eulerInclH0 2 1).comp e0.symm.toLinearMap)
    have hj_inj : Function.Injective j :=
      eDom.symm.injective.comp ((eulerInclH0_injective 2 1).comp e0.symm.injective)
    have hker_eq : LinearMap.ker g = LinearMap.range j := by
      ext c
      rw [LinearMap.mem_ker, LinearMap.mem_range]
      constructor
      · intro hc
        have hmem : eDom c ∈ LinearMap.ker (eulerQuoH0 2 1) := LinearMap.mem_ker.mpr hc
        rw [ker_eulerQuoH0_eq_range_eulerInclH0] at hmem
        obtain ⟨ω, hω⟩ := hmem
        refine ⟨e0 ω, ?_⟩
        change eDom.symm (eulerInclH0 2 1 (e0.symm (e0 ω))) = c
        rw [e0.symm_apply_apply, hω, eDom.symm_apply_apply]
      · rintro ⟨w, rfl⟩
        change eulerQuoH0 2 1 (eDom (eDom.symm (eulerInclH0 2 1 (e0.symm w)))) = 0
        rw [eDom.apply_symm_apply]
        have hmem : eulerInclH0 2 1 (e0.symm w) ∈ LinearMap.ker (eulerQuoH0 2 1) := by
          rw [ker_eulerQuoH0_eq_range_eulerInclH0]
          exact ⟨e0.symm w, rfl⟩
        exact LinearMap.mem_ker.mp hmem
    have hker : Module.finrank ℂ (LinearMap.ker g) = Fintype.card (MonoIdx 3 0) := by
      rw [hker_eq, (LinearEquiv.ofInjective j hj_inj).finrank_eq.symm,
        Module.finrank_fintype_fun_eq_card]
    have hdom : Module.finrank ℂ (Fin 3 → MonoIdx 3 1 → ℂ) = 3 * Fintype.card (MonoIdx 3 1) := by
      rw [finrank_fin_fun_ℂ 3 (MonoIdx 3 1 → ℂ), Module.finrank_fintype_fun_eq_card]
    rw [hker, hdom, card_monoIdx_three 0, card_monoIdx_three 1] at hrn
    norm_num [Nat.choose] at hrn
    change Module.finrank ℂ (CechH0 (quotientBundle 2) 1) = 2 * 2 ^ (3 - 1)
    omega
  acyclic_mid_H0 := fun j hj1 hj2 => by
    have ht : twistDeg 2 j < 0 := by
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl <;> simp [twistDeg]
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨u, hu⟩ := eulerQuoH0_surjective (m := 2) (by omega) (twistDeg 2 j) ⟨v, hv⟩
    have hu0 : u = 0 := by
      funext k
      apply Subtype.ext
      have hk : (u k).1 ∈ LinearMap.ker (cechDiff (trivialBundle 3) (twistDeg 2 j) 0) := (u k).2
      rw [cechH0_trivial_eq_bot_of_neg (n := 3) (by omega) (twistDeg 2 j) ht, Submodule.mem_bot] at hk
      exact hk
    rw [hu0, map_zero] at hu
    exact congr_arg Subtype.val hu.symm
  acyclic_mid := fun j q hj1 hj2 hq => by
    have hj : j = 1 ∨ j = 2 := by omega
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hj with rfl | rfl
    · rw [twistDeg_one (by omega)]
      rcases hq_cases with rfl | rfl
      · apply cech_exact_quotient_mid_p2 (-1)
        intro x₁ x₂ _
        obtain ⟨ω₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
        obtain ⟨ω₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
        have h1 : (Submodule.Quotient.mk ω₁ : CechTopH (trivialBundle 3) (-1 - 1)) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero]
          exact cech_exact_trivial_top_of_gt (n := 3) (by omega) (-1 - 1) (by omega)
            (LinearMap.mem_ker.mpr (cechDiff_top_eq_zero _ _ _ (by omega)))
        have h2 : (Submodule.Quotient.mk ω₂ : CechTopH (trivialBundle 3) (-1 - 1)) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero]
          exact cech_exact_trivial_top_of_gt (n := 3) (by omega) (-1 - 1) (by omega)
            (LinearMap.mem_ker.mpr (cechDiff_top_eq_zero _ _ _ (by omega)))
        rw [h1, h2]
      · intro v _
        have hv0 : (Submodule.Quotient.mk v : CechTopH (quotientBundle 2) (-1)) = 0 := by
          obtain ⟨y, hy⟩ := eulerQuoTop2_surjective (-1) (Submodule.Quotient.mk v)
          have hy0 : y = 0 := by
            funext k
            obtain ⟨ω, hω⟩ := Submodule.Quotient.mk_surjective _ (y k)
            rw [← hω]
            change (Submodule.Quotient.mk ω : CechTopH (trivialBundle 3) (-1)) = 0
            rw [Submodule.Quotient.mk_eq_zero]
            exact cech_exact_trivial_top_of_gt (n := 3) (by omega) (-1) (by omega)
              (LinearMap.mem_ker.mpr (cechDiff_top_eq_zero _ _ _ (by omega)))
          rw [hy0, map_zero] at hy
          exact hy.symm
        rwa [Submodule.Quotient.mk_eq_zero] at hv0
    · have ht : twistDeg 2 2 = -3 := by simp [twistDeg]
      rw [ht]
      rcases hq_cases with rfl | rfl
      · exact cech_exact_quotient_mid_p2 (-3) (eulerInclTop2_injective (-3) (by omega))
      · have _h1 : FiniteDimensional ℂ (CechTopH (trivialBundle 3) (-3)) :=
          finDim_cechTopH_trivial (n := 3) (by omega) (-3) (by omega)
        have _h2 : FiniteDimensional ℂ (CechTopH (trivialBundle 3) (-3 - 1)) :=
          finDim_cechTopH_trivial (n := 3) (by omega) (-3 - 1) (by omega)
        have hcard_eq : Module.finrank ℂ (CechTopH (trivialBundle 3) (-3 - 1)) =
            Module.finrank ℂ (Fin 3 → CechTopH (trivialBundle 3) (-3)) := by
          rw [finrank_fin_fun_ℂ 3 (CechTopH (trivialBundle 3) (-3)),
            finrank_cechTopH_trivial (by omega) (-3 - 1) (by omega),
            finrank_cechTopH_trivial (by omega) (-3) (by omega)]
          have h1 : (-(-3 - 1) - ((3 : ℕ) : ℤ)).toNat = 1 := by omega
          have h0 : (-(-3) - ((3 : ℕ) : ℤ)).toNat = 0 := by omega
          rw [h1, h0, card_monoIdx_three 1, card_monoIdx_three 0]
          norm_num [Nat.choose]
        have hsurj_incl : Function.Surjective (eulerInclTop2 (-3)) :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard_eq).mp
            (eulerInclTop2_injective (-3) (by omega))
        intro v _
        have hv0 : (Submodule.Quotient.mk v : CechTopH (quotientBundle 2) (-3)) = 0 := by
          obtain ⟨y, hy⟩ := eulerQuoTop2_surjective (-3) (Submodule.Quotient.mk v)
          obtain ⟨x, rfl⟩ := hsurj_incl y
          have h0 : eulerQuoTop2 (-3) (eulerInclTop2 (-3) x) = 0 := by
            rw [← LinearMap.mem_ker, ker_eulerQuoTop2_eq_range]
            exact ⟨x, rfl⟩
          rw [h0] at hy
          exact hy.symm
        rwa [Submodule.Quotient.mk_eq_zero] at hv0
  acyclic_top_low_H0 := by
    have ht : twistDeg 2 3 = -5 := by simp [twistDeg]
    rw [ht, eq_bot_iff]
    intro v hv
    obtain ⟨u, hu⟩ := eulerQuoH0_surjective (m := 2) (by omega) (-5) ⟨v, hv⟩
    have hu0 : u = 0 := by
      funext k; apply Subtype.ext
      have hk : (u k).1 ∈ LinearMap.ker (cechDiff (trivialBundle 3) (-5) 0) := (u k).2
      rw [cechH0_trivial_eq_bot_of_neg (n := 3) (by omega) (-5) (by omega), Submodule.mem_bot] at hk
      exact hk
    rw [hu0, map_zero] at hu
    exact congr_arg Subtype.val hu.symm
  acyclic_top_low := fun q hq => by
    have hq0 : q = 0 := by omega
    subst hq0
    have ht : twistDeg 2 3 = -5 := by simp [twistDeg]
    rw [ht]
    exact cech_exact_quotient_mid_p2 (-5) (eulerInclTop2_injective (-5) (by omega))
  finDim_Hm := by
    have ht : twistDeg 2 3 = -5 := by simp [twistDeg]
    rw [ht]
    have _h1 : FiniteDimensional ℂ (CechTopH (trivialBundle 3) (-5)) :=
      finDim_cechTopH_trivial (n := 3) (by omega) (-5) (by omega)
    exact Module.Finite.of_surjective (eulerQuoTop2 (-5)) (eulerQuoTop2_surjective (-5))
  finrank_Hm := by
    have ht : twistDeg 2 3 = -5 := by simp [twistDeg]
    rw [ht]
    have _h1 : FiniteDimensional ℂ (CechTopH (trivialBundle 3) (-5)) :=
      finDim_cechTopH_trivial (n := 3) (by omega) (-5) (by omega)
    have _h2 : FiniteDimensional ℂ (CechTopH (trivialBundle 3) (-5 - 1)) :=
      finDim_cechTopH_trivial (n := 3) (by omega) (-5 - 1) (by omega)
    have hrn := finrank_add_finrank_ker_of_surjective (eulerQuoTop2 (-5)) (eulerQuoTop2_surjective (-5))
    have hker : Module.finrank ℂ (LinearMap.ker (eulerQuoTop2 (-5))) =
        Module.finrank ℂ (CechTopH (trivialBundle 3) (-5 - 1)) := by
      rw [ker_eulerQuoTop2_eq_range]
      exact (LinearEquiv.ofInjective (eulerInclTop2 (-5))
        (eulerInclTop2_injective (-5) (by omega))).finrank_eq.symm
    have hdom : Module.finrank ℂ (Fin 3 → CechTopH (trivialBundle 3) (-5)) =
        3 * Module.finrank ℂ (CechTopH (trivialBundle 3) (-5)) :=
      finrank_fin_fun_ℂ 3 (CechTopH (trivialBundle 3) (-5))
    rw [hker, hdom,
      finrank_cechTopH_trivial (by omega) (-5) (by omega),
      finrank_cechTopH_trivial (by omega) (-5 - 1) (by omega)] at hrn
    have h2 : (-(-5) - ((3 : ℕ) : ℤ)).toNat = 2 := by omega
    have h3 : (-(-5 - 1) - ((3 : ℕ) : ℤ)).toNat = 3 := by omega
    rw [h2, h3, card_monoIdx_three 2, card_monoIdx_three 3] at hrn
    norm_num [Nat.choose] at hrn ⊢
    omega

/-! ## 4. Unconditional 4×4 Sylvester resultant for `n = 2, d = 2` -/

/-- The three degree-2 binary monomial indices `(2,0)`, `(1,1)`, `(0,2)`. -/
def binQuad20 : MonoIdx 2 2 :=
  ⟨![2, 0], by rw [Fin.sum_univ_two]; rfl⟩

def binQuad11 : MonoIdx 2 2 :=
  ⟨![1, 1], by rw [Fin.sum_univ_two]; rfl⟩

def binQuad02 : MonoIdx 2 2 :=
  ⟨![0, 2], by rw [Fin.sum_univ_two]; rfl⟩

lemma binQuad_univ : (Finset.univ : Finset (MonoIdx 2 2)) = {binQuad20, binQuad11, binQuad02} := by
  ext m
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum : m.1 0 + m.1 1 = 2 := by
    have := m.2; rw [Fin.sum_univ_two] at this; exact this
  have hcases : (m.1 0 = 2 ∧ m.1 1 = 0) ∨ (m.1 0 = 1 ∧ m.1 1 = 1) ∨ (m.1 0 = 0 ∧ m.1 1 = 2) := by
    omega
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; apply Subtype.ext; funext j; fin_cases j <;> simpa [binQuad20]
  · right; left; apply Subtype.ext; funext j; fin_cases j <;> simpa [binQuad11]
  · right; right; apply Subtype.ext; funext j; fin_cases j <;> simpa [binQuad02]

lemma binQuad20_ne_11 : binQuad20 ≠ binQuad11 := by
  intro h; have := congr_fun (congr_arg Subtype.val h) 0; simp [binQuad20, binQuad11] at this

lemma binQuad20_ne_02 : binQuad20 ≠ binQuad02 := by
  intro h; have := congr_fun (congr_arg Subtype.val h) 0; simp [binQuad20, binQuad02] at this

lemma binQuad11_ne_02 : binQuad11 ≠ binQuad02 := by
  intro h; have := congr_fun (congr_arg Subtype.val h) 0; simp [binQuad11, binQuad02] at this

/-- Explicit 4×4 Sylvester resultant polynomial for two binary quadratics:
`a₀ x² + a₁ x y + a₂ y²` and `b₀ x² + b₁ x y + b₂ y²`. -/
def sylvesterPoly22 : UnivRing 2 2 :=
  let a0 := MvPolynomial.X ((0 : Fin 2), binQuad20)
  let a1 := MvPolynomial.X ((0 : Fin 2), binQuad11)
  let a2 := MvPolynomial.X ((0 : Fin 2), binQuad02)
  let b0 := MvPolynomial.X ((1 : Fin 2), binQuad20)
  let b1 := MvPolynomial.X ((1 : Fin 2), binQuad11)
  let b2 := MvPolynomial.X ((1 : Fin 2), binQuad02)
  a0 ^ 2 * b2 ^ 2 - a0 * a1 * b1 * b2 + a0 * a2 * b1 ^ 2 -
    2 * a0 * a2 * b0 * b2 + a1 ^ 2 * b0 * b2 - a1 * a2 * b0 * b1 + a2 ^ 2 * b0 ^ 2

lemma eval_sylvesterPoly22 (f : CoeffIdx 2 2 → ℂ) :
    MvPolynomial.eval f sylvesterPoly22 =
      f (0, binQuad20) ^ 2 * f (1, binQuad02) ^ 2 -
      f (0, binQuad20) * f (0, binQuad11) * f (1, binQuad11) * f (1, binQuad02) +
      f (0, binQuad20) * f (0, binQuad02) * f (1, binQuad11) ^ 2 -
      2 * f (0, binQuad20) * f (0, binQuad02) * f (1, binQuad20) * f (1, binQuad02) +
      f (0, binQuad11) ^ 2 * f (1, binQuad20) * f (1, binQuad02) -
      f (0, binQuad11) * f (0, binQuad02) * f (1, binQuad20) * f (1, binQuad11) +
      f (0, binQuad02) ^ 2 * f (1, binQuad20) ^ 2 := by
  simp [sylvesterPoly22]

lemma sum_binQuad {M : Type*} [AddCommMonoid M] (g : MonoIdx 2 2 → M) :
    (∑ m : MonoIdx 2 2, g m) = g binQuad20 + g binQuad11 + g binQuad02 := by
  rw [show (Finset.univ : Finset (MonoIdx 2 2)) = {binQuad20, binQuad11, binQuad02} from binQuad_univ,
    Finset.sum_insert (by simp [binQuad20_ne_11, binQuad20_ne_02]),
    Finset.sum_insert (by simp [binQuad11_ne_02]), Finset.sum_singleton, add_assoc]

lemma eval_coeffsToForms_22 (f : CoeffIdx 2 2 → ℂ) (i : Fin 2) (x : Fin 2 → ℂ) :
    MvPolynomial.eval x (coeffsToForms f i) =
      f (i, binQuad20) * x 0 ^ 2 + f (i, binQuad11) * x 0 * x 1 + f (i, binQuad02) * x 1 ^ 2 := by
  unfold coeffsToForms monoPoly
  rw [map_sum, sum_binQuad]
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_monomial]
  have hprod : ∀ m : MonoIdx 2 2,
      (monoToFinsupp m).prod (fun j e => x j ^ e) = x 0 ^ m.1 0 * x 1 ^ m.1 1 := by
    intro m
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    rfl
  rw [hprod binQuad20, hprod binQuad11, hprod binQuad02]
  change f (i, binQuad20) * (1 * (x 0 ^ 2 * x 1 ^ 0)) +
      f (i, binQuad11) * (1 * (x 0 ^ 1 * x 1 ^ 1)) +
      f (i, binQuad02) * (1 * (x 0 ^ 0 * x 1 ^ 2)) = _
  ring

lemma eval_sylvesterPoly22_eq_zero_iff (f : CoeffIdx 2 2 → ℂ) :
    MvPolynomial.eval f sylvesterPoly22 = 0 ↔ HasNontrivialZero (coeffsToForms f) := by
  set a0 := f (0, binQuad20)
  set a1 := f (0, binQuad11)
  set a2 := f (0, binQuad02)
  set b0 := f (1, binQuad20)
  set b1 := f (1, binQuad11)
  set b2 := f (1, binQuad02)
  have hev : MvPolynomial.eval f sylvesterPoly22 =
      a0 ^ 2 * b2 ^ 2 - a0 * a1 * b1 * b2 + a0 * a2 * b1 ^ 2 -
      2 * a0 * a2 * b0 * b2 + a1 ^ 2 * b0 * b2 - a1 * a2 * b0 * b1 + a2 ^ 2 * b0 ^ 2 :=
    eval_sylvesterPoly22 f
  rw [hev]
  constructor
  · intro hdet
    by_cases h0 : a0 = 0 ∧ b0 = 0
    · refine ⟨![1, 0], fun h => by have := congr_fun h 0; simp at this, fun i => ?_⟩
      rw [eval_coeffsToForms_22]
      fin_cases i
      · change a0 * 1 ^ 2 + a1 * 1 * 0 + a2 * 0 ^ 2 = 0; simp [h0.1]
      · change b0 * 1 ^ 2 + b1 * 1 * 0 + b2 * 0 ^ 2 = 0; simp [h0.2]
    · by_cases ha0 : a0 ≠ 0
      · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a1 ^ 2 - 4 * a0 * a2) (by norm_num : 0 < 2)
        let r₁ : ℂ := (-a1 + s) / (2 * a0)
        let r₂ : ℂ := (-a1 - s) / (2 * a0)
        have ha1_eq : a1 = -a0 * (r₁ + r₂) := by
          dsimp only [r₁, r₂]; field_simp [ha0]; ring
        have ha2_eq : a2 = a0 * r₁ * r₂ := by
          dsimp only [r₁, r₂]; field_simp [ha0]; linear_combination hs
        have hfac : a0 ^ 2 * (b0 * r₁ ^ 2 + b1 * r₁ + b2) * (b0 * r₂ ^ 2 + b1 * r₂ + b2) = 0 := by
          rw [← hdet, ha1_eq, ha2_eq]; ring
        have hmul0 : (b0 * r₁ ^ 2 + b1 * r₁ + b2) * (b0 * r₂ ^ 2 + b1 * r₂ + b2) = 0 := by
          have : a0 ^ 2 * ((b0 * r₁ ^ 2 + b1 * r₁ + b2) * (b0 * r₂ ^ 2 + b1 * r₂ + b2)) = 0 := by
            linear_combination hfac
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 ha0)
        rcases mul_eq_zero.mp hmul0 with hr1 | hr2
        · refine ⟨![r₁, 1], fun h => by have := congr_fun h 1; simp at this, fun i => ?_⟩
          rw [eval_coeffsToForms_22]
          fin_cases i
          · change a0 * r₁ ^ 2 + a1 * r₁ * 1 + a2 * 1 ^ 2 = 0
            rw [ha1_eq, ha2_eq]; ring
          · change b0 * r₁ ^ 2 + b1 * r₁ * 1 + b2 * 1 ^ 2 = 0
            linear_combination hr1
        · refine ⟨![r₂, 1], fun h => by have := congr_fun h 1; simp at this, fun i => ?_⟩
          rw [eval_coeffsToForms_22]
          fin_cases i
          · change a0 * r₂ ^ 2 + a1 * r₂ * 1 + a2 * 1 ^ 2 = 0
            rw [ha1_eq, ha2_eq]; ring
          · change b0 * r₂ ^ 2 + b1 * r₂ * 1 + b2 * 1 ^ 2 = 0
            linear_combination hr2
      · push Not at ha0
        have hb0 : b0 ≠ 0 := fun h => h0 ⟨ha0, h⟩
        obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (b1 ^ 2 - 4 * b0 * b2) (by norm_num : 0 < 2)
        let r₁ : ℂ := (-b1 + s) / (2 * b0)
        let r₂ : ℂ := (-b1 - s) / (2 * b0)
        have hb1_eq : b1 = -b0 * (r₁ + r₂) := by
          dsimp only [r₁, r₂]; field_simp [hb0]; ring
        have hb2_eq : b2 = b0 * r₁ * r₂ := by
          dsimp only [r₁, r₂]; field_simp [hb0]; linear_combination hs
        have hfac : b0 ^ 2 * (a0 * r₁ ^ 2 + a1 * r₁ + a2) * (a0 * r₂ ^ 2 + a1 * r₂ + a2) = 0 := by
          rw [← hdet, hb1_eq, hb2_eq]; ring
        have hmul0 : (a0 * r₁ ^ 2 + a1 * r₁ + a2) * (a0 * r₂ ^ 2 + a1 * r₂ + a2) = 0 := by
          have : b0 ^ 2 * ((a0 * r₁ ^ 2 + a1 * r₁ + a2) * (a0 * r₂ ^ 2 + a1 * r₂ + a2)) = 0 := by
            linear_combination hfac
          exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 hb0)
        rcases mul_eq_zero.mp hmul0 with hr1 | hr2
        · refine ⟨![r₁, 1], fun h => by have := congr_fun h 1; simp at this, fun i => ?_⟩
          rw [eval_coeffsToForms_22]
          fin_cases i
          · change a0 * r₁ ^ 2 + a1 * r₁ * 1 + a2 * 1 ^ 2 = 0; linear_combination hr1
          · change b0 * r₁ ^ 2 + b1 * r₁ * 1 + b2 * 1 ^ 2 = 0; rw [hb1_eq, hb2_eq]; ring
        · refine ⟨![r₂, 1], fun h => by have := congr_fun h 1; simp at this, fun i => ?_⟩
          rw [eval_coeffsToForms_22]
          fin_cases i
          · change a0 * r₂ ^ 2 + a1 * r₂ * 1 + a2 * 1 ^ 2 = 0; linear_combination hr2
          · change b0 * r₂ ^ 2 + b1 * r₂ * 1 + b2 * 1 ^ 2 = 0; rw [hb1_eq, hb2_eq]; ring
  · rintro ⟨x, hx, hfx⟩
    have hP : a0 * x 0 ^ 2 + a1 * x 0 * x 1 + a2 * x 1 ^ 2 = 0 := by
      simpa [eval_coeffsToForms_22] using hfx 0
    have hQ : b0 * x 0 ^ 2 + b1 * x 0 * x 1 + b2 * x 1 ^ 2 = 0 := by
      simpa [eval_coeffsToForms_22] using hfx 1
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := by
        intro hx0; apply hx; funext j; fin_cases j <;> assumption
      rw [hx1] at hP hQ
      have ha0 : a0 = 0 := (mul_eq_zero.mp (by linear_combination hP)).resolve_right (pow_ne_zero 2 hx0)
      have hb0 : b0 = 0 := (mul_eq_zero.mp (by linear_combination hQ)).resolve_right (pow_ne_zero 2 hx0)
      rw [ha0, hb0]; ring
    · let t : ℂ := x 0 / x 1
      have ha2 : a2 = -(a0 * t ^ 2 + a1 * t) := by
        dsimp only [t]; field_simp [hx1]; linear_combination hP
      have hb2 : b2 = -(b0 * t ^ 2 + b1 * t) := by
        dsimp only [t]; field_simp [hx1]; linear_combination hQ
      rw [ha2, hb2]; ring

/-- Weighted-degree helper: if every monomial of `p * q` has weight `2`, then `p` and `q` are
themselves weight-homogeneous with weights summing to `2`. -/
private lemma weighted_homog_of_mul {σ : Type*} [DecidableEq σ] (w : σ → ℕ)
    {p q : MvPolynomial σ ℂ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hmul : ∀ m ∈ (p * q).support, m.sum (fun v e => e * w v) = 2) :
    ∃ d₁ d₂ : ℕ, d₁ + d₂ = 2 ∧
      (∀ m ∈ p.support, m.sum (fun v e => e * w v) = d₁) ∧
      (∀ m ∈ q.support, m.sum (fun v e => e * w v) = d₂) := by
  let wt : (σ →₀ ℕ) → ℕ := fun m => m.sum (fun v e => e * w v)
  let φ : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial (MvPolynomial σ ℂ) :=
    MvPolynomial.aeval fun v => Polynomial.C (MvPolynomial.X v) * Polynomial.X ^ w v
  have hφ_coeff : ∀ (r : MvPolynomial σ ℂ) (k : ℕ),
      (φ r).coeff k = ∑ m ∈ r.support.filter (fun m => wt m = k),
        MvPolynomial.monomial m (r.coeff m) := by
    intro r k
    conv_lhs => rw [r.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    have hmon : ∀ m : σ →₀ ℕ,
        φ (MvPolynomial.monomial m (r.coeff m)) =
          Polynomial.C (MvPolynomial.monomial m (r.coeff m)) * Polynomial.X ^ wt m := by
      intro m
      rw [MvPolynomial.aeval_monomial]
      have hprod : m.prod (fun v e => (Polynomial.C (MvPolynomial.X v : MvPolynomial σ ℂ) * Polynomial.X ^ w v) ^ e) =
          Polynomial.C (m.prod fun v e => (MvPolynomial.X v : MvPolynomial σ ℂ) ^ e) * Polynomial.X ^ wt m := by
        simp only [Finsupp.prod, mul_pow, ← pow_mul, Finset.prod_mul_distrib, map_prod, map_pow]
        congr 1
        dsimp only [wt]
        rw [Finsupp.sum, Finset.prod_pow_eq_pow_sum]
        congr 1; refine Finset.sum_congr rfl fun v _ => mul_comm _ _
      rw [hprod]
      have halg : algebraMap ℂ (Polynomial (MvPolynomial σ ℂ)) (r.coeff m) =
          Polynomial.C (MvPolynomial.C (r.coeff m)) := rfl
      rw [halg, ← mul_assoc, ← Polynomial.C_mul, MvPolynomial.monomial_eq]
    simp_rw [hmon, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => by
      by_cases h : wt m = k
      · rw [ite_eq_left h.symm, ite_eq_left h]
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]
  have hφ_coeff_single : ∀ (r : MvPolynomial σ ℂ) (m : σ →₀ ℕ),
      m ∈ r.support → ((φ r).coeff (wt m)).coeff m = r.coeff m := by
    intro r m hm
    rw [hφ_coeff, MvPolynomial.coeff_sum]
    have hmem_filt : m ∈ r.support.filter (fun x => wt x = wt m) := Finset.mem_filter.mpr ⟨hm, rfl⟩
    rw [Finset.sum_eq_single_of_mem m hmem_filt]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro m' _ hne; rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
  have hφ_ne : ∀ r : MvPolynomial σ ℂ, r ≠ 0 → φ r ≠ 0 := by
    intro r hr h0
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hr
    have hc := congr_arg (fun P => (P.coeff (wt m)).coeff m) h0
    rw [Polynomial.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hφ_coeff_single r m hm] at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  have hφ_pq : φ (p * q) = Polynomial.C (p * q) * Polynomial.X ^ 2 := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
    rw [hφ_coeff, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hk
    · subst hk
      have hfilt : (p * q).support.filter (fun m => wt m = 2) = (p * q).support :=
        Finset.filter_true_of_mem hmul
      rw [hfilt, ← (p * q).as_sum]
    · have hfilt : (p * q).support.filter (fun m => wt m = k) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m hm; exact fun h => hk (h.symm.trans (hmul m hm))
      rw [hfilt, Finset.sum_empty]
  have hφ_mul : φ p * φ q = Polynomial.C (p * q) * Polynomial.X ^ 2 := by
    rw [← map_mul, hφ_pq]
  have hdeg_pq : (φ p * φ q).natDegree = 2 := by
    rw [hφ_mul, Polynomial.natDegree_C_mul_X_pow 2 (p * q) (mul_ne_zero hp hq)]
  have hdeg_add : (φ p).natDegree + (φ q).natDegree = 2 := by
    rw [← Polynomial.natDegree_mul (hφ_ne p hp) (hφ_ne q hq), hdeg_pq]
  have htr_pq : (φ p * φ q).natTrailingDegree = 2 := by
    rw [hφ_mul, Polynomial.natTrailingDegree_mul (Polynomial.C_ne_zero.mpr (mul_ne_zero hp hq))
      (pow_ne_zero 2 Polynomial.X_ne_zero), Polynomial.natTrailingDegree_C,
      Polynomial.natTrailingDegree_X_pow, zero_add]
  have htr_add : (φ p).natTrailingDegree + (φ q).natTrailingDegree = 2 := by
    rw [← Polynomial.natTrailingDegree_mul (hφ_ne p hp) (hφ_ne q hq), htr_pq]
  have hle_p : (φ p).natTrailingDegree ≤ (φ p).natDegree := Polynomial.natTrailingDegree_le_natDegree _
  have hle_q : (φ q).natTrailingDegree ≤ (φ q).natDegree := Polynomial.natTrailingDegree_le_natDegree _
  have heq_p : (φ p).natTrailingDegree = (φ p).natDegree := by omega
  have heq_q : (φ q).natTrailingDegree = (φ q).natDegree := by omega
  refine ⟨(φ p).natDegree, (φ q).natDegree, hdeg_add, ?_, ?_⟩
  · intro m hm
    have hcoeff_ne : (φ p).coeff (wt m) ≠ 0 := by
      intro h0
      have hc := congr_arg (fun r => r.coeff m) h0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hφ_coeff_single p m hm] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc
    have h1 : wt m ≤ (φ p).natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have h2 : (φ p).natTrailingDegree ≤ wt m := Polynomial.natTrailingDegree_le_of_ne_zero hcoeff_ne
    change wt m = (φ p).natDegree
    omega
  · intro m hm
    have hcoeff_ne : (φ q).coeff (wt m) ≠ 0 := by
      intro h0
      have hc := congr_arg (fun r => r.coeff m) h0
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hφ_coeff_single q m hm] at hc
      exact MvPolynomial.mem_support_iff.mp hm hc
    have h1 : wt m ≤ (φ q).natDegree := Polynomial.le_natDegree_of_ne_zero hcoeff_ne
    have h2 : (φ q).natTrailingDegree ≤ wt m := Polynomial.natTrailingDegree_le_of_ne_zero hcoeff_ne
    change wt m = (φ q).natDegree
    omega

/-- Irreducibility of the 4×4 Sylvester resultant `sylvesterPoly22`. -/
theorem irreducible_sylvesterPoly22 : Irreducible sylvesterPoly22 := by
  have hne : sylvesterPoly22 ≠ 0 := by
    intro h0
    let f : CoeffIdx 2 2 → ℂ := fun p =>
      if p = (0, binQuad20) ∨ p = (1, binQuad02) then 1 else 0
    have hev := congr_arg (MvPolynomial.eval f) h0
    rw [map_zero, eval_sylvesterPoly22] at hev
    simp [f, binQuad20_ne_02, binQuad11_ne_02, binQuad20_ne_11.symm, binQuad20_ne_02.symm] at hev
  have hnotunit : ¬ IsUnit sylvesterPoly22 := by
    intro hu
    rcases hu.exists_right_inv with ⟨u, hu_eq⟩
    have h0 := congr_arg (MvPolynomial.eval fun _ : CoeffIdx 2 2 => (0 : ℂ)) hu_eq
    rw [map_mul, eval_sylvesterPoly22, map_one] at h0
    norm_num at h0
  refine ⟨hnotunit, fun p q hpq => ?_⟩
  have hp_ne : p ≠ 0 := fun h => hne (by rw [hpq, h, zero_mul])
  have hq_ne : q ≠ 0 := fun h => hne (by rw [hpq, h, mul_zero])
  let wA : CoeffIdx 2 2 → ℕ := fun v => if v.1 = 0 then 1 else 0
  let wB : CoeffIdx 2 2 → ℕ := fun v => if v.1 = 1 then 1 else 0
  have hwtA : ∀ m ∈ (p * q).support, m.sum (fun v e => e * wA v) = 2 := by
    intro m hm
    rw [← hpq] at hm
    have hhom : MvPolynomial.IsWeightedHomogeneous wA sylvesterPoly22 2 := by
      unfold sylvesterPoly22
      have ha : ∀ u : MonoIdx 2 2, MvPolynomial.IsWeightedHomogeneous wA
          (MvPolynomial.X ((0 : Fin 2), u) : UnivRing 2 2) 1 :=
        fun u => MvPolynomial.isWeightedHomogeneous_X ℂ wA ((0 : Fin 2), u)
      have hb : ∀ u : MonoIdx 2 2, MvPolynomial.IsWeightedHomogeneous wA
          (MvPolynomial.X ((1 : Fin 2), u) : UnivRing 2 2) 0 :=
        fun u => MvPolynomial.isWeightedHomogeneous_X ℂ wA ((1 : Fin 2), u)
      have h2C : MvPolynomial.IsWeightedHomogeneous wA (2 : UnivRing 2 2) 0 :=
        MvPolynomial.isWeightedHomogeneous_C wA (2 : ℂ)
      have t1 := ((ha binQuad20).pow 2).mul ((hb binQuad02).pow 2)
      have t2 := (((ha binQuad20).mul (ha binQuad11)).mul (hb binQuad11)).mul (hb binQuad02)
      have t3 := ((ha binQuad20).mul (ha binQuad02)).mul ((hb binQuad11).pow 2)
      have t4 := (((h2C.mul (ha binQuad20)).mul (ha binQuad02)).mul (hb binQuad20)).mul (hb binQuad02)
      have t5 := (((ha binQuad11).pow 2).mul (hb binQuad20)).mul (hb binQuad02)
      have t6 := (((ha binQuad11).mul (ha binQuad02)).mul (hb binQuad20)).mul (hb binQuad11)
      have t7 := ((ha binQuad02).pow 2).mul ((hb binQuad20).pow 2)
      exact (((((t1.sub t2).add t3).sub t4).add t5).sub t6).add t7
    have := hhom (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, smul_eq_mul] using this
  have hwtB : ∀ m ∈ (p * q).support, m.sum (fun v e => e * wB v) = 2 := by
    intro m hm
    rw [← hpq] at hm
    have hhom : MvPolynomial.IsWeightedHomogeneous wB sylvesterPoly22 2 := by
      unfold sylvesterPoly22
      have ha : ∀ u : MonoIdx 2 2, MvPolynomial.IsWeightedHomogeneous wB
          (MvPolynomial.X ((0 : Fin 2), u) : UnivRing 2 2) 0 :=
        fun u => MvPolynomial.isWeightedHomogeneous_X ℂ wB ((0 : Fin 2), u)
      have hb : ∀ u : MonoIdx 2 2, MvPolynomial.IsWeightedHomogeneous wB
          (MvPolynomial.X ((1 : Fin 2), u) : UnivRing 2 2) 1 :=
        fun u => MvPolynomial.isWeightedHomogeneous_X ℂ wB ((1 : Fin 2), u)
      have h2C : MvPolynomial.IsWeightedHomogeneous wB (2 : UnivRing 2 2) 0 :=
        MvPolynomial.isWeightedHomogeneous_C wB (2 : ℂ)
      have t1 := ((ha binQuad20).pow 2).mul ((hb binQuad02).pow 2)
      have t2 := (((ha binQuad20).mul (ha binQuad11)).mul (hb binQuad11)).mul (hb binQuad02)
      have t3 := ((ha binQuad20).mul (ha binQuad02)).mul ((hb binQuad11).pow 2)
      have t4 := (((h2C.mul (ha binQuad20)).mul (ha binQuad02)).mul (hb binQuad20)).mul (hb binQuad02)
      have t5 := (((ha binQuad11).pow 2).mul (hb binQuad20)).mul (hb binQuad02)
      have t6 := (((ha binQuad11).mul (ha binQuad02)).mul (hb binQuad20)).mul (hb binQuad11)
      have t7 := ((ha binQuad02).pow 2).mul ((hb binQuad20).pow 2)
      exact (((((t1.sub t2).add t3).sub t4).add t5).sub t6).add t7
    have := hhom (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, smul_eq_mul] using this
  obtain ⟨d₁, d₂, hd_sum, hpA, hqA⟩ := weighted_homog_of_mul wA hp_ne hq_ne hwtA
  obtain ⟨e₁, e₂, he_sum, hpB, hqB⟩ := weighted_homog_of_mul wB hp_ne hq_ne hwtB
  have hunit_of_degA0 : ∀ r s : UnivRing 2 2, sylvesterPoly22 = r * s → r ≠ 0 →
      (∀ m ∈ r.support, m.sum (fun v e => e * wA v) = 0) → IsUnit r := by
    intro r s hrs hr_ne hrA
    let evA : (MonoIdx 2 2 → ℂ) → (UnivRing 2 2 →ₐ[ℂ] UnivRing 2 2) := fun c =>
      MvPolynomial.aeval fun v => if v.1 = 0 then MvPolynomial.C (c v.2) else MvPolynomial.X v
    have hev_fix : ∀ c : MonoIdx 2 2 → ℂ, evA c r = r := by
      intro c
      conv_lhs => rw [r.as_sum]
      rw [map_sum]
      conv_rhs => rw [r.as_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.aeval_monomial]
      have hprod : m.prod (fun v e => (if v.1 = 0 then MvPolynomial.C (c v.2) else MvPolynomial.X v) ^ e) =
          m.prod fun v e => MvPolynomial.X v ^ e := by
        refine Finset.prod_congr rfl fun v hv => ?_
        have hve : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hv1 : v.1 ≠ 0 := by
          intro h0
          have hle : m v * wA v ≤ m.sum (fun x e => e * wA x) :=
            Finset.single_le_sum (f := fun x => m x * wA x) (fun _ _ => Nat.zero_le _) hv
          rw [hrA m hm] at hle
          simp [wA, h0] at hle
          exact hve hle
        dsimp only; rw [ite_eq_right hv1]
      rw [hprod, MvPolynomial.algebraMap_eq, ← MvPolynomial.monomial_eq]
    let c20 : MonoIdx 2 2 → ℂ := fun u => if u = binQuad20 then 1 else 0
    let c02 : MonoIdx 2 2 → ℂ := fun u => if u = binQuad02 then 1 else 0
    have h1 : evA c20 sylvesterPoly22 = MvPolynomial.X ((1 : Fin 2), binQuad02) ^ 2 := by
      simp [evA, sylvesterPoly22, c20, binQuad20_ne_11.symm, binQuad20_ne_02.symm]
    have h2 : evA c02 sylvesterPoly22 = MvPolynomial.X ((1 : Fin 2), binQuad20) ^ 2 := by
      simp [evA, sylvesterPoly22, c02, binQuad20_ne_02, binQuad11_ne_02]
    have hd1 : r ∣ MvPolynomial.X ((1 : Fin 2), binQuad02) ^ 2 :=
      ⟨evA c20 s, by rw [← h1, hrs, map_mul, hev_fix]⟩
    have hd2 : r ∣ MvPolynomial.X ((1 : Fin 2), binQuad20) ^ 2 :=
      ⟨evA c02 s, by rw [← h2, hrs, map_mul, hev_fix]⟩
    have hdeg0 : ∀ v : CoeffIdx 2 2, MvPolynomial.degreeOf v r = 0 := by
      intro v
      rcases hd1 with ⟨s1, hs1⟩
      rcases hd2 with ⟨s2, hs2⟩
      have hs1_ne : s1 ≠ 0 := fun h => by
        rw [h, mul_zero] at hs1
        have := congr_arg (MvPolynomial.eval fun _ => (1 : ℂ)) hs1
        simp at this
      have hs2_ne : s2 ≠ 0 := fun h => by
        rw [h, mul_zero] at hs2
        have := congr_arg (MvPolynomial.eval fun _ => (1 : ℂ)) hs2
        simp at this
      have hle1 : MvPolynomial.degreeOf v r ≤
          MvPolynomial.degreeOf v ((MvPolynomial.X ((1 : Fin 2), binQuad02) : UnivRing 2 2) ^ 2) := by
        rw [hs1, MvPolynomial.degreeOf_mul_eq hr_ne hs1_ne]; omega
      have hle2 : MvPolynomial.degreeOf v r ≤
          MvPolynomial.degreeOf v ((MvPolynomial.X ((1 : Fin 2), binQuad20) : UnivRing 2 2) ^ 2) := by
        rw [hs2, MvPolynomial.degreeOf_mul_eq hr_ne hs2_ne]; omega
      by_cases hv : v = (1, binQuad02)
      · subst hv
        have h0 : MvPolynomial.degreeOf ((1 : Fin 2), binQuad02)
            ((MvPolynomial.X ((1 : Fin 2), binQuad20) : UnivRing 2 2) ^ 2) = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun m hm => ?_
          have hpow : (MvPolynomial.X ((1 : Fin 2), binQuad20) : UnivRing 2 2) ^ 2 =
              MvPolynomial.monomial (Finsupp.single ((1 : Fin 2), binQuad20) 2) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          rw [hpow] at hm
          have hmeq : m = Finsupp.single ((1 : Fin 2), binQuad20) 2 :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
          subst hmeq
          simp [binQuad20_ne_02]
        omega
      · have h0 : MvPolynomial.degreeOf v
            ((MvPolynomial.X ((1 : Fin 2), binQuad02) : UnivRing 2 2) ^ 2) = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun m hm => ?_
          have hpow : (MvPolynomial.X ((1 : Fin 2), binQuad02) : UnivRing 2 2) ^ 2 =
              MvPolynomial.monomial (Finsupp.single ((1 : Fin 2), binQuad02) 2) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          rw [hpow] at hm
          have hmeq : m = Finsupp.single ((1 : Fin 2), binQuad02) 2 :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
          subst hmeq
          simp [Ne.symm hv]
        omega
    have hC : r = MvPolynomial.C (r.coeff 0) := by
      conv_lhs => rw [r.as_sum]
      have hsupp : r.support = {0} := by
        ext m; simp only [Finset.mem_singleton]
        constructor
        · intro hm
          apply Finsupp.ext; intro v
          have hle := le_degreeOf_of_mem_support v hm
          rw [hdeg0 v] at hle
          simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        · rintro rfl
          obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hr_ne
          have hm0 : m = 0 := by
            apply Finsupp.ext; intro v
            have hle := le_degreeOf_of_mem_support v hm
            rw [hdeg0 v] at hle
            simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          rwa [← hm0]
      rw [hsupp, Finset.sum_singleton, MvPolynomial.monomial_zero']
    have hc_ne : r.coeff 0 ≠ 0 := fun h => hr_ne (by rw [hC, h, map_zero])
    rw [hC]
    exact (IsUnit.mk0 _ hc_ne).map MvPolynomial.C
  have hunit_of_degB0 : ∀ r s : UnivRing 2 2, sylvesterPoly22 = r * s → r ≠ 0 →
      (∀ m ∈ r.support, m.sum (fun v e => e * wB v) = 0) → IsUnit r := by
    intro r s hrs hr_ne hrB
    let evB : (MonoIdx 2 2 → ℂ) → (UnivRing 2 2 →ₐ[ℂ] UnivRing 2 2) := fun c =>
      MvPolynomial.aeval fun v => if v.1 = 1 then MvPolynomial.C (c v.2) else MvPolynomial.X v
    have hev_fix : ∀ c : MonoIdx 2 2 → ℂ, evB c r = r := by
      intro c
      conv_lhs => rw [r.as_sum]
      rw [map_sum]
      conv_rhs => rw [r.as_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.aeval_monomial]
      have hprod : m.prod (fun v e => (if v.1 = 1 then MvPolynomial.C (c v.2) else MvPolynomial.X v) ^ e) =
          m.prod fun v e => MvPolynomial.X v ^ e := by
        refine Finset.prod_congr rfl fun v hv => ?_
        have hve : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hv1 : v.1 ≠ 1 := by
          intro h1
          have hle : m v * wB v ≤ m.sum (fun x e => e * wB x) :=
            Finset.single_le_sum (f := fun x => m x * wB x) (fun _ _ => Nat.zero_le _) hv
          rw [hrB m hm] at hle
          simp [wB, h1] at hle
          exact hve hle
        dsimp only; rw [ite_eq_right hv1]
      rw [hprod, MvPolynomial.algebraMap_eq, ← MvPolynomial.monomial_eq]
    let c20 : MonoIdx 2 2 → ℂ := fun u => if u = binQuad20 then 1 else 0
    let c02 : MonoIdx 2 2 → ℂ := fun u => if u = binQuad02 then 1 else 0
    have h1 : evB c20 sylvesterPoly22 = MvPolynomial.X ((0 : Fin 2), binQuad02) ^ 2 := by
      simp [evB, sylvesterPoly22, c20, binQuad20_ne_11.symm, binQuad20_ne_02.symm]
    have h2 : evB c02 sylvesterPoly22 = MvPolynomial.X ((0 : Fin 2), binQuad20) ^ 2 := by
      simp [evB, sylvesterPoly22, c02, binQuad20_ne_02, binQuad11_ne_02]
    have hd1 : r ∣ MvPolynomial.X ((0 : Fin 2), binQuad02) ^ 2 :=
      ⟨evB c20 s, by rw [← h1, hrs, map_mul, hev_fix]⟩
    have hd2 : r ∣ MvPolynomial.X ((0 : Fin 2), binQuad20) ^ 2 :=
      ⟨evB c02 s, by rw [← h2, hrs, map_mul, hev_fix]⟩
    have hdeg0 : ∀ v : CoeffIdx 2 2, MvPolynomial.degreeOf v r = 0 := by
      intro v
      rcases hd1 with ⟨s1, hs1⟩
      rcases hd2 with ⟨s2, hs2⟩
      have hs1_ne : s1 ≠ 0 := fun h => by
        rw [h, mul_zero] at hs1
        have := congr_arg (MvPolynomial.eval fun _ => (1 : ℂ)) hs1
        simp at this
      have hs2_ne : s2 ≠ 0 := fun h => by
        rw [h, mul_zero] at hs2
        have := congr_arg (MvPolynomial.eval fun _ => (1 : ℂ)) hs2
        simp at this
      have hle1 : MvPolynomial.degreeOf v r ≤
          MvPolynomial.degreeOf v ((MvPolynomial.X ((0 : Fin 2), binQuad02) : UnivRing 2 2) ^ 2) := by
        rw [hs1, MvPolynomial.degreeOf_mul_eq hr_ne hs1_ne]; omega
      have hle2 : MvPolynomial.degreeOf v r ≤
          MvPolynomial.degreeOf v ((MvPolynomial.X ((0 : Fin 2), binQuad20) : UnivRing 2 2) ^ 2) := by
        rw [hs2, MvPolynomial.degreeOf_mul_eq hr_ne hs2_ne]; omega
      by_cases hv : v = (0, binQuad02)
      · subst hv
        have h0 : MvPolynomial.degreeOf ((0 : Fin 2), binQuad02)
            ((MvPolynomial.X ((0 : Fin 2), binQuad20) : UnivRing 2 2) ^ 2) = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun m hm => ?_
          have hpow : (MvPolynomial.X ((0 : Fin 2), binQuad20) : UnivRing 2 2) ^ 2 =
              MvPolynomial.monomial (Finsupp.single ((0 : Fin 2), binQuad20) 2) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          rw [hpow] at hm
          have hmeq : m = Finsupp.single ((0 : Fin 2), binQuad20) 2 :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
          subst hmeq
          simp [binQuad20_ne_02]
        omega
      · have h0 : MvPolynomial.degreeOf v
            ((MvPolynomial.X ((0 : Fin 2), binQuad02) : UnivRing 2 2) ^ 2) = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          apply Nat.eq_zero_of_le_zero
          refine Finset.sup_le fun m hm => ?_
          have hpow : (MvPolynomial.X ((0 : Fin 2), binQuad02) : UnivRing 2 2) ^ 2 =
              MvPolynomial.monomial (Finsupp.single ((0 : Fin 2), binQuad02) 2) 1 := by
            rw [MvPolynomial.X_pow_eq_monomial]
          rw [hpow] at hm
          have hmeq : m = Finsupp.single ((0 : Fin 2), binQuad02) 2 :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
          subst hmeq
          simp [Ne.symm hv]
        omega
    have hC : r = MvPolynomial.C (r.coeff 0) := by
      conv_lhs => rw [r.as_sum]
      have hsupp : r.support = {0} := by
        ext m; simp only [Finset.mem_singleton]
        constructor
        · intro hm
          apply Finsupp.ext; intro v
          have hle := le_degreeOf_of_mem_support v hm
          rw [hdeg0 v] at hle
          simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
        · rintro rfl
          obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hr_ne
          have hm0 : m = 0 := by
            apply Finsupp.ext; intro v
            have hle := le_degreeOf_of_mem_support v hm
            rw [hdeg0 v] at hle
            simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
          rwa [← hm0]
      rw [hsupp, Finset.sum_singleton, MvPolynomial.monomial_zero']
    have hc_ne : r.coeff 0 ≠ 0 := fun h => hr_ne (by rw [hC, h, map_zero])
    rw [hC]
    exact (IsUnit.mk0 _ hc_ne).map MvPolynomial.C
  by_cases hd1 : d₁ = 0
  · exact Or.inl (hunit_of_degA0 p q hpq hp_ne (by simpa [hd1] using hpA))
  by_cases hd2 : d₂ = 0
  · exact Or.inr (hunit_of_degA0 q p (by rw [hpq, mul_comm]) hq_ne (by simpa [hd2] using hqA))
  by_cases he1 : e₁ = 0
  · exact Or.inl (hunit_of_degB0 p q hpq hp_ne (by simpa [he1] using hpB))
  by_cases he2 : e₂ = 0
  · exact Or.inr (hunit_of_degB0 q p (by rw [hpq, mul_comm]) hq_ne (by simpa [he2] using hqB))
  exfalso
  have hd1' : d₁ = 1 := by omega
  have hd2' : d₂ = 1 := by omega
  have he1' : e₁ = 1 := by omega
  have he2' : e₂ = 1 := by omega
  have hbilin : ∀ r : UnivRing 2 2,
      (∀ m ∈ r.support, m.sum (fun v e => e * wA v) = 1) →
      (∀ m ∈ r.support, m.sum (fun v e => e * wB v) = 1) →
      r = ∑ u : MonoIdx 2 2, ∑ v : MonoIdx 2 2,
        MvPolynomial.C (r.coeff (Finsupp.single ((0 : Fin 2), u) 1 +
          Finsupp.single ((1 : Fin 2), v) 1)) *
          MvPolynomial.X ((0 : Fin 2), u) * MvPolynomial.X ((1 : Fin 2), v) := by
    intro r hrA hrB
    conv_lhs => rw [r.as_sum]
    have hsupp_sub : r.support ⊆
        (Finset.univ ×ˢ Finset.univ : Finset (MonoIdx 2 2 × MonoIdx 2 2)).image
          (fun uv => Finsupp.single ((0 : Fin 2), uv.1) 1 + Finsupp.single ((1 : Fin 2), uv.2) 1) := by
      intro m hm
      have hA := hrA m hm
      have hB := hrB m hm
      have hsumA : ∑ u : MonoIdx 2 2, m ((0 : Fin 2), u) = 1 := by
        calc ∑ u : MonoIdx 2 2, m ((0 : Fin 2), u)
            = m.sum (fun v e => e * wA v) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Fintype.sum_prod_type, Fin.sum_univ_two]
              simp [wA]
          _ = 1 := hA
      have hsumB : ∑ v : MonoIdx 2 2, m ((1 : Fin 2), v) = 1 := by
        calc ∑ v : MonoIdx 2 2, m ((1 : Fin 2), v)
            = m.sum (fun v e => e * wB v) := by
              rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Fintype.sum_prod_type, Fin.sum_univ_two]
              simp [wB]
          _ = 1 := hB
      obtain ⟨u0, _, hu0⟩ : ∃ u0 ∈ (Finset.univ : Finset (MonoIdx 2 2)), m ((0 : Fin 2), u0) ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by omega)
      obtain ⟨v0, _, hv0⟩ : ∃ v0 ∈ (Finset.univ : Finset (MonoIdx 2 2)), m ((1 : Fin 2), v0) ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by omega)
      have hu0_eq : m ((0 : Fin 2), u0) = 1 := by
        have hle := Finset.single_le_sum (f := fun u => m ((0 : Fin 2), u))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u0)
        omega
      have hv0_eq : m ((1 : Fin 2), v0) = 1 := by
        have hle := Finset.single_le_sum (f := fun v => m ((1 : Fin 2), v))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ v0)
        omega
      refine Finset.mem_image.mpr ⟨(u0, v0), Finset.mem_univ _, ?_⟩
      apply Finsupp.ext; rintro ⟨i, u⟩
      fin_cases i
      · simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hu : u = u0
        · subst hu; simp [hu0_eq]
        · have hzero : m ((0 : Fin 2), u) = 0 := by
            have hle := Finset.add_le_sum (f := fun x => m ((0 : Fin 2), x))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ u) (Finset.mem_univ u0) hu
            omega
          simp [hzero, Ne.symm hu]
      · simp only [Finsupp.add_apply, Finsupp.single_apply]
        by_cases hv : u = v0
        · subst hv; simp [hv0_eq]
        · have hzero : m ((1 : Fin 2), u) = 0 := by
            have hle := Finset.add_le_sum (f := fun x => m ((1 : Fin 2), x))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ u) (Finset.mem_univ v0) hv
            omega
          simp [hzero, Ne.symm hv]
    rw [Finset.sum_subset hsupp_sub (fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, MvPolynomial.monomial_zero])]
    rw [Finset.sum_image (by
      rintro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ h
      have hA := DFunLike.congr_fun h ((0 : Fin 2), u1)
      have hB := DFunLike.congr_fun h ((1 : Fin 2), v1)
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hA hB
      have hu : u1 = u2 := by
        by_contra hne; simp [Ne.symm hne] at hA
      have hv : v1 = v2 := by
        by_contra hne; simp [Ne.symm hne] at hB
      exact Prod.ext hu hv)]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp [mul_assoc]
  let c : MonoIdx 2 2 → MonoIdx 2 2 → ℂ := fun u v =>
    p.coeff (Finsupp.single ((0 : Fin 2), u) 1 + Finsupp.single ((1 : Fin 2), v) 1)
  let d : MonoIdx 2 2 → MonoIdx 2 2 → ℂ := fun u v =>
    q.coeff (Finsupp.single ((0 : Fin 2), u) 1 + Finsupp.single ((1 : Fin 2), v) 1)
  have hp_eq := hbilin p (by simpa [hd1'] using hpA) (by simpa [he1'] using hpB)
  have hq_eq := hbilin q (by simpa [hd2'] using hqA) (by simpa [he2'] using hqB)
  have heval_eq : ∀ (a0 a1 a2 b0 b1 b2 : ℂ),
      ((c binQuad20 binQuad20 * a0 * b0 + c binQuad20 binQuad11 * a0 * b1 + c binQuad20 binQuad02 * a0 * b2) +
       (c binQuad11 binQuad20 * a1 * b0 + c binQuad11 binQuad11 * a1 * b1 + c binQuad11 binQuad02 * a1 * b2) +
       (c binQuad02 binQuad20 * a2 * b0 + c binQuad02 binQuad11 * a2 * b1 + c binQuad02 binQuad02 * a2 * b2)) *
      ((d binQuad20 binQuad20 * a0 * b0 + d binQuad20 binQuad11 * a0 * b1 + d binQuad20 binQuad02 * a0 * b2) +
       (d binQuad11 binQuad20 * a1 * b0 + d binQuad11 binQuad11 * a1 * b1 + d binQuad11 binQuad02 * a1 * b2) +
       (d binQuad02 binQuad20 * a2 * b0 + d binQuad02 binQuad11 * a2 * b1 + d binQuad02 binQuad02 * a2 * b2)) =
      a0 ^ 2 * b2 ^ 2 - a0 * a1 * b1 * b2 + a0 * a2 * b1 ^ 2 -
      2 * a0 * a2 * b0 * b2 + a1 ^ 2 * b0 * b2 - a1 * a2 * b0 * b1 + a2 ^ 2 * b0 ^ 2 := by
    intro a0 a1 a2 b0 b1 b2
    let f : CoeffIdx 2 2 → ℂ := fun idx =>
      if idx.1 = 0 then
        if idx.2 = binQuad20 then a0 else if idx.2 = binQuad11 then a1 else a2
      else
        if idx.2 = binQuad20 then b0 else if idx.2 = binQuad11 then b1 else b2
    have h := congr_arg (MvPolynomial.eval f) hpq.symm
    rw [eval_sylvesterPoly22, map_mul, hp_eq, hq_eq] at h
    simp only [sum_binQuad] at h
    simp only [map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, f, ↓reduceIte,
      binQuad20_ne_11.symm, binQuad20_ne_02.symm, binQuad11_ne_02.symm,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at h
    linear_combination h
  have h01 : c binQuad20 binQuad11 * d binQuad20 binQuad11 = 0 := by
    simpa using heval_eq 1 0 0 0 1 0
  have h02 : c binQuad20 binQuad02 * d binQuad20 binQuad02 = 1 := by
    simpa using heval_eq 1 0 0 0 0 1
  have h01_2 : (c binQuad20 binQuad11 + c binQuad20 binQuad02) *
      (d binQuad20 binQuad11 + d binQuad20 binQuad02) = 1 := by
    simpa using heval_eq 1 0 0 0 1 1
  have h01_m : (c binQuad20 binQuad11 - c binQuad20 binQuad02) *
      (d binQuad20 binQuad11 - d binQuad20 binQuad02) = 1 := by
    have := heval_eq 1 0 0 0 1 (-1); linear_combination this
  have hc02_ne : c binQuad20 binQuad02 ≠ 0 := left_ne_zero_of_mul (by rw [h02]; norm_num)
  have hd02_ne : d binQuad20 binQuad02 ≠ 0 := right_ne_zero_of_mul (by rw [h02]; norm_num)
  have hcross0 : c binQuad20 binQuad11 * d binQuad20 binQuad02 +
      c binQuad20 binQuad02 * d binQuad20 binQuad11 = 0 := by
    linear_combination (h01_2 - h01_m) / 2
  have hc01 : c binQuad20 binQuad11 = 0 := by
    rcases mul_eq_zero.mp h01 with hc | hd
    · exact hc
    · rw [hd, mul_zero, add_zero] at hcross0
      exact (mul_eq_zero.mp hcross0).resolve_right hd02_ne
  have hd01 : d binQuad20 binQuad11 = 0 := by
    rw [hc01, zero_mul, zero_add] at hcross0
    exact (mul_eq_zero.mp hcross0).resolve_left hc02_ne
  have h10 : c binQuad11 binQuad20 * d binQuad11 binQuad20 = 0 := by
    simpa using heval_eq 0 1 0 1 0 0
  have h11 : c binQuad11 binQuad11 * d binQuad11 binQuad11 = 0 := by
    simpa using heval_eq 0 1 0 0 1 0
  have h12 : c binQuad11 binQuad02 * d binQuad11 binQuad02 = 0 := by
    simpa using heval_eq 0 1 0 0 0 1
  have h10_12 : (c binQuad11 binQuad20 + c binQuad11 binQuad02) *
      (d binQuad11 binQuad20 + d binQuad11 binQuad02) = 1 := by
    simpa using heval_eq 0 1 0 1 0 1
  have h10_11 : (c binQuad11 binQuad20 + c binQuad11 binQuad11) *
      (d binQuad11 binQuad20 + d binQuad11 binQuad11) = 0 := by
    simpa using heval_eq 0 1 0 1 1 0
  have h11_12 : (c binQuad11 binQuad11 + c binQuad11 binQuad02) *
      (d binQuad11 binQuad11 + d binQuad11 binQuad02) = 0 := by
    simpa using heval_eq 0 1 0 0 1 1
  have hsum1012 : c binQuad11 binQuad20 * d binQuad11 binQuad02 +
      c binQuad11 binQuad02 * d binQuad11 binQuad20 = 1 := by
    linear_combination h10_12 - h10 - h12
  have hsum1011 : c binQuad11 binQuad20 * d binQuad11 binQuad11 +
      c binQuad11 binQuad11 * d binQuad11 binQuad20 = 0 := by
    linear_combination h10_11 - h10 - h11
  have hsum1112 : c binQuad11 binQuad11 * d binQuad11 binQuad02 +
      c binQuad11 binQuad02 * d binQuad11 binQuad11 = 0 := by
    linear_combination h11_12 - h11 - h12
  have hc11_hd11 : c binQuad11 binQuad11 = 0 ∧ d binQuad11 binQuad11 = 0 := by
    rcases mul_eq_zero.mp h10 with hc10 | hd10
    · rw [hc10, zero_mul, zero_add] at hsum1012 hsum1011
      have hd10_ne : d binQuad11 binQuad20 ≠ 0 := right_ne_zero_of_mul (by rw [hsum1012]; norm_num)
      have hc12_ne : c binQuad11 binQuad02 ≠ 0 := left_ne_zero_of_mul (by rw [hsum1012]; norm_num)
      have hc11 : c binQuad11 binQuad11 = 0 := (mul_eq_zero.mp hsum1011).resolve_right hd10_ne
      rw [hc11, zero_mul, zero_add] at hsum1112
      exact ⟨hc11, (mul_eq_zero.mp hsum1112).resolve_left hc12_ne⟩
    · rw [hd10, mul_zero, add_zero] at hsum1012 hsum1011
      have hc10_ne : c binQuad11 binQuad20 ≠ 0 := left_ne_zero_of_mul (by rw [hsum1012]; norm_num)
      have hd12_ne : d binQuad11 binQuad02 ≠ 0 := right_ne_zero_of_mul (by rw [hsum1012]; norm_num)
      have hd11 : d binQuad11 binQuad11 = 0 := (mul_eq_zero.mp hsum1011).resolve_left hc10_ne
      rw [hd11, mul_zero, add_zero] at hsum1112
      exact ⟨(mul_eq_zero.mp hsum1112).resolve_right hd12_ne, hd11⟩
  have hv_plus := heval_eq 1 1 0 0 1 1
  have hv_minus := heval_eq 1 1 0 0 (-1) 1
  rw [hc01, hd01, hc11_hd11.1, hc11_hd11.2] at hv_plus hv_minus
  have hcontra : (0 : ℂ) = -2 := by linear_combination hv_plus - hv_minus
  norm_num at hcontra

/-- **Unconditional universal Macaulay resultant for `n = 2, d = 2`** (4×4 Sylvester determinant). -/
def macaulayResultant_n_two_d_two : MacaulayResultant 2 2 where
  poly := sylvesterPoly22
  isHomogeneous := by
    have hdeg : 2 * 2 ^ (2 - 1) = 4 := by norm_num
    rw [hdeg]
    unfold sylvesterPoly22
    have hX : ∀ v : CoeffIdx 2 2, (MvPolynomial.X v : UnivRing 2 2).IsHomogeneous 1 :=
      fun v => MvPolynomial.isHomogeneous_X ℂ v
    have h2 : (2 : UnivRing 2 2).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ (2 : ℂ)
    have t1 := ((hX (0, binQuad20)).pow 2).mul ((hX (1, binQuad02)).pow 2)
    have t2 := (((hX (0, binQuad20)).mul (hX (0, binQuad11))).mul (hX (1, binQuad11))).mul (hX (1, binQuad02))
    have t3 := ((hX (0, binQuad20)).mul (hX (0, binQuad02))).mul ((hX (1, binQuad11)).pow 2)
    have t4 := (((h2.mul (hX (0, binQuad20))).mul (hX (0, binQuad02))).mul (hX (1, binQuad20))).mul (hX (1, binQuad02))
    have t5 := (((hX (0, binQuad11)).pow 2).mul (hX (1, binQuad20))).mul (hX (1, binQuad02))
    have t6 := (((hX (0, binQuad11)).mul (hX (0, binQuad02))).mul (hX (1, binQuad20))).mul (hX (1, binQuad11))
    have t7 := ((hX (0, binQuad02)).pow 2).mul ((hX (1, binQuad20)).pow 2)
    exact (((((t1.sub t2).add t3).sub t4).add t5).sub t6).add t7
  irreducible := irreducible_sylvesterPoly22
  eval_eq_zero_iff := eval_sylvesterPoly22_eq_zero_iff

end Galuppi
