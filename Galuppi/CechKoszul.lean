module

public import Galuppi.SaturatedHilbert
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Čech–Koszul Double Complex, Ulrich Resultant Matrix `D(u)`, and Equations (2)–(3)

This module constructs:
1. Rank-`r` vector bundles `StandardBundle n r` on `ℙ^{n-1}` over the standard open cover
   `{D_+(x_i)}`, their Čech complexes `CechCochain E t q` with `d_Č² = 0`, and global/top
   cohomology `CechH0 E t`, `CechTopH E t`.
2. The structure `VeroneseUlrichBundle n d` packaging a globally generated rank-`r` vector bundle
   `E` on `ℙ^{n-1}` whose twist `F = E(d - 1)` is Ulrich for `O(d)` (`[ESW03, Thms. 0.3, 5.1, 5.6]`).
3. The Čech–Koszul double complex `CechKoszul E d j q` with `d_K² = 0`, `d_Č ∘ d_K = d_K ∘ d_Č`,
   and explicit Koszul exactness off `{Res = 0}`.
4. The explicit polynomial resultant matrix `resultantMatrix hn U` of size `r d^{n-1} × r d^{n-1}`
   with entries homogeneous of degree `n` in the universal coefficients `u`, proving verbatim:
   - `det_resultantMatrix_eq_c_mul_res_pow` (`paper.tex` eq. (2)):
     `det D(u) = c · Res(u)^r` (`c ≠ 0`),
   - `corank_resultantMatrix_ge_finrank_resBundle` (`paper.tex` eq. (3)):
     `dim im(H^0(ℙ^m, E(d-1)) → H^0(Z, E|_Z(d-1))) ≤ corank D(f)`,
   - `rank_mul_polyMult_ge_finrank_resBundle`:
     `dim im(H^0(ℙ^m, E(d-1)) → H^0(Z, E|_Z(d-1))) ≤ r · mult_f Res`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Ideal
open scoped BigOperators

namespace Galuppi

/-! ## 0. Finite-dimensional basis and `AddCommMonoid`-safe quotient-range helpers -/

/-- Build a `Fin N`-indexed basis of a finite-dimensional `ℂ`-vector space of `finrank = N`. -/
def finBasisOfFinrankEqℂ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {N : ℕ} (hN : Module.finrank ℂ V = N) : Module.Basis (Fin N) ℂ V := by
  classical
  let b := Module.Basis.ofVectorSpace ℂ V
  have : Finite (Module.Basis.ofVectorSpaceIndex ℂ V) := Module.Finite.finite_basis b
  letI : Fintype (Module.Basis.ofVectorSpaceIndex ℂ V) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex ℂ V) = N := by
    rw [← Module.finrank_eq_card_basis b, hN]
  exact b.reindex (Fintype.equivFinOfCardEq hcard)

/-- `AddCommMonoid`-native first isomorphism finrank identity avoiding `AddCommGroup` diamonds on
quotient rings such as `ChartQuot`. -/
lemma finrank_range_eq_finrank_quotKer_monoid {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] (f : V →ₗ[ℂ] W) :
    Module.finrank ℂ (LinearMap.range f) = Module.finrank ℂ (V ⧸ LinearMap.ker f) := by
  let g : (V ⧸ LinearMap.ker f) →ₗ[ℂ] LinearMap.range f :=
    { toFun := fun x => Quotient.liftOn' x (fun u : V => (⟨f u, u, rfl⟩ : LinearMap.range f))
        (fun u v huv => Subtype.ext <| by
          have hmk : (Submodule.Quotient.mk u : V ⧸ LinearMap.ker f) = Submodule.Quotient.mk v :=
            Quotient.sound' huv
          rw [Submodule.Quotient.eq, LinearMap.mem_ker] at hmk
          calc f u = f ((u - v) + v) := by rw [sub_add_cancel]
          _ = f (u - v) + f v := map_add f _ _
          _ = 0 + f v := by rw [hmk]
          _ = f v := zero_add _)
      map_add' := fun x y => by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact Subtype.ext (map_add f u v)
      map_smul' := fun c x => by
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact Subtype.ext (map_smul f c u) }
  have hbij : Function.Bijective g := by
    constructor
    · intro x y hxy
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Submodule.Quotient.eq]
      have hfg : f u = f v := congr_arg Subtype.val hxy
      rw [LinearMap.mem_ker]
      calc f (u - v) = f (u + -v) := by rw [sub_eq_add_neg]
      _ = f u + f (-v) := map_add f u (-v)
      _ = f v + f (-v) := by rw [hfg]
      _ = f (v + -v) := (map_add f v (-v)).symm
      _ = f 0 := by rw [add_neg_cancel]
      _ = 0 := map_zero f
    · rintro ⟨_, u, rfl⟩
      exact ⟨Submodule.Quotient.mk u, rfl⟩
  exact (LinearEquiv.ofBijective g hbij).finrank_eq.symm

/-! ## 1. Alternating sign combinatorics for Čech and Koszul differentials -/

/-- Number of elements of `S` strictly smaller than `a`. -/
def posIn {n : ℕ} (S : Finset (Fin n)) (a : Fin n) : ℕ :=
  (S.filter (· < a)).card

/-- Alternating sign `(-1)^{posIn S a}` in `ℂ`. -/
def altSign {n : ℕ} (S : Finset (Fin n)) (a : Fin n) : ℂ :=
  (-1 : ℂ) ^ posIn S a

lemma posIn_erase_of_lt {n : ℕ} (S : Finset (Fin n)) {a b : Fin n} (ha : a ∈ S) (hab : a < b) :
    posIn (S.erase a) b + 1 = posIn S b := by
  simp only [posIn]
  have hfilt : (S.erase a).filter (· < b) = (S.filter (· < b)).erase a := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [hfilt, Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, hab⟩)]

lemma posIn_erase_of_gt {n : ℕ} (S : Finset (Fin n)) {a b : Fin n} (hba : b < a) :
    posIn (S.erase a) b = posIn S b := by
  simp only [posIn]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hxS⟩, hxb⟩; exact ⟨hxS, hxb⟩
  · rintro ⟨hxS, hxb⟩; exact ⟨⟨ne_of_lt (lt_trans hxb hba), hxS⟩, hxb⟩

lemma posIn_insert_self {n : ℕ} (S : Finset (Fin n)) (a : Fin n) :
    posIn (insert a S) a = posIn S a := by
  simp only [posIn]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hxS, hxa⟩
    · exact absurd hxa (lt_irrefl _)
    · exact ⟨hxS, hxa⟩
  · rintro ⟨hxS, hxa⟩; exact ⟨Or.inr hxS, hxa⟩

lemma posIn_insert_of_lt {n : ℕ} (S : Finset (Fin n)) {a b : Fin n} (ha : a ∉ S) (hab : a < b) :
    posIn (insert a S) b = posIn S b + 1 := by
  simp only [posIn]
  have hfilt : (insert a S).filter (· < b) = insert a (S.filter (· < b)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hxS, hxb⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hxS, hxb⟩
    · rintro (rfl | ⟨hxS, hxb⟩)
      · exact ⟨Or.inl rfl, hab⟩
      · exact ⟨Or.inr hxS, hxb⟩
  rw [hfilt, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]

lemma posIn_insert_of_gt {n : ℕ} (S : Finset (Fin n)) {a b : Fin n} (hba : b < a) :
    posIn (insert a S) b = posIn S b := by
  simp only [posIn]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hxS, hxb⟩
    · exact absurd (lt_trans hxb hba) (lt_irrefl _)
    · exact ⟨hxS, hxb⟩
  · rintro ⟨hxS, hxb⟩; exact ⟨Or.inr hxS, hxb⟩

lemma altSign_mul_self {n : ℕ} (S : Finset (Fin n)) (a : Fin n) :
    altSign S a * altSign S a = 1 := by
  simp only [altSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

lemma neg_one_pow_succ_eq {a b : ℕ} (h : a = b + 1) :
    (-1 : ℂ) ^ a = -(-1 : ℂ) ^ b := by
  subst h; rw [pow_succ]; ring

lemma neg_one_pow_eq_neg_succ {a b : ℕ} (h : b = a + 1) :
    (-1 : ℂ) ^ a = -(-1 : ℂ) ^ b := by
  subst h; rw [pow_succ]; ring

lemma neg_one_pow_add_succ_eq_zero {a b : ℕ} (h : a = b + 1) :
    (-1 : ℂ) ^ a + (-1 : ℂ) ^ b = 0 := by
  rw [neg_one_pow_succ_eq h]; ring

lemma exists_rightInverse_of_surjective_ℂ {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (f : V →ₗ[ℂ] W) (hsurj : Function.Surjective f) :
    ∃ g : W →ₗ[ℂ] V, f.comp g = LinearMap.id := by
  let b := Module.Basis.ofVectorSpace ℂ W
  choose s hs using fun i => hsurj (b i)
  refine ⟨b.constr ℂ s, b.ext fun i => ?_⟩
  simp [hs i]

/-- Key cancellation for `d_Č² = 0`: summing a symmetric function over distinct ordered pairs
`(a, b)` in `S` weighted by `altSign S a * altSign (S.erase a) b` vanishes. -/
lemma sum_erase_pair_cancel {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset (Fin n)) (v : ∀ a b : Fin n, a ∈ S → b ∈ S → a ≠ b → V)
    (hsym : ∀ a b ha hb hne, v a b ha hb hne = v b a hb ha hne.symm) :
    ∑ a ∈ S.attach, ∑ b ∈ (S.erase a.1).attach,
      (altSign S a.1 * altSign (S.erase a.1) b.1) •
        v a.1 b.1 a.2 (Finset.mem_of_mem_erase b.2) (Finset.ne_of_mem_erase b.2).symm = 0 := by
  let P : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let f : Fin n × Fin n → V := fun p =>
    if h : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 then
      (altSign S p.1 * altSign (S.erase p.1) p.2) • v p.1 p.2 h.1 h.2.1 h.2.2
    else 0
  have hsum_eq :
      (∑ a ∈ S.attach, ∑ b ∈ (S.erase a.1).attach,
        (altSign S a.1 * altSign (S.erase a.1) b.1) •
          v a.1 b.1 a.2 (Finset.mem_of_mem_erase b.2) (Finset.ne_of_mem_erase b.2).symm) =
      ∑ p ∈ P, f p := by
    have h1 : ∀ a ∈ S.attach,
        (∑ b ∈ (S.erase a.1).attach,
          (altSign S a.1 * altSign (S.erase a.1) b.1) •
            v a.1 b.1 a.2 (Finset.mem_of_mem_erase b.2) (Finset.ne_of_mem_erase b.2).symm) =
        ∑ b ∈ S.erase a.1, f (a.1, b) := by
      intro a _
      rw [← Finset.sum_attach (s := S.erase a.1) (f := fun b => f (a.1, b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hbS : b.1 ∈ S := Finset.mem_of_mem_erase b.2
      have hab : a.1 ≠ b.1 := (Finset.ne_of_mem_erase b.2).symm
      dsimp only [f]
      rw [dite_eq_left ⟨a.2, hbS, hab⟩]
    rw [Finset.sum_congr rfl h1, Finset.sum_attach (s := S) (f := fun a => ∑ b ∈ S.erase a, f (a, b))]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfilt : S.filter (fun b => a ≠ b) = S.erase a := by
      ext b; simp [Finset.mem_erase, ne_comm, and_comm]
    rw [← Finset.sum_filter, hfilt]
  rw [hsum_eq]
  have hswap : ∑ p ∈ P, f p = ∑ p ∈ P, f p.swap := by
    refine Finset.sum_bij (fun p _ => p.swap)
      (fun p hp => by
        simp only [P, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩)
      (fun p₁ _ p₂ _ h => Prod.swap_injective h)
      (fun p hp => ⟨p.swap, by
        simp only [P, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, Prod.swap_swap p⟩)
      (fun _ _ => rfl)
  have hneg : ∀ p ∈ P, f p.swap = -f p := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h1, h2⟩, hne⟩ := hp
    dsimp only [f, Prod.fst_swap, Prod.snd_swap]
    rw [dite_eq_left ⟨h2, h1, hne.symm⟩, dite_eq_left ⟨h1, h2, hne⟩]
    rw [hsym p.2 p.1 h2 h1 hne.symm, ← neg_smul]
    congr 1
    simp only [altSign, ← pow_add]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha := posIn_erase_of_lt S h1 hlt
      have hb := posIn_erase_of_gt S hlt
      exact neg_one_pow_succ_eq (by omega)
    · have ha := posIn_erase_of_gt S hgt
      have hb := posIn_erase_of_lt S h2 hgt
      exact neg_one_pow_eq_neg_succ (by omega)
  have h2sum : (2 : ℂ) • (∑ p ∈ P, f p) = 0 := by
    calc (2 : ℂ) • (∑ p ∈ P, f p)
        = (∑ p ∈ P, f p) + (∑ p ∈ P, f p) := by rw [two_smul]
    _ = (∑ p ∈ P, f p) + (∑ p ∈ P, f p.swap) := by rw [← hswap]
    _ = ∑ p ∈ P, (f p + f p.swap) := (Finset.sum_add_distrib).symm
    _ = ∑ p ∈ P, 0 := Finset.sum_congr rfl fun p hp => by rw [hneg p hp, add_neg_cancel]
    _ = 0 := Finset.sum_const_zero
  exact (smul_eq_zero.mp h2sum).resolve_left (by norm_num)

/-- Key cancellation for `d_K² = 0`: summing a symmetric function over distinct ordered pairs
`(b, c)` outside `J` weighted by `altSign (insert b J) b * altSign (insert c (insert b J)) c`
vanishes. -/
lemma sum_insert_pair_cancel {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (J : Finset (Fin n)) (v : ∀ b c : Fin n, b ∉ J → c ∉ J → b ≠ c → V)
    (hsym : ∀ b c hb hc hne, v b c hb hc hne = v c b hc hb hne.symm) :
    ∑ b ∈ Jᶜ.attach, ∑ c ∈ (insert b.1 J)ᶜ.attach,
      (altSign (insert b.1 J) b.1 * altSign (insert c.1 (insert b.1 J)) c.1) •
        v b.1 c.1 (Finset.mem_compl.mp b.2)
          (fun h => (Finset.mem_compl.mp c.2) (Finset.mem_insert_of_mem h))
          (fun h => (Finset.mem_compl.mp c.2) (h ▸ Finset.mem_insert_self b.1 J)) = 0 := by
  let S := Jᶜ
  have h1 : ∀ b ∈ S.attach,
      (∑ c ∈ (insert b.1 J)ᶜ.attach,
        (altSign (insert b.1 J) b.1 * altSign (insert c.1 (insert b.1 J)) c.1) •
          v b.1 c.1 (Finset.mem_compl.mp b.2)
            (fun h => (Finset.mem_compl.mp c.2) (Finset.mem_insert_of_mem h))
            (fun h => (Finset.mem_compl.mp c.2) (h ▸ Finset.mem_insert_self b.1 J))) =
      ∑ c ∈ (S.erase b.1).attach,
        (altSign (insert b.1 J) b.1 * altSign (insert c.1 (insert b.1 J)) c.1) •
          v b.1 c.1 (Finset.mem_compl.mp b.2)
            (Finset.mem_compl.mp (Finset.mem_of_mem_erase c.2))
            (Finset.ne_of_mem_erase c.2).symm := by
    intro b _
    have heq : (insert b.1 J)ᶜ = S.erase b.1 := by
      ext x; simp [S, Finset.mem_erase, Finset.mem_compl]
    refine Finset.sum_bij (fun c _ => ⟨c.1, heq ▸ c.2⟩)
      (fun _ _ => Finset.mem_attach _ _)
      (fun c₁ _ c₂ _ h => by
        cases c₁; cases c₂
        exact Subtype.ext (Subtype.mk.inj h))
      (fun c _ => ⟨⟨c.1, heq.symm ▸ c.2⟩, Finset.mem_attach _ _, rfl⟩)
      (fun _ _ => rfl)
  rw [Finset.sum_congr rfl h1]
  let P : Finset (Fin n × Fin n) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
  let f : Fin n × Fin n → V := fun p =>
    if h : p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 then
      (altSign (insert p.1 J) p.1 * altSign (insert p.2 (insert p.1 J)) p.2) •
        v p.1 p.2 (Finset.mem_compl.mp h.1) (Finset.mem_compl.mp h.2.1) h.2.2
    else 0
  have hsum_eq :
      (∑ b ∈ S.attach, ∑ c ∈ (S.erase b.1).attach,
        (altSign (insert b.1 J) b.1 * altSign (insert c.1 (insert b.1 J)) c.1) •
          v b.1 c.1 (Finset.mem_compl.mp b.2)
            (Finset.mem_compl.mp (Finset.mem_of_mem_erase c.2))
            (Finset.ne_of_mem_erase c.2).symm) =
      ∑ p ∈ P, f p := by
    have hinner : ∀ b ∈ S.attach,
        (∑ c ∈ (S.erase b.1).attach,
          (altSign (insert b.1 J) b.1 * altSign (insert c.1 (insert b.1 J)) c.1) •
            v b.1 c.1 (Finset.mem_compl.mp b.2)
              (Finset.mem_compl.mp (Finset.mem_of_mem_erase c.2))
              (Finset.ne_of_mem_erase c.2).symm) =
        ∑ c ∈ S.erase b.1, f (b.1, c) := by
      intro b _
      rw [← Finset.sum_attach (s := S.erase b.1) (f := fun c => f (b.1, c))]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hcS : c.1 ∈ S := Finset.mem_of_mem_erase c.2
      have hbc : b.1 ≠ c.1 := (Finset.ne_of_mem_erase c.2).symm
      dsimp only [f]
      rw [dite_eq_left ⟨b.2, hcS, hbc⟩]
    rw [Finset.sum_congr rfl hinner, Finset.sum_attach (s := S) (f := fun b => ∑ c ∈ S.erase b, f (b, c))]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hfilt : S.filter (fun c => b ≠ c) = S.erase b := by
      ext c; simp [Finset.mem_erase, ne_comm, and_comm]
    rw [← Finset.sum_filter, hfilt]
  rw [hsum_eq]
  have hswap : ∑ p ∈ P, f p = ∑ p ∈ P, f p.swap := by
    refine Finset.sum_bij (fun p _ => p.swap)
      (fun p hp => by
        simp only [P, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩)
      (fun p₁ _ p₂ _ h => Prod.swap_injective h)
      (fun p hp => ⟨p.swap, by
        simp only [P, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, Prod.swap_swap p⟩)
      (fun _ _ => rfl)
  have hneg : ∀ p ∈ P, f p.swap = -f p := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨h1, h2⟩, hne⟩ := hp
    have hbJ : p.1 ∉ J := Finset.mem_compl.mp h1
    have hcJ : p.2 ∉ J := Finset.mem_compl.mp h2
    dsimp only [f, Prod.fst_swap, Prod.snd_swap]
    rw [dite_eq_left ⟨h2, h1, hne.symm⟩, dite_eq_left ⟨h1, h2, hne⟩]
    rw [hsym p.2 p.1 hcJ hbJ hne.symm, ← neg_smul]
    congr 1
    simp only [altSign, ← pow_add, posIn_insert_self]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1' := posIn_insert_of_lt J hbJ hlt
      have h2' := posIn_insert_of_gt J hlt
      exact neg_one_pow_eq_neg_succ (by omega)
    · have h1' := posIn_insert_of_gt J hgt
      have h2' := posIn_insert_of_lt J hcJ hgt
      exact neg_one_pow_succ_eq (by omega)
  have h2sum : (2 : ℂ) • (∑ p ∈ P, f p) = 0 := by
    calc (2 : ℂ) • (∑ p ∈ P, f p)
        = (∑ p ∈ P, f p) + (∑ p ∈ P, f p) := by rw [two_smul]
    _ = (∑ p ∈ P, f p) + (∑ p ∈ P, f p.swap) := by rw [← hswap]
    _ = ∑ p ∈ P, (f p + f p.swap) := (Finset.sum_add_distrib).symm
    _ = ∑ p ∈ P, 0 := Finset.sum_congr rfl fun p hp => by rw [hneg p hp, add_neg_cancel]
    _ = 0 := Finset.sum_const_zero
  exact (smul_eq_zero.mp h2sum).resolve_left (by norm_num)

/-! ## 2. Vector bundles on `ℙ^{n-1}` over the standard open cover and their Čech complex -/

/-- A rank-`r` algebraic vector bundle on `ℙ^{n-1}` trivialized over the standard affine open cover
`{D_+(x_i)}_{i : Fin n}`, specified by transition matrices `g i j ∈ GL_r(ChartRing n {i, j})`. -/
structure StandardBundle (n r : ℕ) where
  g : ∀ i j : Fin n, Matrix (Fin r) (Fin r) (ChartRing n {i, j})
  g_self : ∀ i : Fin n, g i i = 1
  g_cocycle : ∀ i j k : Fin n,
    (g i j).map Subtype.val * (g j k).map Subtype.val = (g i k).map Subtype.val

/-- Transition matrix embedded into `Matrix (Fin r) (Fin r) (LaurentPoly n)`. -/
def StandardBundle.gMat {n r : ℕ} (E : StandardBundle n r) (i j : Fin n) :
    Matrix (Fin r) (Fin r) (LaurentPoly n) :=
  (E.g i j).map Subtype.val

lemma StandardBundle.gMat_self {n r : ℕ} (E : StandardBundle n r) (i : Fin n) :
    E.gMat i i = 1 := by
  ext a b
  simp only [StandardBundle.gMat, E.g_self, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> rfl

lemma StandardBundle.gMat_cocycle {n r : ℕ} (E : StandardBundle n r) (i j k : Fin n) :
    E.gMat i j * E.gMat j k = E.gMat i k :=
  E.g_cocycle i j k

lemma StandardBundle.gMat_entry_mem {n r : ℕ} (E : StandardBundle n r) (i j : Fin n)
    (a b : Fin r) : E.gMat i j a b ∈ ChartRing n {i, j} :=
  (E.g i j a b).2

/-- A `q`-simplex of the standard affine cover `{D_+(x_i)}`: a `(q+1)`-element subset of `Fin n`. -/
abbrev Simplex (n q : ℕ) := { S : Finset (Fin n) // S.card = q + 1 }

lemma Simplex.nonempty {n q : ℕ} (S : Simplex n q) : S.1.Nonempty :=
  Finset.card_pos.mp (S.2.symm ▸ Nat.succ_pos q)

/-- Canonical minimum chart index of a `q`-simplex. -/
def Simplex.minIdx {n q : ℕ} (S : Simplex n q) : Fin n :=
  S.1.min' S.nonempty

lemma Simplex.minIdx_mem {n q : ℕ} (S : Simplex n q) : S.minIdx ∈ S.1 :=
  Finset.min'_mem S.1 S.nonempty

/-- Singleton `0`-simplex `{i}`. -/
def singletonSimplex {n : ℕ} (i : Fin n) : Simplex n 0 :=
  ⟨{i}, Finset.card_singleton i⟩

lemma singletonSimplex_minIdx {n : ℕ} (i : Fin n) : (singletonSimplex i).minIdx = i :=
  Finset.mem_singleton.mp (singletonSimplex i).minIdx_mem

/-- Erase one vertex from a `(q+1)`-simplex to obtain a `q`-simplex. -/
def eraseSimplex {n q : ℕ} (S : Simplex n (q + 1)) (a : Fin n) (ha : a ∈ S.1) : Simplex n q :=
  ⟨S.1.erase a, (Finset.card_erase_of_mem ha).trans (congrArg (· - 1) S.2)⟩

/-- Restrict a local section of `E(t)` from `U_{S₁}` (trivialized at `S₁.minIdx`) to `U_{S₂}`
(trivialized at `S₂.minIdx`) when `S₁ ⊆ S₂`. -/
def restrictVec {n r : ℕ} (E : StandardBundle n r) (t : ℤ)
    {q₁ q₂ : ℕ} {S₁ : Simplex n q₁} {S₂ : Simplex n q₂} (hsub : S₁.1 ⊆ S₂.1) :
    (Fin r → LaurentDeg n t S₁.1) →ₗ[ℂ] (Fin r → LaurentDeg n t S₂.1) where
  toFun v a :=
    ⟨∑ b : Fin r, E.gMat S₂.minIdx S₁.minIdx a b * (v b).1, by
      refine (LaurentDeg n t S₂.1).sum_mem fun b _ => ?_
      have hg : E.gMat S₂.minIdx S₁.minIdx a b ∈ ChartRing n S₂.1 := by
        refine chartRing_mono ?_ (E.gMat_entry_mem S₂.minIdx S₁.minIdx a b)
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact S₂.minIdx_mem
        · rw [Finset.mem_singleton.mp hx']; exact hsub S₁.minIdx_mem
      exact chartRing_mul_laurentDeg hg (laurentDeg_mono t hsub (v b).2)⟩
  map_add' v₁ v₂ := by
    funext a; apply Subtype.ext
    change ∑ b : Fin r, E.gMat S₂.minIdx S₁.minIdx a b * ((v₁ b).1 + (v₂ b).1) =
      (∑ b : Fin r, E.gMat S₂.minIdx S₁.minIdx a b * (v₁ b).1) +
        (∑ b : Fin r, E.gMat S₂.minIdx S₁.minIdx a b * (v₂ b).1)
    simp_rw [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    funext a; apply Subtype.ext
    change ∑ b : Fin r, E.gMat S₂.minIdx S₁.minIdx a b * (c • (v b).1) =
      c • ∑ b : Fin r, E.gMat S₂.minIdx S₁.minIdx a b * (v b).1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => mul_smul_comm c _ _

lemma restrictVec_apply_val {n r : ℕ} (E : StandardBundle n r) (t : ℤ)
    {q₁ q₂ : ℕ} {S₁ : Simplex n q₁} {S₂ : Simplex n q₂} (hsub : S₁.1 ⊆ S₂.1)
    (v : Fin r → LaurentDeg n t S₁.1) (a : Fin r) :
    (restrictVec E t hsub v a).1 = ∑ b : Fin r, E.gMat S₂.minIdx S₁.minIdx a b * (v b).1 := rfl

lemma restrictVec_comp {n r : ℕ} (E : StandardBundle n r) (t : ℤ)
    {q₁ q₂ q₃ : ℕ} {S₁ : Simplex n q₁} {S₂ : Simplex n q₂} {S₃ : Simplex n q₃}
    (h₁₂ : S₁.1 ⊆ S₂.1) (h₂₃ : S₂.1 ⊆ S₃.1) (v : Fin r → LaurentDeg n t S₁.1) :
    restrictVec E t h₂₃ (restrictVec E t h₁₂ v) = restrictVec E t (h₁₂.trans h₂₃) v := by
  funext a; apply Subtype.ext
  simp only [restrictVec_apply_val]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hc := congr_fun (congr_fun (E.gMat_cocycle S₃.minIdx S₂.minIdx S₁.minIdx) a) c
  simpa [Matrix.mul_apply] using hc

/-- Čech `q`-cochains `C^q(U, E(t))`. -/
abbrev CechCochain {n r : ℕ} (_E : StandardBundle n r) (t : ℤ) (q : ℕ) :=
  ∀ S : Simplex n q, Fin r → LaurentDeg n t S.1

lemma cechDiff_map_add {n r : ℕ} (E : StandardBundle n r) (t : ℤ) (q : ℕ)
    (ω₁ ω₂ : CechCochain E t q) :
    (fun S => ∑ a ∈ S.1.attach,
      altSign S.1 a.1 • restrictVec E t (Finset.erase_subset a.1 S.1)
        ((ω₁ + ω₂) (eraseSimplex S a.1 a.2))) =
    (fun S => ∑ a ∈ S.1.attach,
      altSign S.1 a.1 • restrictVec E t (Finset.erase_subset a.1 S.1)
        (ω₁ (eraseSimplex S a.1 a.2))) +
    (fun S => ∑ a ∈ S.1.attach,
      altSign S.1 a.1 • restrictVec E t (Finset.erase_subset a.1 S.1)
        (ω₂ (eraseSimplex S a.1 a.2))) := by
  funext S
  simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]

lemma cechDiff_map_smul {n r : ℕ} (E : StandardBundle n r) (t : ℤ) (q : ℕ)
    (c : ℂ) (ω : CechCochain E t q) :
    (fun S => ∑ a ∈ S.1.attach,
      altSign S.1 a.1 • restrictVec E t (Finset.erase_subset a.1 S.1)
        ((c • ω) (eraseSimplex S a.1 a.2))) =
    c • (fun S => ∑ a ∈ S.1.attach,
      altSign S.1 a.1 • restrictVec E t (Finset.erase_subset a.1 S.1)
        (ω (eraseSimplex S a.1 a.2))) := by
  funext S
  simp only [Pi.smul_apply, map_smul]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ => smul_comm (altSign S.1 a.1) c _

/-- Čech differential `d_Č : C^q(U, E(t)) → C^{q+1}(U, E(t))`. -/
def cechDiff {n r : ℕ} (E : StandardBundle n r) (t : ℤ) (q : ℕ) :
    CechCochain E t q →ₗ[ℂ] CechCochain E t (q + 1) where
  toFun ω S :=
    ∑ a ∈ S.1.attach,
      altSign S.1 a.1 • restrictVec E t (Finset.erase_subset a.1 S.1) (ω (eraseSimplex S a.1 a.2))
  map_add' := cechDiff_map_add E t q
  map_smul' := cechDiff_map_smul E t q

lemma cechDiff_apply_val {n r : ℕ} (E : StandardBundle n r) (t : ℤ) (q : ℕ)
    (ω : CechCochain E t q) (S : Simplex n (q + 1)) (a : Fin r) :
    (cechDiff E t q ω S a).1 =
      ∑ x ∈ S.1.attach, altSign S.1 x.1 •
        ∑ b : Fin r, E.gMat S.minIdx (eraseSimplex S x.1 x.2).minIdx a b *
          (ω (eraseSimplex S x.1 x.2) b).1 := by
  change ((∑ x ∈ S.1.attach, altSign S.1 x.1 •
    restrictVec E t (Finset.erase_subset x.1 S.1) (ω (eraseSimplex S x.1 x.2))) a).1 = _
  simp only [Finset.sum_apply, Pi.smul_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  refine Finset.sum_congr rfl fun x _ => congr_arg (altSign S.1 x.1 • ·) ?_
  exact restrictVec_apply_val E t (Finset.erase_subset x.1 S.1) (ω (eraseSimplex S x.1 x.2)) a

/-- Fundamental identity `d_Č ∘ d_Č = 0`. -/
theorem cechDiff_comp_cechDiff {n r : ℕ} (E : StandardBundle n r) (t : ℤ) (q : ℕ)
    (ω : CechCochain E t q) :
    cechDiff E t (q + 1) (cechDiff E t q ω) = 0 := by
  funext S
  change ∑ a ∈ S.1.attach,
      altSign S.1 a.1 • restrictVec E t (Finset.erase_subset a.1 S.1)
        (∑ b ∈ (S.1.erase a.1).attach,
          altSign (S.1.erase a.1) b.1 •
            restrictVec E t (S₁ := eraseSimplex (eraseSimplex S a.1 a.2) b.1 b.2)
              (S₂ := eraseSimplex S a.1 a.2) (Finset.erase_subset b.1 (S.1.erase a.1))
              (ω (eraseSimplex (eraseSimplex S a.1 a.2) b.1 b.2))) = 0
  have hrew : ∀ a ∈ S.1.attach,
      altSign S.1 a.1 • restrictVec E t (Finset.erase_subset a.1 S.1)
        (∑ b ∈ (S.1.erase a.1).attach,
          altSign (S.1.erase a.1) b.1 •
            restrictVec E t (S₁ := eraseSimplex (eraseSimplex S a.1 a.2) b.1 b.2)
              (S₂ := eraseSimplex S a.1 a.2) (Finset.erase_subset b.1 (S.1.erase a.1))
              (ω (eraseSimplex (eraseSimplex S a.1 a.2) b.1 b.2))) =
      ∑ b ∈ (S.1.erase a.1).attach,
        (altSign S.1 a.1 * altSign (S.1.erase a.1) b.1) •
          restrictVec E t (S₁ := eraseSimplex (eraseSimplex S a.1 a.2) b.1 b.2) (S₂ := S)
            ((Finset.erase_subset b.1 (S.1.erase a.1)).trans (Finset.erase_subset a.1 S.1))
            (ω (eraseSimplex (eraseSimplex S a.1 a.2) b.1 b.2)) := by
    intro a _
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, smul_smul]
    congr 1
    exact restrictVec_comp E t (S₁ := eraseSimplex (eraseSimplex S a.1 a.2) b.1 b.2)
      (S₂ := eraseSimplex S a.1 a.2) (S₃ := S) _ _ _
  rw [Finset.sum_congr rfl hrew]
  let mkSub : ∀ a b : Fin n, a ∈ S.1 → b ∈ S.1 → a ≠ b → Simplex n q := fun a b ha hb hne =>
    ⟨(S.1.erase a).erase b, by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hb⟩),
        Finset.card_erase_of_mem ha, S.2]
      omega⟩
  have hsub : ∀ a b ha hb hne, (mkSub a b ha hb hne).1 ⊆ S.1 := fun a b _ _ _ =>
    (Finset.erase_subset b (S.1.erase a)).trans (Finset.erase_subset a S.1)
  let v : ∀ a b : Fin n, a ∈ S.1 → b ∈ S.1 → a ≠ b → (Fin r → LaurentDeg n t S.1) :=
    fun a b ha hb hne => restrictVec E t (hsub a b ha hb hne) (ω (mkSub a b ha hb hne))
  have hsym : ∀ a b ha hb hne, v a b ha hb hne = v b a hb ha hne.symm := by
    intro a b ha hb hne
    funext r'; apply Subtype.ext
    simp only [v, restrictVec_apply_val]
    have hset : mkSub a b ha hb hne = mkSub b a hb ha hne.symm :=
      Subtype.ext Finset.erase_right_comm
    rw [hset]
  exact sum_erase_pair_cancel S.1 v hsym

lemma cechDiff_top_eq_zero {n r : ℕ} (E : StandardBundle n r) (t : ℤ)
    (ω : CechCochain E t ((n - 2) + 1)) (hn : 2 ≤ n) :
    cechDiff E t ((n - 2) + 1) ω = 0 := by
  funext S
  exfalso
  have hle : S.1.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S.1
  have hcard : S.1.card = n + 1 := by
    have := S.2; omega
  omega

/-- Global sections `H^0(ℙ^{n-1}, E(t)) = ker(d_Č^0)`. -/
def CechH0 {n r : ℕ} (E : StandardBundle n r) (t : ℤ) : Submodule ℂ (CechCochain E t 0) :=
  LinearMap.ker (cechDiff E t 0)

/-- Top Čech cohomology `H^{n-1}(ℙ^{n-1}, E(t)) = C^{(n-2)+1} / im(d_Č^{n-2})` (for `n ≥ 2`). -/
abbrev CechTopH {n r : ℕ} (E : StandardBundle n r) (t : ℤ) :=
  CechCochain E t ((n - 2) + 1) ⧸ LinearMap.range (cechDiff E t (n - 2))

lemma dehomogLaurent_mem {n : ℕ} (i : Fin n) (k : ℕ) (p : LaurentDeg n (k : ℤ) {i}) :
    p.1 * laurentXPow i (-(k : ℤ)) ∈ ChartRing n {i} := by
  intro α hα
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp
    (AddMonoidAlgebra.support_coeff_mul_subset p.1 (laurentXPow i (-(k : ℤ))) hα)
  have hu' := p.2 u hu
  rw [laurentXPow, AddMonoidAlgebra.coeff_single] at hv
  have hv_eq : v = (-(k : ℤ)) • stdExp i :=
    Finset.mem_singleton.mp (Finsupp.support_single_subset hv)
  subst hv_eq
  refine ⟨?_, fun j hj => ?_⟩
  · rw [laurentDeg_add, hu'.1, laurentDeg_zsmul, laurentDeg_stdExp, mul_one, add_neg_cancel]
  · have hji : j ≠ i := Finset.notMem_singleton.mp hj
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdExp, Pi.single_eq_of_ne hji,
      mul_zero, add_zero]
    exact hu'.2 j hj

/-- Dehomogenization `LaurentDeg n k {i} → ChartRing n {i}`, multiplying by `x_i^{-k}`. -/
def dehomogLaurent {n : ℕ} (i : Fin n) (k : ℕ) :
    LaurentDeg n (k : ℤ) {i} →ₗ[ℂ] ChartRing n {i} where
  toFun p := ⟨p.1 * laurentXPow i (-(k : ℤ)), dehomogLaurent_mem i k p⟩
  map_add' p q := Subtype.ext (add_mul p.1 q.1 _)
  map_smul' c p := Subtype.ext (smul_mul_assoc c p.1 _)

/-- Twist degree `(d - 1) - j * d` at Koszul step `j`, definitionally `(d - 1 : ℤ)` at `j = 0`. -/
def twistDeg (d : ℕ) : ℕ → ℤ
  | 0 => ((d - 1 : ℕ) : ℤ)
  | j + 1 => ((d - 1 : ℕ) : ℤ) - ((j + 1 : ℕ) : ℤ) * (d : ℤ)

lemma twistDeg_succ_add (d j : ℕ) : twistDeg d (j + 1) + (d : ℤ) = twistDeg d j := by
  cases j with
  | zero => simp [twistDeg]
  | succ j => simp only [twistDeg]; push_cast; ring

lemma twistDeg_zero (d : ℕ) : twistDeg d 0 = ((d - 1 : ℕ) : ℤ) := rfl

lemma twistDeg_one {d : ℕ} (hd : 1 ≤ d) : twistDeg d 1 = -1 := by
  simp only [twistDeg]
  omega

/-- A globally generated rank-`r` vector bundle `E` on `ℙ^{n-1}` (`n ≥ 2`) whose twist
`F = E(d - 1)` is Ulrich for `O(d)` (`[ESW03, Thms. 0.3, 5.1, 5.6]`, `paper.tex` §2). -/
structure VeroneseUlrichBundle (n d : ℕ) where
  rank : ℕ
  rank_pos : 1 ≤ rank
  E : StandardBundle n rank
  globallyGenerated : ∀ (i : Fin n) (z : Fin n → ℂ) (hz : z i ≠ 0) (w : Fin rank → ℂ),
    ∃ s : CechH0 E 0,
      ∀ a : Fin rank, chartEval i z hz (dehomogLaurent i 0 (s.1 (singletonSimplex i) a)) = w a
  finDim_H0 : FiniteDimensional ℂ (CechH0 E (twistDeg d 0))
  finrank_H0 : Module.finrank ℂ (CechH0 E (twistDeg d 0)) = rank * d ^ (n - 1)
  acyclic_mid_H0 : ∀ j : ℕ, 1 ≤ j → j ≤ n - 1 →
    LinearMap.ker (cechDiff E (twistDeg d j) 0) = ⊥
  acyclic_mid : ∀ j q : ℕ, 1 ≤ j → j ≤ n - 1 → q + 1 ≤ n - 1 →
    LinearMap.ker (cechDiff E (twistDeg d j) (q + 1)) ≤
      LinearMap.range (cechDiff E (twistDeg d j) q)
  acyclic_top_low_H0 : LinearMap.ker (cechDiff E (twistDeg d n) 0) = ⊥
  acyclic_top_low : ∀ q : ℕ, q + 1 ≤ n - 2 →
    LinearMap.ker (cechDiff E (twistDeg d n) (q + 1)) ≤
      LinearMap.range (cechDiff E (twistDeg d n) q)
  finDim_Hm : FiniteDimensional ℂ (CechTopH E (twistDeg d n))
  finrank_Hm : Module.finrank ℂ (CechTopH E (twistDeg d n)) = rank * d ^ (n - 1)

/-! ## 3. The Čech–Koszul double complex and Koszul exactness off `{Res = 0}` -/

/-- Koszul exterior multi-indices of degree `j`: `j`-element subsets of `Fin n`. -/
abbrev KIdx (n j : ℕ) := { J : Finset (Fin n) // J.card = j }

/-- `(j, q)`-term `C^{j, q} = ⋀^j ℂ^n ⊗ C^q(U, F(-j d))` of the Čech–Koszul double complex. -/
abbrev CechKoszul {n r : ℕ} (E : StandardBundle n r) (d j q : ℕ) :=
  KIdx n j → CechCochain E (twistDeg d j) q

/-- Vertical (Čech) differential `d_Č : C^{j, q} → C^{j, q+1}` on the double complex. -/
def cechDiffKoszul {n r : ℕ} (E : StandardBundle n r) (d j q : ℕ) :
    CechKoszul E d j q →ₗ[ℂ] CechKoszul E d j (q + 1) where
  toFun ω J := cechDiff E (twistDeg d j) q (ω J)
  map_add' ω₁ ω₂ := by funext J; exact LinearMap.map_add (cechDiff E (twistDeg d j) q) (ω₁ J) (ω₂ J)
  map_smul' c ω := by funext J; exact LinearMap.map_smul (cechDiff E (twistDeg d j) q) c (ω J)

lemma cechDiffKoszul_comp {n r : ℕ} (E : StandardBundle n r) (d j q : ℕ)
    (ω : CechKoszul E d j q) :
    cechDiffKoszul E d j (q + 1) (cechDiffKoszul E d j q ω) = 0 := by
  funext J
  exact cechDiff_comp_cechDiff E (twistDeg d j) q (ω J)

/-- Insert a new index `b ∉ J` into a `j`-element subset `J` to get a `(j+1)`-element subset. -/
def insertKIdx {n j : ℕ} (J : KIdx n j) (b : Fin n) (hb : b ∉ J.1) : KIdx n (j + 1) :=
  ⟨insert b J.1, by rw [Finset.card_insert_of_notMem hb, J.2]⟩

/-- Erase an index `b ∈ K` from a `(j+1)`-element subset `K` to get a `j`-element subset. -/
def eraseKIdx {n j : ℕ} (K : KIdx n (j + 1)) (b : Fin n) (hb : b ∈ K.1) : KIdx n j :=
  ⟨K.1.erase b, by rw [Finset.card_erase_of_mem hb, K.2]; omega⟩

/-- Multiply a degree-`twistDeg d (j+1)` Laurent element on `U_S` by a degree-`d` homogeneous
form `p`, landing in degree `twistDeg d j`. -/
def mulFormLaurent {n d j : ℕ} {S : Finset (Fin n)} (p : FormRing n) (hp : p.IsHomogeneous d)
    (v : LaurentDeg n (twistDeg d (j + 1)) S) : LaurentDeg n (twistDeg d j) S :=
  ⟨formToLaurent n p * v.1, by
    intro α hα
    obtain ⟨u, hu, w, hw, rfl⟩ := Finset.mem_add.mp
      (AddMonoidAlgebra.support_coeff_mul_subset (formToLaurent n p) v.1 hα)
    have hu' := formToLaurent_mem_laurentDeg hp S u hu
    have hw' := v.2 w hw
    refine ⟨?_, fun k hk => add_nonneg (hu'.2 k hk) (hw'.2 k hk)⟩
    rw [laurentDeg_add, hu'.1, hw'.1, add_comm, twistDeg_succ_add]⟩

/-- Horizontal (Koszul) differential `d_K(F) : C^{j+1, q} → C^{j, q}` for an `n`-tuple `F` of
homogeneous forms of degree `d`. -/
def koszulDiff {n r : ℕ} (E : StandardBundle n r) (d : ℕ)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) (j q : ℕ) :
    CechKoszul E d (j + 1) q →ₗ[ℂ] CechKoszul E d j q where
  toFun ω J S a :=
    ∑ b ∈ J.1ᶜ.attach,
      altSign (insert b.1 J.1) b.1 •
        mulFormLaurent (F b.1) (hF b.1) (ω (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) S a)
  map_add' ω₁ ω₂ := by
    funext J S a; apply Subtype.ext
    simp only [Pi.add_apply, Submodule.coe_add, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      mulFormLaurent, mul_add, smul_add, Finset.sum_add_distrib]
  map_smul' c ω := by
    funext J S a; apply Subtype.ext
    simp only [Pi.smul_apply, RingHom.id_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
      mulFormLaurent, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_smul_comm, smul_comm]

lemma koszulDiff_apply_val {n r : ℕ} (E : StandardBundle n r) (d : ℕ)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) (j q : ℕ)
    (ω : CechKoszul E d (j + 1) q) (J : KIdx n j) (S : Simplex n q) (a : Fin r) :
    (koszulDiff E d F hF j q ω J S a).1 =
      ∑ b ∈ J.1ᶜ.attach, altSign (insert b.1 J.1) b.1 •
        (formToLaurent n (F b.1) * (ω (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) S a).1) := by
  change (∑ b ∈ J.1ᶜ.attach, altSign (insert b.1 J.1) b.1 •
    mulFormLaurent (F b.1) (hF b.1) (ω (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) S a)).1 = _
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, mulFormLaurent]

/-- Horizontal and vertical differentials commute on the nose: `d_Č ∘ d_K = d_K ∘ d_Č`. -/
theorem koszulDiff_comm_cechDiff {n r : ℕ} (E : StandardBundle n r) (d : ℕ)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) (j q : ℕ)
    (ω : CechKoszul E d (j + 1) q) :
    cechDiffKoszul E d j q (koszulDiff E d F hF j q ω) =
      koszulDiff E d F hF j (q + 1) (cechDiffKoszul E d (j + 1) q ω) := by
  funext J S a; apply Subtype.ext
  change (cechDiff E (twistDeg d j) q (koszulDiff E d F hF j q ω J) S a).1 =
    (koszulDiff E d F hF j (q + 1) (cechDiffKoszul E d (j + 1) q ω) J S a).1
  rw [cechDiff_apply_val, koszulDiff_apply_val]
  simp_rw [koszulDiff_apply_val]
  have hrhs : ∀ b ∈ J.1ᶜ.attach,
      (cechDiffKoszul E d (j + 1) q ω (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) S a).1 =
      ∑ x ∈ S.1.attach, altSign S.1 x.1 •
        ∑ r' : Fin r, E.gMat S.minIdx (eraseSimplex S x.1 x.2).minIdx a r' *
          (ω (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) (eraseSimplex S x.1 x.2) r').1 :=
    fun b _ => cechDiff_apply_val E (twistDeg d (j + 1)) q _ S a
  have hrhs' :
      (∑ b ∈ J.1ᶜ.attach, altSign (insert b.1 J.1) b.1 •
        (formToLaurent n (F b.1) *
          (cechDiffKoszul E d (j + 1) q ω (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) S a).1)) =
      ∑ b ∈ J.1ᶜ.attach, altSign (insert b.1 J.1) b.1 •
        (formToLaurent n (F b.1) *
          ∑ x ∈ S.1.attach, altSign S.1 x.1 •
            ∑ r' : Fin r, E.gMat S.minIdx (eraseSimplex S x.1 x.2).minIdx a r' *
              (ω (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) (eraseSimplex S x.1 x.2) r').1) :=
    Finset.sum_congr rfl fun b hb => by rw [hrhs b hb]
  rw [hrhs']
  simp_rw [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
  have hswap1 : ∀ x ∈ S.1.attach,
      (∑ r' : Fin r, ∑ b ∈ J.1ᶜ.attach,
        altSign S.1 x.1 • altSign (insert b.1 J.1) b.1 •
          (E.gMat S.minIdx (eraseSimplex S x.1 x.2).minIdx a r' *
            (formToLaurent n (F b.1) *
              (ω (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) (eraseSimplex S x.1 x.2) r').1))) =
      ∑ b ∈ J.1ᶜ.attach, ∑ r' : Fin r,
        altSign S.1 x.1 • altSign (insert b.1 J.1) b.1 •
          (E.gMat S.minIdx (eraseSimplex S x.1 x.2).minIdx a r' *
            (formToLaurent n (F b.1) *
              (ω (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) (eraseSimplex S x.1 x.2) r').1)) :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun r' _ => ?_
  rw [mul_smul_comm (altSign S.1 x.1), smul_comm (altSign S.1 x.1)]
  congr 2
  ring

/-- Fundamental identity `d_K ∘ d_K = 0`. -/
theorem koszulDiff_comp_koszulDiff {n r : ℕ} (E : StandardBundle n r) (d : ℕ)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) (j q : ℕ)
    (ω : CechKoszul E d (j + 2) q) :
    koszulDiff E d F hF j q (koszulDiff E d F hF (j + 1) q ω) = 0 := by
  funext J S a; apply Subtype.ext
  rw [koszulDiff_apply_val]
  simp_rw [koszulDiff_apply_val]
  have hrew : ∀ b ∈ J.1ᶜ.attach,
      altSign (insert b.1 J.1) b.1 •
        (formToLaurent n (F b.1) *
          (∑ c ∈ (insert b.1 J.1)ᶜ.attach, altSign (insert c.1 (insert b.1 J.1)) c.1 •
            (formToLaurent n (F c.1) *
              (ω (insertKIdx (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) c.1
                (Finset.mem_compl.mp c.2)) S a).1))) =
      ∑ c ∈ (insert b.1 J.1)ᶜ.attach,
        (altSign (insert b.1 J.1) b.1 * altSign (insert c.1 (insert b.1 J.1)) c.1) •
          (formToLaurent n (F b.1) * formToLaurent n (F c.1) *
            (ω (insertKIdx (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) c.1
              (Finset.mem_compl.mp c.2)) S a).1) := by
    intro b _
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [mul_smul_comm, smul_smul, mul_assoc]
  change (∑ b ∈ J.1ᶜ.attach, altSign (insert b.1 J.1) b.1 •
      (formToLaurent n (F b.1) *
        (∑ c ∈ (insert b.1 J.1)ᶜ.attach, altSign (insert c.1 (insert b.1 J.1)) c.1 •
          (formToLaurent n (F c.1) *
            (ω (insertKIdx (insertKIdx J b.1 (Finset.mem_compl.mp b.2)) c.1
              (Finset.mem_compl.mp c.2)) S a).1)))) = 0
  rw [Finset.sum_congr rfl hrew]
  let mkK : ∀ b c : Fin n, b ∉ J.1 → c ∉ J.1 → b ≠ c → KIdx n (j + 2) := fun b c hb hc hne =>
    ⟨insert c (insert b J.1), by
      rw [Finset.card_insert_of_notMem (by simp [hc, hne.symm]),
        Finset.card_insert_of_notMem hb, J.2]⟩
  let v : ∀ b c : Fin n, b ∉ J.1 → c ∉ J.1 → b ≠ c → LaurentPoly n := fun b c hb hc hne =>
    formToLaurent n (F b) * formToLaurent n (F c) * (ω (mkK b c hb hc hne) S a).1
  have hsym : ∀ b c hb hc hne, v b c hb hc hne = v c b hc hb hne.symm := by
    intro b c hb hc hne
    have hK : mkK b c hb hc hne = mkK c b hc hb hne.symm := Subtype.ext (Finset.insert_comm c b J.1)
    dsimp only [v]
    rw [hK, mul_comm (formToLaurent n (F b))]
  exact sum_insert_pair_cancel J.1 v hsym

/-- Basis Koszul operator `d_K^{(c)}` for a single coefficient index `c = (b₀, α)`. -/
def koszulDiffBasis {n r : ℕ} (E : StandardBundle n r) (d j q : ℕ) (c : CoeffIdx n d) :
    CechKoszul E d (j + 1) q →ₗ[ℂ] CechKoszul E d j q :=
  koszulDiff E d (fun b => if b = c.1 then monoPoly c.2 else 0)
    (fun b => by
      split_ifs
      · exact monoPoly_isHomogeneous c.2
      · exact MvPolynomial.isHomogeneous_zero _ _ _) j q

/-- Linear decomposition `d_K(coeffsToForms u) = ∑ c, u c • d_K^{(c)}`. -/
lemma koszulDiff_coeffsToForms {n r : ℕ} (E : StandardBundle n r) (d j q : ℕ)
    (u : CoeffIdx n d → ℂ) (ω : CechKoszul E d (j + 1) q) :
    koszulDiff E d (coeffsToForms u) (coeffsToForms_isHomogeneous u) j q ω =
      ∑ c : CoeffIdx n d, u c • koszulDiffBasis E d j q c ω := by
  funext J S a; apply Subtype.ext
  have hcoe_sum :
      ((∑ c : CoeffIdx n d, u c • koszulDiffBasis E d j q c ω) J S a).1 =
      ∑ c : CoeffIdx n d, u c • ((koszulDiffBasis E d j q c ω) J S a).1 := by
    simp only [Finset.sum_apply, Pi.smul_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  rw [hcoe_sum, koszulDiff_apply_val]
  simp_rw [koszulDiffBasis, koszulDiff_apply_val, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only [coeffsToForms]
  rw [map_sum, Finset.sum_mul, Finset.smul_sum]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single b.1]
  · refine Finset.sum_congr rfl fun α _ => ?_
    simp only [↓reduceIte, MvPolynomial.C_mul']
    rw [map_smul, smul_mul_assoc, smul_comm]
  · intro i _ hib
    refine Finset.sum_eq_zero fun α _ => ?_
    simp [Ne.symm hib]
  · intro h; exact absurd (Finset.mem_univ b.1) h

/-- When `¬ HasNontrivialZero F`, for every chart `i`, there exist Laurent elements
`u_b ∈ LaurentDeg n (-d) {i}` with `∑ b, u_b * F_b = 1`. -/
lemma exists_koszul_partition {n d : ℕ} {F : Fin n → FormRing n}
    (hF : ∀ b, (F b).IsHomogeneous d) (hno : ¬ HasNontrivialZero F) (i : Fin n) :
    ∃ u : Fin n → LaurentDeg n (-(d : ℤ)) {i},
      ∑ b : Fin n, (u b).1 * formToLaurent n (F b) = 1 := by
  have h1_mem : dehomogChart i 0 (1 : FormRing n) (MvPolynomial.isHomogeneous_one _ _) ∈
      chartIdeal F hF i := by
    rw [dehomogChart_mem_chartIdeal_iff hF i (MvPolynomial.isHomogeneous_one _ _)]
    obtain ⟨N, hN⟩ := exists_X_pow_mem_formIdeal_of_no_zero hno i
    exact ⟨N, by simpa using hN⟩
  rw [chartIdeal, Ideal.mem_span_range_iff_exists_fun] at h1_mem
  obtain ⟨c, hc⟩ := h1_mem
  have hval := congr_arg Subtype.val hc
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, dehomogChart, dehomog,
    LinearMap.coe_mk, AddHom.coe_mk, Nat.cast_zero, neg_zero, laurentXPow_zero, map_one,
    mul_one] at hval
  refine ⟨fun b => ⟨(c b).1 * laurentXPow i (-(d : ℤ)), ?_⟩, ?_⟩
  · intro α hα
    obtain ⟨u', hu', v', hv', rfl⟩ := Finset.mem_add.mp
      (AddMonoidAlgebra.support_coeff_mul_subset (c b).1 (laurentXPow i (-(d : ℤ))) hα)
    have hu'' := (c b).2 u' hu'
    rw [laurentXPow, AddMonoidAlgebra.coeff_single] at hv'
    have hv_eq : v' = (-(d : ℤ)) • stdExp i :=
      Finset.mem_singleton.mp (Finsupp.support_single_subset hv')
    subst hv_eq
    refine ⟨?_, fun j hj => ?_⟩
    · rw [laurentDeg_add, hu''.1, laurentDeg_zsmul, laurentDeg_stdExp, mul_one, zero_add]
    · have hji : j ≠ i := by simpa using hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdExp, Pi.single_eq_of_ne hji,
        mul_zero, add_zero]
      exact hu''.2 j hj
  · rw [← hval]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- Explicit Koszul exactness off `{Res = 0}` via the contracting homotopy `s_K`. -/
theorem koszul_exact_of_no_zero {n r d : ℕ} (E : StandardBundle n r)
    {F : Fin n → FormRing n} (hF : ∀ b, (F b).IsHomogeneous d) (hno : ¬ HasNontrivialZero F)
    (j q : ℕ) (ω : CechKoszul E d (j + 1) q)
    (hker : koszulDiff E d F hF j q ω = 0) :
    ∃ η : CechKoszul E d (j + 2) q, koszulDiff E d F hF (j + 1) q η = ω := by
  choose u hu using fun i : Fin n => exists_koszul_partition hF hno i
  let η : CechKoszul E d (j + 2) q := fun K S a =>
    ∑ b ∈ K.1.attach,
      altSign K.1 b.1 • ⟨(u S.minIdx b.1).1 * (ω (eraseKIdx K b.1 b.2) S a).1, by
        intro α hα
        obtain ⟨u', hu', v', hv', rfl⟩ := Finset.mem_add.mp
          (AddMonoidAlgebra.support_coeff_mul_subset (u S.minIdx b.1).1
            (ω (eraseKIdx K b.1 b.2) S a).1 hα)
        have hu'' := laurentDeg_mono (-(d : ℤ))
          (Finset.singleton_subset_iff.mpr S.minIdx_mem) (u S.minIdx b.1).2 u' hu'
        have hv'' := (ω (eraseKIdx K b.1 b.2) S a).2 v' hv'
        refine ⟨?_, fun k hk => add_nonneg (hu''.2 k hk) (hv''.2 k hk)⟩
        rw [laurentDeg_add, hu''.1, hv''.1]
        have htw : twistDeg d (j + 2) + (d : ℤ) = twistDeg d (j + 1) := twistDeg_succ_add d (j + 1)
        omega⟩
  refine ⟨η, ?_⟩
  funext J S a; apply Subtype.ext
  have hη_val : ∀ K : KIdx n (j + 2),
      (η K S a).1 = ∑ b ∈ K.1.attach,
        altSign K.1 b.1 • ((u S.minIdx b.1).1 * (ω (eraseKIdx K b.1 b.2) S a).1) := by
    intro K
    simp only [η, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
  have hker_at : ∀ b ∈ J.1.attach,
      (koszulDiff E d F hF j q ω (eraseKIdx J b.1 b.2) S a).1 = 0 := fun b _ => by
    rw [hker]; rfl
  let A : LaurentPoly n := ∑ c ∈ J.1ᶜ, (u S.minIdx c).1 * formToLaurent n (F c)
  let B : LaurentPoly n := ∑ b ∈ J.1, (u S.minIdx b).1 * formToLaurent n (F b)
  let C : LaurentPoly n :=
    ∑ c ∈ J.1ᶜ.attach, ∑ b ∈ J.1.attach,
      (altSign (insert c.1 J.1) c.1 * altSign (insert c.1 J.1) b.1) •
        (formToLaurent n (F c.1) * (u S.minIdx b.1).1 *
          (ω (insertKIdx (eraseKIdx J b.1 b.2) c.1
            (fun h => (Finset.mem_compl.mp c.2) (Finset.mem_of_mem_erase h))) S a).1)
  let D : LaurentPoly n :=
    ∑ b ∈ J.1.attach, ∑ c ∈ J.1ᶜ.attach,
      (altSign J.1 b.1 * altSign (insert c.1 (J.1.erase b.1)) c.1) •
        (formToLaurent n (F c.1) * (u S.minIdx b.1).1 *
          (ω (insertKIdx (eraseKIdx J b.1 b.2) c.1
            (fun h => (Finset.mem_compl.mp c.2) (Finset.mem_of_mem_erase h))) S a).1)
  have hterm1 : (koszulDiff E d F hF (j + 1) q η J S a).1 = A * (ω J S a).1 + C := by
    rw [koszulDiff_apply_val]
    simp_rw [hη_val]
    have hsplit : ∀ c ∈ J.1ᶜ.attach,
        altSign (insert c.1 J.1) c.1 •
          (formToLaurent n (F c.1) *
            (∑ b ∈ (insert c.1 J.1).attach, altSign (insert c.1 J.1) b.1 •
              ((u S.minIdx b.1).1 *
                (ω (eraseKIdx (insertKIdx J c.1 (Finset.mem_compl.mp c.2)) b.1 b.2) S a).1))) =
        (u S.minIdx c.1).1 * formToLaurent n (F c.1) * (ω J S a).1 +
        ∑ b ∈ J.1.attach,
          (altSign (insert c.1 J.1) c.1 * altSign (insert c.1 J.1) b.1) •
            (formToLaurent n (F c.1) * (u S.minIdx b.1).1 *
              (ω (insertKIdx (eraseKIdx J b.1 b.2) c.1
                (fun h => (Finset.mem_compl.mp c.2) (Finset.mem_of_mem_erase h))) S a).1) := by
      intro c _
      have hcJ : c.1 ∉ J.1 := Finset.mem_compl.mp c.2
      rw [Finset.mul_sum, Finset.smul_sum]
      let g : { x // x ∈ insert c.1 J.1 } → LaurentPoly n := fun b =>
        altSign (insert c.1 J.1) c.1 •
          (formToLaurent n (F c.1) * (altSign (insert c.1 J.1) b.1 •
            ((u S.minIdx b.1).1 *
              (ω (eraseKIdx (insertKIdx J c.1 hcJ) b.1 b.2) S a).1)))
      have hc_mem : (⟨c.1, Finset.mem_insert_self c.1 J.1⟩ : { x // x ∈ insert c.1 J.1 }) ∈
          (insert c.1 J.1).attach := Finset.mem_attach _ _
      rw [← Finset.add_sum_erase _ g hc_mem]
      congr 1
      · dsimp only [g]
        rw [mul_smul_comm, smul_smul, altSign_mul_self, one_smul]
        have hKeq : eraseKIdx (insertKIdx J c.1 hcJ) c.1 (Finset.mem_insert_self c.1 J.1) = J :=
          Subtype.ext (Finset.erase_insert hcJ)
        rw [hKeq]; ring
      · refine Finset.sum_bij (fun b hb => ⟨b.1, by
            rcases Finset.mem_insert.mp b.2 with hbc | hbJ
            · exfalso; exact (Finset.mem_erase.mp hb).1 (Subtype.ext hbc)
            · exact hbJ⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun b₁ _ b₂ _ h => by cases b₁; cases b₂; exact Subtype.ext (Subtype.mk.inj h))
          (fun b _ => ⟨⟨b.1, Finset.mem_insert_of_mem b.2⟩,
            Finset.mem_erase.mpr ⟨fun h => hcJ (congr_arg Subtype.val h ▸ b.2), Finset.mem_attach _ _⟩,
            rfl⟩)
          (fun b hb => ?_)
        dsimp only [g]
        have hne : b.1 ≠ c.1 := fun h => (Finset.mem_erase.mp hb).1 (Subtype.ext h)
        have hbJ : b.1 ∈ J.1 := by
          rcases Finset.mem_insert.mp b.2 with hbc | hbJ
          · exact absurd hbc hne
          · exact hbJ
        have hKeq : eraseKIdx (insertKIdx J c.1 hcJ) b.1 b.2 =
            insertKIdx (eraseKIdx J b.1 hbJ) c.1
              (fun h => hcJ (Finset.mem_of_mem_erase h)) :=
          Subtype.ext (Finset.erase_insert_of_ne hne.symm)
        rw [mul_smul_comm, smul_smul, ← mul_assoc, hKeq]
    have hrew1 :
        (∑ c ∈ J.1ᶜ.attach, altSign (insert c.1 J.1) c.1 •
          (formToLaurent n (F c.1) *
            ∑ b ∈ (insertKIdx J c.1 (Finset.mem_compl.mp c.2)).1.attach,
              altSign (insertKIdx J c.1 (Finset.mem_compl.mp c.2)).1 b.1 •
                ((u S.minIdx b.1).1 *
                  (ω (eraseKIdx (insertKIdx J c.1 (Finset.mem_compl.mp c.2)) b.1 b.2) S a).1))) =
        ∑ c ∈ J.1ᶜ.attach,
          ((u S.minIdx c.1).1 * formToLaurent n (F c.1) * (ω J S a).1 +
          ∑ b ∈ J.1.attach,
            (altSign (insert c.1 J.1) c.1 * altSign (insert c.1 J.1) b.1) •
              (formToLaurent n (F c.1) * (u S.minIdx b.1).1 *
                (ω (insertKIdx (eraseKIdx J b.1 b.2) c.1
                  (fun h => (Finset.mem_compl.mp c.2) (Finset.mem_of_mem_erase h))) S a).1)) :=
      Finset.sum_congr rfl fun c hc => hsplit c hc
    rw [hrew1, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_attach (s := J.1ᶜ) (f := fun c => (u S.minIdx c).1 * formToLaurent n (F c))]
  have hterm2 : (0 : LaurentPoly n) = B * (ω J S a).1 + D := by
    have h0 : (0 : LaurentPoly n) = ∑ b ∈ J.1.attach,
        altSign J.1 b.1 • ((u S.minIdx b.1).1 * (koszulDiff E d F hF j q ω (eraseKIdx J b.1 b.2) S a).1) := by
      symm
      refine Finset.sum_eq_zero fun b hb => ?_
      rw [hker_at b hb, mul_zero, smul_zero]
    rw [h0]
    have hsplit : ∀ b ∈ J.1.attach,
        altSign J.1 b.1 • ((u S.minIdx b.1).1 * (koszulDiff E d F hF j q ω (eraseKIdx J b.1 b.2) S a).1) =
        (u S.minIdx b.1).1 * formToLaurent n (F b.1) * (ω J S a).1 +
        ∑ c ∈ J.1ᶜ.attach,
          (altSign J.1 b.1 * altSign (insert c.1 (J.1.erase b.1)) c.1) •
            (formToLaurent n (F c.1) * (u S.minIdx b.1).1 *
              (ω (insertKIdx (eraseKIdx J b.1 b.2) c.1
                (fun h => (Finset.mem_compl.mp c.2) (Finset.mem_of_mem_erase h))) S a).1) := by
      intro b _
      rw [koszulDiff_apply_val, Finset.mul_sum, Finset.smul_sum]
      let g : { x // x ∈ (eraseKIdx J b.1 b.2).1ᶜ } → LaurentPoly n := fun c =>
        altSign J.1 b.1 • ((u S.minIdx b.1).1 *
          (altSign (insert c.1 (eraseKIdx J b.1 b.2).1) c.1 •
            (formToLaurent n (F c.1) *
              (ω (insertKIdx (eraseKIdx J b.1 b.2) c.1 (Finset.mem_compl.mp c.2)) S a).1)))
      have hb_not_er : b.1 ∈ (eraseKIdx J b.1 b.2).1ᶜ :=
        Finset.mem_compl.mpr (Finset.notMem_erase b.1 J.1)
      have hb_mem : (⟨b.1, hb_not_er⟩ : { x // x ∈ (eraseKIdx J b.1 b.2).1ᶜ }) ∈
          (eraseKIdx J b.1 b.2).1ᶜ.attach := Finset.mem_attach _ _
      rw [← Finset.add_sum_erase _ g hb_mem]
      congr 1
      · dsimp only [g]
        have hKeq : insertKIdx (eraseKIdx J b.1 b.2) b.1 (Finset.mem_compl.mp hb_not_er) = J :=
          Subtype.ext (Finset.insert_erase b.2)
        have hset : insert b.1 (eraseKIdx J b.1 b.2).1 = J.1 := Finset.insert_erase b.2
        rw [hKeq, hset, mul_smul_comm, smul_smul, altSign_mul_self, one_smul, mul_assoc]
      · refine Finset.sum_bij (fun c hc => ⟨c.1, Finset.mem_compl.mpr fun hcJ => by
            have hne : c.1 ≠ b.1 := fun h => (Finset.mem_erase.mp hc).1 (Subtype.ext h)
            exact (Finset.mem_compl.mp c.2) (Finset.mem_erase.mpr ⟨hne, hcJ⟩)⟩)
          (fun _ _ => Finset.mem_attach _ _)
          (fun c₁ _ c₂ _ h => by cases c₁; cases c₂; exact Subtype.ext (Subtype.mk.inj h))
          (fun c _ => ⟨⟨c.1, Finset.mem_compl.mpr fun h =>
              (Finset.mem_compl.mp c.2) (Finset.mem_of_mem_erase h)⟩,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_compl.mp c.2) (congr_arg Subtype.val h ▸ b.2),
              Finset.mem_attach _ _⟩, rfl⟩)
          (fun c _ => ?_)
        dsimp only [g]
        rw [mul_smul_comm, smul_smul]
        congr 1
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 1
    rw [Finset.sum_attach (s := J.1) (f := fun b => (u S.minIdx b).1 * formToLaurent n (F b))]
  have hcancel : C + D = 0 := by
    dsimp only [C, D]
    rw [Finset.sum_comm (s := J.1ᶜ.attach), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← add_smul]
    have hsign0 : altSign (insert c.1 J.1) c.1 * altSign (insert c.1 J.1) b.1 +
        altSign J.1 b.1 * altSign (insert c.1 (J.1.erase b.1)) c.1 = 0 := by
      have hcJ : c.1 ∉ J.1 := Finset.mem_compl.mp c.2
      have hne : b.1 ≠ c.1 := fun h => hcJ (h ▸ b.2)
      simp only [altSign, ← pow_add, posIn_insert_self]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := posIn_insert_of_gt J.1 hlt
        have h2 := posIn_erase_of_lt J.1 b.2 hlt
        exact neg_one_pow_add_succ_eq_zero (by omega)
      · have h1 := posIn_insert_of_lt J.1 hcJ hgt
        have h2 := posIn_erase_of_gt J.1 hgt
        exact neg_one_pow_add_succ_eq_zero (by omega)
    rw [hsign0, zero_smul]
  have hsum_part : A + B = 1 := by
    dsimp only [A, B]
    rw [add_comm, Finset.sum_add_sum_compl]
    exact hu S.minIdx
  have hring : ∀ a₁ a₂ c₁ c₂ x : LaurentPoly n, (a₁ * x + c₁) + (a₂ * x + c₂) = (a₁ + a₂) * x + (c₁ + c₂) :=
    fun _ _ _ _ _ => by ring
  calc (koszulDiff E d F hF (j + 1) q η J S a).1
      = (A * (ω J S a).1 + C) + 0 := by rw [hterm1, add_zero]
  _ = (A * (ω J S a).1 + C) + (B * (ω J S a).1 + D) := by rw [← hterm2]
  _ = (A + B) * (ω J S a).1 + (C + D) := hring A B C D (ω J S a).1
  _ = 1 * (ω J S a).1 + 0 := by rw [hsum_part, hcancel]
  _ = (ω J S a).1 := by rw [one_mul, add_zero]

/-- Cast along an equality of Koszul degrees `j₁ = j₂`. -/
def castKoszulDeg {n r d j₁ j₂ q : ℕ} (E : StandardBundle n r) (h : j₁ = j₂) :
    CechKoszul E d j₁ q ≃ₗ[ℂ] CechKoszul E d j₂ q := by
  subst h; exact LinearEquiv.refl ℂ _

lemma castKoszulDeg_symm_apply {n r d j₁ j₂ q : ℕ} (E : StandardBundle n r)
    (h : j₁ = j₂) (x : CechKoszul E d j₁ q) :
    castKoszulDeg E h.symm (castKoszulDeg E h x) = x := by
  subst h; rfl

/-- At top Koszul degree `j = n`, `d_K : C^{n, q} → C^{n-1, q}` is injective off `{Res = 0}`. -/
lemma koszulDiff_top_injective_of_no_zero {n r d : ℕ} (hn : 2 ≤ n) (E : StandardBundle n r)
    {F : Fin n → FormRing n} (hF : ∀ b, (F b).IsHomogeneous d) (hno : ¬ HasNontrivialZero F)
    (q : ℕ) (ω : CechKoszul E d (((n - 2) + 1) + 1) q)
    (hker : koszulDiff E d F hF ((n - 2) + 1) q ω = 0) :
    ω = 0 := by
  obtain ⟨η, hη⟩ := koszul_exact_of_no_zero E hF hno ((n - 2) + 1) q ω hker
  have hη0 : η = 0 := by
    funext K
    exfalso
    have hle : K.1.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ K.1
    have hcard : K.1.card = n + 1 := by have := K.2; omega
    omega
  rw [hη0, map_zero] at hη
  exact hη.symm

/-! ## 4. Explicit polynomial resultant matrix `D(u)` via Čech–Koszul zigzag -/

/-- `ℂ`-linear equivalence `CechKoszul E d 0 0 ≃ₗ[ℂ] CechCochain E (twistDeg d 0) 0`. -/
def cechKoszulZeroEquiv {n r : ℕ} (E : StandardBundle n r) (d : ℕ) :
    CechKoszul E d 0 0 ≃ₗ[ℂ] CechCochain E (twistDeg d 0) 0 where
  toFun ω := ω ⟨∅, Finset.card_empty⟩
  invFun η _ := η
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ω := by
    funext J
    have hJ : J = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp J.2)
    rw [hJ]
  right_inv _ := rfl

/-- `ℂ`-linear equivalence `CechCochain E (twistDeg d n) ((n-2)+1) ≃ₗ[ℂ] CechKoszul E d n ((n-2)+1)`. -/
def cechKoszulTopEquiv {n r : ℕ} (E : StandardBundle n r) (d : ℕ) :
    CechCochain E (twistDeg d n) ((n - 2) + 1) ≃ₗ[ℂ] CechKoszul E d n ((n - 2) + 1) where
  toFun η _ := η
  invFun ω := ω ⟨Finset.univ, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv ω := by
    funext J
    have hJ : J = ⟨Finset.univ, by simp⟩ :=
      Subtype.ext (Finset.eq_univ_of_card J.1 (by simpa [Fintype.card_fin] using J.2))
    rw [hJ]

/-- Bundled `ℂ`-linear Čech lifts, section, and retraction for a `VeroneseUlrichBundle n d`
(completely independent of the input forms `F`, with zero arithmetic casts). -/
structure ZigzagData {n d : ℕ} (hn : 2 ≤ n) (U : VeroneseUlrichBundle n d) where
  topSection : CechTopH U.E (twistDeg d n) →ₗ[ℂ] CechKoszul U.E d n ((n - 2) + 1)
  topSection_spec : ∀ v : CechTopH U.E (twistDeg d n),
    Submodule.Quotient.mk ((cechKoszulTopEquiv U.E d).symm (topSection v)) = v
  cechLift : ∀ j : ℕ, j + 1 ≤ n - 1 →
    CechKoszul U.E d (j + 1) (j + 1) →ₗ[ℂ] CechKoszul U.E d (j + 1) j
  cechLift_spec : ∀ (j : ℕ) (hj : j + 1 ≤ n - 1) (z : CechKoszul U.E d (j + 1) (j + 1)),
    cechDiffKoszul U.E d (j + 1) (j + 1) z = 0 →
    cechDiffKoszul U.E d (j + 1) j (cechLift j hj z) = z
  botRetract : CechKoszul U.E d 0 0 →ₗ[ℂ] CechH0 U.E (twistDeg d 0)
  botRetract_spec : ∀ z : CechKoszul U.E d 0 0,
    cechDiffKoszul U.E d 0 0 z = 0 →
    (botRetract z).1 = cechKoszulZeroEquiv U.E d z

/-- Construct `ZigzagData` unconditionally from the Ulrich cohomology axioms of `U`. -/
def mkZigzagData {n d : ℕ} (hn : 2 ≤ n) (U : VeroneseUlrichBundle n d) : ZigzagData hn U := by
  let qMap := Submodule.mkQ (LinearMap.range (cechDiff U.E (twistDeg d n) (n - 2)))
  let σRaw := Classical.choose
    (exists_rightInverse_of_surjective_ℂ qMap (Submodule.mkQ_surjective _))
  have hσRaw : qMap.comp σRaw = LinearMap.id :=
    Classical.choose_spec
      (exists_rightInverse_of_surjective_ℂ qMap (Submodule.mkQ_surjective _))
  let topSec : CechTopH U.E (twistDeg d n) →ₗ[ℂ] CechKoszul U.E d n ((n - 2) + 1) :=
    (cechKoszulTopEquiv U.E d).toLinearMap.comp σRaw
  have htopSpec : ∀ v, Submodule.Quotient.mk ((cechKoszulTopEquiv U.E d).symm (topSec v)) = v := by
    intro v
    simp only [topSec, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun hσRaw v
  let W₀ := Classical.choose (Submodule.exists_isCompl (CechH0 U.E (twistDeg d 0)))
  have hW₀ : IsCompl (CechH0 U.E (twistDeg d 0)) W₀ :=
    Classical.choose_spec (Submodule.exists_isCompl (CechH0 U.E (twistDeg d 0)))
  let e₀ := Submodule.prodEquivOfIsCompl (CechH0 U.E (twistDeg d 0)) W₀ hW₀
  let botRet : CechKoszul U.E d 0 0 →ₗ[ℂ] CechH0 U.E (twistDeg d 0) :=
    ((LinearMap.fst ℂ _ _).comp e₀.symm.toLinearMap).comp (cechKoszulZeroEquiv U.E d).toLinearMap
  have hbotSpec : ∀ z : CechKoszul U.E d 0 0,
      cechDiffKoszul U.E d 0 0 z = 0 → (botRet z).1 = cechKoszulZeroEquiv U.E d z := by
    intro z hz
    have hmem : cechKoszulZeroEquiv U.E d z ∈ CechH0 U.E (twistDeg d 0) := by
      rw [CechH0, LinearMap.mem_ker]
      exact congr_fun hz ⟨∅, Finset.card_empty⟩
    have he : e₀.symm (cechKoszulZeroEquiv U.E d z) = (⟨cechKoszulZeroEquiv U.E d z, hmem⟩, 0) := by
      apply e₀.injective
      rw [LinearEquiv.apply_symm_apply]
      change cechKoszulZeroEquiv U.E d z = cechKoszulZeroEquiv U.E d z + 0
      exact (add_zero _).symm
    change ((LinearMap.fst ℂ _ _) (e₀.symm (cechKoszulZeroEquiv U.E d z))).1 = _
    rw [he]; rfl
  have hlift_exists : ∀ (j : ℕ) (hj : j + 1 ≤ n - 1),
      ∃ L : CechCochain U.E (twistDeg d (j + 1)) (j + 1) →ₗ[ℂ]
            CechCochain U.E (twistDeg d (j + 1)) j,
        ∀ ω, cechDiff U.E (twistDeg d (j + 1)) (j + 1) ω = 0 →
          cechDiff U.E (twistDeg d (j + 1)) j (L ω) = ω := by
    intro j hj
    let K := LinearMap.ker (cechDiff U.E (twistDeg d (j + 1)) (j + 1))
    have hle := U.acyclic_mid (j + 1) j (by omega) hj hj
    let bK := Module.Basis.ofVectorSpace ℂ K
    choose pre hpre using fun idx => hle (bK idx).2
    let sK : K →ₗ[ℂ] CechCochain U.E (twistDeg d (j + 1)) j := bK.constr ℂ pre
    have hsK : ∀ x : K, cechDiff U.E (twistDeg d (j + 1)) j (sK x) = x.1 := by
      have hlin : (cechDiff U.E (twistDeg d (j + 1)) j).comp sK = K.subtype := by
        refine bK.ext fun idx => ?_
        simp [sK, hpre idx]
      intro x
      exact LinearMap.congr_fun hlin x
    obtain ⟨WK, hWK⟩ := Submodule.exists_isCompl K
    let eK := Submodule.prodEquivOfIsCompl K WK hWK
    let projK : CechCochain U.E (twistDeg d (j + 1)) (j + 1) →ₗ[ℂ] K :=
      (LinearMap.fst ℂ K WK).comp eK.symm.toLinearMap
    refine ⟨sK.comp projK, fun ω hω => ?_⟩
    have hproj : projK ω = ⟨ω, hω⟩ := by
      have he : eK.symm ω = (⟨ω, hω⟩, 0) := by
        apply eK.injective
        rw [LinearEquiv.apply_symm_apply]
        change ω = ω + 0
        exact (add_zero ω).symm
      change (LinearMap.fst ℂ K WK) (eK.symm ω) = ⟨ω, hω⟩
      rw [he]; rfl
    rw [LinearMap.coe_comp, Function.comp_apply, hproj]
    exact hsK ⟨ω, hω⟩
  let liftRaw := fun (j : ℕ) (hj : j + 1 ≤ n - 1) => Classical.choose (hlift_exists j hj)
  have hliftRaw := fun (j : ℕ) (hj : j + 1 ≤ n - 1) => Classical.choose_spec (hlift_exists j hj)
  exact
    { topSection := topSec
      topSection_spec := htopSpec
      cechLift := fun j hj =>
        { toFun := fun z J => liftRaw j hj (z J)
          map_add' := fun z₁ z₂ => by funext J; exact LinearMap.map_add (liftRaw j hj) (z₁ J) (z₂ J)
          map_smul' := fun c z => by funext J; exact LinearMap.map_smul (liftRaw j hj) c (z J) }
      cechLift_spec := fun j hj z hz => by
        funext J
        exact hliftRaw j hj (z J) (congr_fun hz J)
      botRetract := botRet
      botRetract_spec := hbotSpec }

/-- Recursively apply the zigzag steps from `C^{j+1, j}` down to `CechH0` for a sequence of
arbitrary linear operators `D : ∀ j < n, C^{j+1, j} →ₗ[ℂ] C^{j, j}`. -/
def zigzagFrom {n d : ℕ} {hn : 2 ≤ n} {U : VeroneseUlrichBundle n d} (Z : ZigzagData hn U)
    (D : ∀ j : ℕ, j < n → CechKoszul U.E d (j + 1) j →ₗ[ℂ] CechKoszul U.E d j j) :
    ∀ j : ℕ, j < n → CechKoszul U.E d (j + 1) j →ₗ[ℂ] CechH0 U.E (twistDeg d 0)
  | 0, hj => Z.botRetract.comp (D 0 hj)
  | j + 1, hj =>
      (zigzagFrom Z D j (by omega)).comp
        ((Z.cechLift j (by omega)).comp (D (j + 1) hj))

/-- Complete zigzag map `CechTopH →ₗ[ℂ] CechH0` associated with operators `D_0, ..., D_{n-1}`. -/
def zigzagGeneral {n d : ℕ} {hn : 2 ≤ n} {U : VeroneseUlrichBundle n d} (Z : ZigzagData hn U)
    (D : ∀ j : ℕ, j < n → CechKoszul U.E d (j + 1) j →ₗ[ℂ] CechKoszul U.E d j j) :
    CechTopH U.E (twistDeg d n) →ₗ[ℂ] CechH0 U.E (twistDeg d 0) :=
  (zigzagFrom Z D ((n - 2) + 1) (by omega)).comp
    ((castKoszulDeg U.E (by omega : n = ((n - 2) + 1) + 1)).toLinearMap.comp Z.topSection)

/-- The Čech–Koszul zigzag linear map `D(F) : H^{n-1}(F(-nd)) →ₗ[ℂ] H^0(F)` for an `n`-tuple `F`
of homogeneous forms of degree `d`. -/
def zigzagF {n d : ℕ} {hn : 2 ≤ n} {U : VeroneseUlrichBundle n d} (Z : ZigzagData hn U)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) :
    CechTopH U.E (twistDeg d n) →ₗ[ℂ] CechH0 U.E (twistDeg d 0) :=
  zigzagGeneral Z (fun j _ => koszulDiff U.E d F hF j j)

/-- Elementary basis zigzag operator for an `n`-tuple of coefficient indices
`vec : Fin n → CoeffIdx n d`. -/
def zigzagBasis {n d : ℕ} {hn : 2 ≤ n} {U : VeroneseUlrichBundle n d} (Z : ZigzagData hn U)
    (vec : Fin n → CoeffIdx n d) :
    CechTopH U.E (twistDeg d n) →ₗ[ℂ] CechH0 U.E (twistDeg d 0) :=
  zigzagGeneral Z (fun j hj => koszulDiffBasis U.E d j j (vec ⟨j, hj⟩))

/-- Multilinear expansion: `zigzagF Z (coeffsToForms u) = ∑ vec, (∏ t, u (vec t)) • zigzagBasis Z vec`. -/
theorem zigzagF_coeffsToForms {n d : ℕ} {hn : 2 ≤ n} {U : VeroneseUlrichBundle n d}
    (Z : ZigzagData hn U) (u : CoeffIdx n d → ℂ) :
    zigzagF Z (coeffsToForms u) (coeffsToForms_isHomogeneous u) =
      ∑ vec : Fin n → CoeffIdx n d, (∏ t : Fin n, u (vec t)) • zigzagBasis Z vec := by
  have hstep : ∀ (j : ℕ) (hj : j < n),
      zigzagFrom Z (fun i _ => koszulDiff U.E d (coeffsToForms u) (coeffsToForms_isHomogeneous u) i i) j hj =
      ∑ v : Fin (j + 1) → CoeffIdx n d,
        (∏ t : Fin (j + 1), u (v t)) •
          zigzagFrom Z (fun i _ =>
            if h : i < j + 1 then koszulDiffBasis U.E d i i (v ⟨i, h⟩) else 0) j hj := by
    intro j
    induction j with
    | zero =>
      intro hj
      apply LinearMap.ext; intro ω
      simp only [zigzagFrom, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
        LinearMap.smul_apply]
      rw [koszulDiff_coeffsToForms, map_sum]
      refine Finset.sum_bij (fun c _ => fun _ : Fin 1 => c)
        (fun _ _ => Finset.mem_univ _)
        (fun c₁ _ c₂ _ h => congr_fun h 0)
        (fun v _ => ⟨v 0, Finset.mem_univ _, by funext i; fin_cases i; rfl⟩)
        (fun c _ => by simp)
    | succ j ih =>
      intro hj
      have hj' : j < n := by omega
      apply LinearMap.ext; intro ω
      simp only [zigzagFrom, LinearMap.coe_comp, Function.comp_apply]
      rw [ih hj', koszulDiff_coeffsToForms, map_sum, map_sum]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_smul, Finset.smul_sum]
      have hprod :
          (∑ c : CoeffIdx n d, ∑ v : Fin (j + 1) → CoeffIdx n d,
            u c • (∏ t : Fin (j + 1), u (v t)) •
              zigzagFrom Z (fun i _ =>
                if h : i < j + 1 then koszulDiffBasis U.E d i i (v ⟨i, h⟩) else 0) j hj'
                (Z.cechLift j (by omega) (koszulDiffBasis U.E d (j + 1) (j + 1) c ω))) =
          ∑ w : Fin (j + 2) → CoeffIdx n d,
            (∏ t : Fin (j + 2), u (w t)) •
              zigzagFrom Z (fun i _ =>
                if h : i < j + 2 then koszulDiffBasis U.E d i i (w ⟨i, h⟩) else 0) (j + 1) hj ω := by
        rw [← Fintype.sum_prod_type']
        let e : (CoeffIdx n d × (Fin (j + 1) → CoeffIdx n d)) ≃ (Fin (j + 2) → CoeffIdx n d) :=
          { toFun := fun cv => Fin.snoc cv.2 cv.1
            invFun := fun w => (w (Fin.last (j + 1)), Fin.init w)
            left_inv := fun ⟨c, v⟩ => Prod.ext (by simp [Fin.snoc_last])
              (funext fun t => by simp [Fin.init, Fin.snoc_castSucc])
            right_inv := fun w => Fin.snoc_init_self w }
        refine Fintype.sum_equiv e _ _ fun ⟨c, v⟩ => ?_
        let w : Fin (j + 2) → CoeffIdx n d := e (c, v)
        have hw_cast : ∀ t : Fin (j + 1), w (Fin.castSucc t) = v t := fun t => by
          simp [w, e, Fin.snoc_castSucc]
        have hw_last : w (Fin.last (j + 1)) = c := by
          simp [w, e, Fin.snoc_last]
        have hprod_val : ∏ t : Fin (j + 2), u (w t) =
            u c * ∏ t : Fin (j + 1), u (v t) := by
          rw [Fin.prod_univ_castSucc, hw_last, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun t _ => by rw [hw_cast t]
        have hzig_eq : ∀ (k : ℕ) (hk : k ≤ j) (hk' : k < n),
            zigzagFrom Z (fun i _ =>
              if h : i < j + 1 then koszulDiffBasis U.E d i i (v ⟨i, h⟩) else 0) k hk' =
            zigzagFrom Z (fun i _ =>
              if h : i < j + 2 then koszulDiffBasis U.E d i i (w ⟨i, h⟩) else 0) k hk' := by
          intro k
          induction k with
          | zero =>
            intro _ _
            simp only [zigzagFrom]
            have h1 : 0 < j + 1 := by omega
            have h2 : 0 < j + 2 := by omega
            have hsnoc : w ⟨0, h2⟩ = v ⟨0, h1⟩ := hw_cast ⟨0, h1⟩
            simp only [h1, h2, ↓reduceDIte, hsnoc]
          | succ k ihk =>
            intro hk hk'
            simp only [zigzagFrom]
            rw [ihk (by omega) (by omega)]
            have h1 : k + 1 < j + 1 := by omega
            have h2 : k + 1 < j + 2 := by omega
            have hsnoc : w ⟨k + 1, h2⟩ = v ⟨k + 1, h1⟩ := hw_cast ⟨k + 1, h1⟩
            simp only [h1, h2, ↓reduceDIte, hsnoc]
        change u c • (∏ t : Fin (j + 1), u (v t)) • _ =
          (∏ t : Fin (j + 2), u (w t)) • _
        simp only [hprod_val, smul_smul, zigzagFrom, LinearMap.coe_comp, Function.comp_apply]
        have hlt : j + 1 < j + 2 := by omega
        simp only [hlt, ↓reduceDIte]
        have hlast : w ⟨j + 1, hlt⟩ = c := hw_last
        have hzig' := hzig_eq j le_rfl hj'
        dsimp only [w] at hlast hzig'
        rw [hlast, hzig']
      rw [hprod]
      rfl
  apply LinearMap.ext; intro x
  simp only [zigzagF, zigzagGeneral, LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rw [hstep ((n - 2) + 1) (by omega)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have hn_eq : ((n - 2) + 1) + 1 = n := by omega
  let eFin : (Fin (((n - 2) + 1) + 1) → CoeffIdx n d) ≃ (Fin n → CoeffIdx n d) :=
    Equiv.arrowCongr (finCongr hn_eq) (Equiv.refl _)
  refine Fintype.sum_equiv eFin _ _ fun v => ?_
  have hprod_eq : ∏ t : Fin (((n - 2) + 1) + 1), u (v t) = ∏ t : Fin n, u (eFin v t) := by
    refine Fintype.prod_equiv (finCongr hn_eq) _ _ fun t => ?_
    simp [eFin]
  rw [hprod_eq]
  congr 1
  have hzig_congr : ∀ (k : ℕ) (hk : k < n),
      zigzagFrom Z (fun i _ =>
        if h : i < ((n - 2) + 1) + 1 then koszulDiffBasis U.E d i i (v ⟨i, h⟩) else 0) k hk =
      zigzagFrom Z (fun i hi => koszulDiffBasis U.E d i i (eFin v ⟨i, hi⟩)) k hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [zigzagFrom]
      have h0 : 0 < ((n - 2) + 1) + 1 := by omega
      simp only [h0, ↓reduceDIte]
      have hv0 : eFin v ⟨0, hk⟩ = v ⟨0, h0⟩ := rfl
      rw [hv0]
    | succ k ihk =>
      intro hk
      simp only [zigzagFrom]
      rw [ihk (by omega)]
      have hk1 : k + 1 < ((n - 2) + 1) + 1 := by omega
      simp only [hk1, ↓reduceDIte]
      have hvk : eFin v ⟨k + 1, hk⟩ = v ⟨k + 1, hk1⟩ := rfl
      rw [hvk]
  rw [hzig_congr ((n - 2) + 1) (by omega)]
  rfl

/-- Chosen finite bases `b₀` of `H^0(F)` and `bₘ` of `H^{n-1}(F(-nd))`. -/
def ulrichBasisH0 {n d : ℕ} (U : VeroneseUlrichBundle n d) :
    Module.Basis (Fin (U.rank * d ^ (n - 1))) ℂ (CechH0 U.E (twistDeg d 0)) := by
  have := U.finDim_H0
  exact finBasisOfFinrankEqℂ (CechH0 U.E (twistDeg d 0)) U.finrank_H0

def ulrichBasisHm {n d : ℕ} (U : VeroneseUlrichBundle n d) :
    Module.Basis (Fin (U.rank * d ^ (n - 1))) ℂ (CechTopH U.E (twistDeg d n)) := by
  have := U.finDim_Hm
  exact finBasisOfFinrankEqℂ (CechTopH U.E (twistDeg d n)) U.finrank_Hm

/-- Explicit polynomial resultant matrix `D(u) ∈ M_{r d^{n-1}}(ℂ[u])` (`paper.tex` §2). -/
def resultantMatrix {n d : ℕ} (hn : 2 ≤ n) (U : VeroneseUlrichBundle n d) :
    Matrix (Fin (U.rank * d ^ (n - 1))) (Fin (U.rank * d ^ (n - 1))) (UnivRing n d) :=
  let Z := mkZigzagData hn U
  let b₀ := ulrichBasisH0 U
  let bₘ := ulrichBasisHm U
  fun row col =>
    ∑ vec : Fin n → CoeffIdx n d,
      MvPolynomial.C (LinearMap.toMatrix bₘ b₀ (zigzagBasis Z vec) row col) *
        ∏ t : Fin n, MvPolynomial.X (vec t)

/-- Every entry of `D(u)` is homogeneous of degree `n`. -/
lemma resultantMatrix_entry_isHomogeneous {n d : ℕ} (hn : 2 ≤ n) (U : VeroneseUlrichBundle n d)
    (row col : Fin (U.rank * d ^ (n - 1))) :
    (resultantMatrix hn U row col).IsHomogeneous n := by
  rw [← MvPolynomial.mem_homogeneousSubmodule]
  refine (MvPolynomial.homogeneousSubmodule (CoeffIdx n d) ℂ n).sum_mem fun vec _ => ?_
  rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.C_mul']
  have hprod : (∏ t : Fin n, (MvPolynomial.X (vec t) : UnivRing n d)).IsHomogeneous n := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun t : Fin n => (MvPolynomial.X (vec t) : UnivRing n d)) (fun _ => 1)
      (fun t _ => MvPolynomial.isHomogeneous_X ℂ (vec t))
    simpa using h
  exact (MvPolynomial.homogeneousSubmodule _ ℂ _).smul_mem _ hprod

/-- `det D(u)` is homogeneous of degree `r · n · d^{n-1}`. -/
lemma resultantMatrix_det_isHomogeneous {n d : ℕ} (hn : 2 ≤ n) (U : VeroneseUlrichBundle n d) :
    (resultantMatrix hn U).det.IsHomogeneous (U.rank * (n * d ^ (n - 1))) := by
  rw [Matrix.det_apply', ← MvPolynomial.mem_homogeneousSubmodule]
  refine (MvPolynomial.homogeneousSubmodule (CoeffIdx n d) ℂ _).sum_mem fun π _ => ?_
  rw [MvPolynomial.mem_homogeneousSubmodule]
  have hprod : (∏ i : Fin (U.rank * d ^ (n - 1)), resultantMatrix hn U (π i) i).IsHomogeneous
      (U.rank * (n * d ^ (n - 1))) := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin (U.rank * d ^ (n - 1)) => resultantMatrix hn U (π i) i) (fun _ => n)
      (fun i _ => resultantMatrix_entry_isHomogeneous hn U (π i) i)
    have hdeg : ∑ _i : Fin (U.rank * d ^ (n - 1)), n = U.rank * (n * d ^ (n - 1)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rwa [hdeg] at h
  have hcast : (((Equiv.Perm.sign π : ℤ) : UnivRing n d) *
      ∏ i : Fin (U.rank * d ^ (n - 1)), resultantMatrix hn U (π i) i) =
      ((Equiv.Perm.sign π : ℤ) : ℂ) •
        ∏ i : Fin (U.rank * d ^ (n - 1)), resultantMatrix hn U (π i) i := by
    simp [Algebra.smul_def]
  rw [hcast]
  exact (MvPolynomial.homogeneousSubmodule _ ℂ _).smul_mem _ hprod

/-- Specialization identity: evaluating `D(u)` at `u` gives the exact matrix of `zigzagF`. -/
theorem eval_resultantMatrix {n d : ℕ} (hn : 2 ≤ n) (U : VeroneseUlrichBundle n d)
    (u : CoeffIdx n d → ℂ) :
    (resultantMatrix hn U).map (MvPolynomial.eval u) =
      LinearMap.toMatrix (ulrichBasisHm U) (ulrichBasisH0 U)
        (zigzagF (mkZigzagData hn U) (coeffsToForms u) (coeffsToForms_isHomogeneous u)) := by
  ext row col
  rw [Matrix.map_apply]
  dsimp only [resultantMatrix]
  rw [map_sum, zigzagF_coeffsToForms, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun vec _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod, map_smul, Matrix.smul_apply, smul_eq_mul, mul_comm]
  simp [MvPolynomial.eval_X]

/-! ## 5. Diagram chase: invertibility off `{Res = 0}` and `det D(u) = c · Res(u)^r` -/

/-- Step-by-step zigzag trace by structural induction on `j`: given `w ∈ C^{j+1, j}` with
`d_Č (d_K w) = 0`, produces `z_i ∈ C^{i+1, i}` (`0 ≤ i ≤ j`) with `z_j = w`, `d_Č z_i = d_K z_{i+1}`,
and `zigzagFrom j w = d_K z_0`. -/
lemma zigzagFrom_trace {n d : ℕ} {hn : 2 ≤ n} {U : VeroneseUlrichBundle n d} (Z : ZigzagData hn U)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) :
    ∀ (j : ℕ) (hj : j < n) (w : CechKoszul U.E d (j + 1) j),
      cechDiffKoszul U.E d j j (koszulDiff U.E d F hF j j w) = 0 →
      ∃ z : ∀ i : ℕ, i ≤ j → CechKoszul U.E d (i + 1) i,
        z j le_rfl = w ∧
        (∀ (i : ℕ) (hi : i < j),
          cechDiffKoszul U.E d (i + 1) i (z i (le_of_lt hi)) =
            koszulDiff U.E d F hF (i + 1) (i + 1) (z (i + 1) (Nat.succ_le_of_lt hi))) ∧
        (zigzagFrom Z (fun i _ => koszulDiff U.E d F hF i i) j hj w).1 =
          cechKoszulZeroEquiv U.E d (koszulDiff U.E d F hF 0 0 (z 0 (Nat.zero_le j))) := by
  intro j
  induction j with
  | zero =>
    intro hj w hw
    refine ⟨fun i hi => by
        have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
        subst h0; exact w, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    exact Z.botRetract_spec _ hw
  | succ j ih =>
    intro hj w hw
    let w' : CechKoszul U.E d (j + 1) j :=
      Z.cechLift j (by omega) (koszulDiff U.E d F hF (j + 1) (j + 1) w)
    have hdw' : cechDiffKoszul U.E d (j + 1) j w' =
        koszulDiff U.E d F hF (j + 1) (j + 1) w :=
      Z.cechLift_spec j (by omega) _ hw
    have hw'_cond : cechDiffKoszul U.E d j j (koszulDiff U.E d F hF j j w') = 0 := by
      rw [koszulDiff_comm_cechDiff, hdw', koszulDiff_comp_koszulDiff]
    obtain ⟨z', hz'_top, hz'_step, hz'_bot⟩ := ih (by omega) w' hw'_cond
    refine ⟨fun i hi => if h : i ≤ j then z' i h else by
        have heq : i = j + 1 := by omega
        subst heq; exact w, ?_, ?_, ?_⟩
    · have hnot : ¬ j + 1 ≤ j := by omega
      simp [hnot]
    · intro i hi
      by_cases hij : i < j
      · have hle1 : i ≤ j := le_of_lt hij
        have hle2 : i + 1 ≤ j := Nat.succ_le_of_lt hij
        simp only [hle1, hle2, ↓reduceDIte]
        exact hz'_step i hij
      · have hij_eq : i = j := by omega
        subst hij_eq
        have hnot : ¬ i + 1 ≤ i := by omega
        simp only [le_rfl, hnot, ↓reduceDIte, hz'_top]
        exact hdw'
    · have h0le : 0 ≤ j := Nat.zero_le j
      simp only [h0le, ↓reduceDIte]
      exact hz'_bot

/-- Exact Čech–Koszul zigzag trace starting from `v ∈ H^{n-1}(F(-nd))`. -/
lemma zigzagF_trace {n d : ℕ} {hn : 2 ≤ n} {U : VeroneseUlrichBundle n d} (Z : ZigzagData hn U)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (v : CechTopH U.E (twistDeg d n)) :
    ∃ z : ∀ i : ℕ, i ≤ (n - 2) + 1 → CechKoszul U.E d (i + 1) i,
      Submodule.Quotient.mk ((cechKoszulTopEquiv U.E d).symm
        ((castKoszulDeg U.E (by omega : ((n - 2) + 1) + 1 = n))
          (z ((n - 2) + 1) le_rfl))) = v ∧
      (∀ (i : ℕ) (hi : i < (n - 2) + 1),
        cechDiffKoszul U.E d (i + 1) i (z i (le_of_lt hi)) =
          koszulDiff U.E d F hF (i + 1) (i + 1) (z (i + 1) (Nat.succ_le_of_lt hi))) ∧
      (zigzagF Z F hF v).1 =
        cechKoszulZeroEquiv U.E d (koszulDiff U.E d F hF 0 0 (z 0 (Nat.zero_le _))) := by
  let w : CechKoszul U.E d (((n - 2) + 1) + 1) ((n - 2) + 1) :=
    castKoszulDeg U.E (by omega : n = ((n - 2) + 1) + 1) (Z.topSection v)
  have hw : cechDiffKoszul U.E d ((n - 2) + 1) ((n - 2) + 1)
      (koszulDiff U.E d F hF ((n - 2) + 1) ((n - 2) + 1) w) = 0 := by
    rw [koszulDiff_comm_cechDiff]
    have h0 : cechDiffKoszul U.E d (((n - 2) + 1) + 1) ((n - 2) + 1) w = 0 := by
      funext J
      exact cechDiff_top_eq_zero U.E (twistDeg d (((n - 2) + 1) + 1)) (w J) hn
    rw [h0, map_zero]
  obtain ⟨z, hz_top, hz_step, hz_bot⟩ := zigzagFrom_trace Z F hF ((n - 2) + 1) (by omega) w hw
  refine ⟨z, ?_, hz_step, hz_bot⟩
  rw [hz_top]
  rw [castKoszulDeg_symm_apply U.E (by omega : n = ((n - 2) + 1) + 1)]
  exact Z.topSection_spec v

/-- Backwards diagram chase: when `¬ HasNontrivialZero F`, `zigzagF Z F hF` is injective! -/
theorem zigzagF_injective_of_no_zero {n d : ℕ} {hn : 2 ≤ n} {U : VeroneseUlrichBundle n d}
    (Z : ZigzagData hn U) {F : Fin n → FormRing n} (hF : ∀ b, (F b).IsHomogeneous d)
    (hno : ¬ HasNontrivialZero F) :
    Function.Injective (zigzagF Z F hF) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨z, hz_top, hz_step, hz_bot⟩ := zigzagF_trace Z F hF v
  have hdK0 : koszulDiff U.E d F hF 0 0 (z 0 (Nat.zero_le _)) = 0 := by
    apply (cechKoszulZeroEquiv U.E d).injective
    rw [map_zero, ← hz_bot, hv]
    rfl
  -- Inductively construct `y_k ∈ C^{k+2, k}` (`0 ≤ k ≤ n - 2`) with
  -- `d_K (z (k + 1) - d_Č y_k) = 0`
  have hind : ∀ (k : ℕ) (_hk : k ≤ n - 2),
      ∃ y : CechKoszul U.E d (k + 2) k,
        koszulDiff U.E d F hF (k + 1) (k + 1)
          (z (k + 1) (by omega) - cechDiffKoszul U.E d (k + 2) k y) = 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨y₀, hy₀⟩ := koszul_exact_of_no_zero U.E hF hno 0 0 (z 0 (Nat.zero_le _)) hdK0
      refine ⟨y₀, ?_⟩
      rw [map_sub, ← koszulDiff_comm_cechDiff, hy₀, hz_step 0 (by omega), sub_self]
    | succ k ih =>
      intro hk
      obtain ⟨yk, hyk⟩ := ih (by omega)
      obtain ⟨y_next, hy_next⟩ := koszul_exact_of_no_zero U.E hF hno (k + 1) (k + 1)
        (z (k + 1) (by omega) - cechDiffKoszul U.E d (k + 2) k yk) hyk
      refine ⟨y_next, ?_⟩
      rw [map_sub, ← koszulDiff_comm_cechDiff, hy_next, map_sub,
        cechDiffKoszul_comp, sub_zero, hz_step (k + 1) (by omega), sub_self]
  obtain ⟨y_last, hy_last⟩ := hind (n - 2) le_rfl
  have hdiff0 : z ((n - 2) + 1) le_rfl -
      cechDiffKoszul U.E d (((n - 2) + 1) + 1) (n - 2) y_last = 0 :=
    koszulDiff_top_injective_of_no_zero hn U.E hF hno ((n - 2) + 1) _ hy_last
  have hz_eq : z ((n - 2) + 1) le_rfl =
      cechDiffKoszul U.E d (((n - 2) + 1) + 1) (n - 2) y_last :=
    sub_eq_zero.mp hdiff0
  rw [← hz_top, Submodule.Quotient.mk_eq_zero, hz_eq]
  -- Unpack `y_last` on `Finset.univ` as a preimage under `cechDiff U.E (twistDeg d n) (n - 2)`
  have hcast_cech : ∀ (m : ℕ) (hm : m = n) (y : CechKoszul U.E d m (n - 2)),
      (cechKoszulTopEquiv U.E d).symm
        (castKoszulDeg U.E hm (cechDiffKoszul U.E d m (n - 2) y)) =
      cechDiff U.E (twistDeg d n) (n - 2)
        ((castKoszulDeg U.E hm y) ⟨Finset.univ, by simp⟩) := by
    intro m hm y
    subst hm
    rfl
  exact ⟨(castKoszulDeg U.E (by omega : ((n - 2) + 1) + 1 = n) y_last) ⟨Finset.univ, by simp⟩,
    (hcast_cech _ (by omega) y_last).symm⟩

/-- Off the resultant locus (`¬ HasNontrivialZero (coeffsToForms u)`), `det D(u) ≠ 0`. -/
theorem eval_resultantMatrix_det_ne_zero_of_no_zero {n d : ℕ} (hn : 2 ≤ n)
    (U : VeroneseUlrichBundle n d) (u : CoeffIdx n d → ℂ)
    (hno : ¬ HasNontrivialZero (coeffsToForms u)) :
    MvPolynomial.eval u (resultantMatrix hn U).det ≠ 0 := by
  have hev : MvPolynomial.eval u (resultantMatrix hn U).det =
      ((resultantMatrix hn U).map (MvPolynomial.eval u)).det := by
    change (MvPolynomial.eval u) (resultantMatrix hn U).det =
      ((MvPolynomial.eval u).mapMatrix (resultantMatrix hn U)).det
    exact RingHom.map_det (MvPolynomial.eval u) (resultantMatrix hn U)
  rw [hev, eval_resultantMatrix hn U u]
  have hinj := zigzagF_injective_of_no_zero (mkZigzagData hn U) (coeffsToForms_isHomogeneous u) hno
  have := U.finDim_H0
  have := U.finDim_Hm
  have hsurj : Function.Surjective
      (zigzagF (mkZigzagData hn U) (coeffsToForms u) (coeffsToForms_isHomogeneous u)) := by
    let f := zigzagF (mkZigzagData hn U) (coeffsToForms u) (coeffsToForms_isHomogeneous u)
    let g : (Fin (U.rank * d ^ (n - 1)) → ℂ) →ₗ[ℂ] (Fin (U.rank * d ^ (n - 1)) → ℂ) :=
      (ulrichBasisH0 U).equivFun.toLinearMap.comp
        (f.comp (ulrichBasisHm U).equivFun.symm.toLinearMap)
    have hginj : Function.Injective g :=
      (ulrichBasisH0 U).equivFun.injective.comp
        (hinj.comp (ulrichBasisHm U).equivFun.symm.injective)
    have hgsurj : Function.Surjective g :=
      (LinearMap.injective_iff_surjective (f := g)).mp hginj
    intro y
    obtain ⟨v, hv⟩ := hgsurj ((ulrichBasisH0 U).equivFun y)
    refine ⟨(ulrichBasisHm U).equivFun.symm v, ?_⟩
    exact (ulrichBasisH0 U).equivFun.injective hv
  have hbij : Function.Bijective
      (zigzagF (mkZigzagData hn U) (coeffsToForms u) (coeffsToForms_isHomogeneous u)) :=
    ⟨hinj, hsurj⟩
  let e := LinearEquiv.ofBijective _ hbij
  have hmul : LinearMap.toMatrix (ulrichBasisHm U) (ulrichBasisH0 U) e.toLinearMap *
      LinearMap.toMatrix (ulrichBasisH0 U) (ulrichBasisHm U) e.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, LinearMap.toMatrix_id]
  intro hdet0
  have h1 := congr_arg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at h1
  change (LinearMap.toMatrix (ulrichBasisHm U) (ulrichBasisH0 U) e.toLinearMap).det = 0 at hdet0
  rw [hdet0, zero_mul] at h1
  exact zero_ne_one h1

/-- The Fermat tuple `(x_0^d, ..., x_{n-1}^d)` has no nontrivial zero in `ℂ^n`. -/
lemma fermatTuple_no_zero (n d : ℕ) (_hd : 1 ≤ d) :
    ¬ HasNontrivialZero (fun i : Fin n => (MvPolynomial.X i : FormRing n) ^ d) := by
  rintro ⟨x, hx, hfx⟩
  apply hx
  ext i
  have hi := hfx i
  rw [map_pow, MvPolynomial.eval_X] at hi
  exact eq_zero_of_pow_eq_zero hi

/-- `det D(u)` is a nonzero polynomial in `UnivRing n d`. -/
lemma resultantMatrix_det_ne_zero {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (U : VeroneseUlrichBundle n d) :
    (resultantMatrix hn U).det ≠ 0 := by
  let F : Fin n → FormRing n := fun i => (MvPolynomial.X i : FormRing n) ^ d
  have hF : ∀ i, (F i).IsHomogeneous d := fun i => by
    simpa [one_mul] using (MvPolynomial.isHomogeneous_X ℂ i).pow d
  have hno : ¬ HasNontrivialZero (coeffsToForms (formsToCoeffs d F)) := by
    rw [coeffsToForms_formsToCoeffs F hF]
    exact fermatTuple_no_zero n d hd
  have hne := eval_resultantMatrix_det_ne_zero_of_no_zero hn U (formsToCoeffs d F) hno
  intro h0
  rw [h0, map_zero] at hne
  exact hne rfl

/-- **Verbatim Equation (2) of `paper.tex`**:
`det D(u) = c · Res(u)^r` for a nonzero scalar `c ∈ ℂ×`. -/
theorem det_resultantMatrix_eq_c_mul_res_pow {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (R : MacaulayResultant n d) (U : VeroneseUlrichBundle n d) :
    ∃ c : ℂ, c ≠ 0 ∧ (resultantMatrix hn U).det = MvPolynomial.C c * R.poly ^ U.rank := by
  refine R.eq_C_mul_pow_of_zeroLocus (by omega) hd (resultantMatrix_det_ne_zero hn hd U)
    (resultantMatrix_det_isHomogeneous hn U) ?_
  intro u hdet0
  rw [R.eval_eq_zero_iff]
  by_contra hno
  exact eval_resultantMatrix_det_ne_zero_of_no_zero hn U u hno hdet0

/-! ## 6. Bundle restriction `H^0(ℙ^m, E(k)) → H^0(Z, E|_Z(k))` and Equation (3) -/

/-- Transition matrix `g_{ij}` mapped into `ChartRing n {i, j} ⧸ overlapIdeal F hF i j`. -/
def gOverlapQuot {n r d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (E : StandardBundle n r) (i j : Fin n) :
    Matrix (Fin r) (Fin r) (ChartRing n {i, j} ⧸ overlapIdeal F hF i j) :=
  (E.g i j).map (Ideal.Quotient.mk (overlapIdeal F hF i j))

/-- Čech global sections `H^0(Z, E|_Z(k))` of the twisted bundle `E|_Z(k)` over the standard cover
`{D_+(x_i) ∩ Z}`. -/
def CechH0BundleZ {n r d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (E : StandardBundle n r) (k : ℕ) :
    Submodule ℂ (∀ i : Fin n, Fin r → ChartQuot F hF i) where
  carrier := { t | ∀ (i j : Fin n) (a : Fin r),
    Ideal.Quotient.mk (overlapIdeal F hF i j) (chartRatio i j ^ k) *
      (∑ b : Fin r, gOverlapQuot F hF E i j a b * chartRightToOverlapQuot F hF i j (t j b)) =
      chartToOverlapQuot F hF i j (t i a) }
  add_mem' {t₁ t₂} h₁ h₂ i j a := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, h₁ i j a, h₂ i j a]
  zero_mem' i j a := by simp
  smul_mem' c {t} ht i j a := by
    simp only [Pi.smul_apply, map_smul, mul_smul_comm, ← Finset.smul_sum, ht i j a]

/-- Gluing identity for any global section `s ∈ CechH0 E t`: `s_i = g_{ij} s_j`. -/
lemma cechH0_glue {n r : ℕ} {E : StandardBundle n r} {t : ℤ}
    (s : CechH0 E t) (i j : Fin n) (a : Fin r) :
    (s.1 (singletonSimplex i) a).1 =
      ∑ b : Fin r, E.gMat i j a b * (s.1 (singletonSimplex j) b).1 := by
  by_cases hij : i = j
  · subst hij
    simp only [E.gMat_self, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · let Sij : Simplex n 1 := ⟨{i, j}, Finset.card_pair hij⟩
    have hiS : i ∈ Sij.1 := by simp [Sij]
    have hjS : j ∈ Sij.1 := by simp [Sij]
    have hpair : Sij.1.attach = {⟨i, hiS⟩, ⟨j, hjS⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      exact (Finset.mem_insert.mp hx).imp id Finset.mem_singleton.mp
    have hne_att : (⟨i, hiS⟩ : { x // x ∈ Sij.1 }) ≠ ⟨j, hjS⟩ := fun h => hij (congr_arg Subtype.val h)
    have her_i : eraseSimplex Sij i hiS = singletonSimplex j := by
      apply Subtype.ext; ext x
      simp only [eraseSimplex, Sij, singletonSimplex, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · exact absurd rfl hne
        · rfl
      · rintro rfl; exact ⟨Ne.symm hij, Or.inr rfl⟩
    have her_j : eraseSimplex Sij j hjS = singletonSimplex i := by
      apply Subtype.ext; ext x
      simp only [eraseSimplex, Sij, singletonSimplex, Finset.mem_erase, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl⟩
        · rfl
        · exact absurd rfl hne
      · rintro rfl; exact ⟨hij, Or.inl rfl⟩
    have hvec0 : ∀ c : Fin r,
        altSign Sij.1 i • (∑ b : Fin r, E.gMat Sij.minIdx j c b * (s.1 (singletonSimplex j) b).1) +
        altSign Sij.1 j • (∑ b : Fin r, E.gMat Sij.minIdx i c b * (s.1 (singletonSimplex i) b).1) = 0 := by
      intro c
      have hsc : (cechDiff E t 0 s.1 Sij c).1 = 0 := by
        have h := LinearMap.mem_ker.mp s.2; rw [h]; rfl
      rw [cechDiff_apply_val, hpair, Finset.sum_pair hne_att, her_i, her_j,
        singletonSimplex_minIdx, singletonSimplex_minIdx] at hsc
      exact hsc
    have hsigns : altSign Sij.1 i = -altSign Sij.1 j := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hi0 : posIn Sij.1 i = 0 := by
          simp only [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact lt_irrefl _
          · rw [Finset.mem_singleton.mp hx']; exact not_lt.mpr (le_of_lt hlt)
        have hj1 : posIn Sij.1 j = 1 := by
          have hf : Sij.1.filter (· < j) = {i} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Sij, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | rfl, hxj⟩
              · rfl
              · exact absurd hxj (lt_irrefl _)
            · rintro rfl; exact ⟨Or.inl rfl, hlt⟩
          simp [posIn, hf]
        simp [altSign, hi0, hj1]
      · have hj0 : posIn Sij.1 j = 0 := by
          simp only [posIn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact not_lt.mpr (le_of_lt hgt)
          · rw [Finset.mem_singleton.mp hx']; exact lt_irrefl _
        have hi1 : posIn Sij.1 i = 1 := by
          have hf : Sij.1.filter (· < i) = {j} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Sij, Finset.mem_insert]
            constructor
            · rintro ⟨rfl | rfl, hxi⟩
              · exact absurd hxi (lt_irrefl _)
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, hgt⟩
          simp [posIn, hf]
        simp [altSign, hj0, hi1]
    have hvec_eq : ∀ c : Fin r,
        ∑ b : Fin r, E.gMat Sij.minIdx i c b * (s.1 (singletonSimplex i) b).1 =
        ∑ b : Fin r, E.gMat Sij.minIdx j c b * (s.1 (singletonSimplex j) b).1 := by
      intro c
      have h0 := hvec0 c
      rw [hsigns, neg_smul, ← sub_eq_neg_add, ← smul_sub] at h0
      have hne_s : altSign Sij.1 j ≠ 0 := pow_ne_zero _ (by norm_num)
      exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hne_s)
    have hleft : ∑ c : Fin r, E.gMat i Sij.minIdx a c *
        (∑ b : Fin r, E.gMat Sij.minIdx i c b * (s.1 (singletonSimplex i) b).1) =
        ∑ c : Fin r, E.gMat i Sij.minIdx a c *
        (∑ b : Fin r, E.gMat Sij.minIdx j c b * (s.1 (singletonSimplex j) b).1) :=
      Finset.sum_congr rfl fun c _ => by rw [hvec_eq c]
    have hsimp : ∀ (l : Fin n) (v : Fin r → LaurentPoly n),
        ∑ c : Fin r, E.gMat i Sij.minIdx a c * (∑ b : Fin r, E.gMat Sij.minIdx l c b * v b) =
        ∑ b : Fin r, E.gMat i l a b * v b := fun l v => by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      congr 1
      have hc := congr_fun (congr_fun (E.gMat_cocycle i Sij.minIdx l) a) b
      simpa [Matrix.mul_apply] using hc
    rw [hsimp i (fun b => (s.1 (singletonSimplex i) b).1),
      hsimp j (fun b => (s.1 (singletonSimplex j) b).1)] at hleft
    simpa [E.gMat_self, Matrix.one_apply] using hleft

/-- Restriction map `resBundle : H^0(ℙ^{n-1}, E(k)) → H^0(Z, E|_Z(k))`. -/
def resBundle {n r d : ℕ} (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d)
    (E : StandardBundle n r) (k : ℕ) :
    CechH0 E (k : ℤ) →ₗ[ℂ] CechH0BundleZ F hF E k where
  toFun s :=
    ⟨fun i a => Ideal.Quotient.mk (chartIdeal F hF i)
        (dehomogLaurent i k (s.1 (singletonSimplex i) a)), fun i j a => by
      have hL : ∀ b : Fin r, chartRightToOverlapQuot F hF i j
          (Ideal.Quotient.mk (chartIdeal F hF j) (dehomogLaurent j k (s.1 (singletonSimplex j) b))) =
          Ideal.Quotient.mk (overlapIdeal F hF i j)
            (Subalgebra.inclusion (chartRing_mono (by simp))
              (dehomogLaurent j k (s.1 (singletonSimplex j) b))) := fun _ => rfl
      have hR : chartToOverlapQuot F hF i j
          (Ideal.Quotient.mk (chartIdeal F hF i) (dehomogLaurent i k (s.1 (singletonSimplex i) a))) =
          Ideal.Quotient.mk (overlapIdeal F hF i j)
            (Subalgebra.inclusion (chartRing_mono (by simp))
              (dehomogLaurent i k (s.1 (singletonSimplex i) a))) := rfl
      simp_rw [hL, hR, gOverlapQuot, Matrix.map_apply, ← map_mul, ← map_sum, ← map_mul]
      congr 1
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum,
        Subalgebra.coe_inclusion, dehomogLaurent, LinearMap.coe_mk, AddHom.coe_mk]
      rw [cechH0_glue s i j a, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [chartRatio_pow_eq]
      have hexp : AddMonoidAlgebra.single ((k : ℤ) • (stdExp j - stdExp i)) (1 : ℂ) *
          laurentXPow j (-(k : ℤ)) = laurentXPow i (-(k : ℤ)) := by
        simp only [laurentXPow, AddMonoidAlgebra.single_mul_single, mul_one]
        congr 1
        ext c
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
      change AddMonoidAlgebra.single ((k : ℤ) • (stdExp j - stdExp i)) 1 *
          (E.gMat i j a b * ((s.1 (singletonSimplex j) b).1 * laurentXPow j (-(k : ℤ)))) =
        E.gMat i j a b * (s.1 (singletonSimplex j) b).1 * laurentXPow i (-(k : ℤ))
      calc AddMonoidAlgebra.single ((k : ℤ) • (stdExp j - stdExp i)) 1 *
            (E.gMat i j a b * ((s.1 (singletonSimplex j) b).1 * laurentXPow j (-(k : ℤ))))
          = E.gMat i j a b * (s.1 (singletonSimplex j) b).1 *
            (AddMonoidAlgebra.single ((k : ℤ) • (stdExp j - stdExp i)) 1 *
              laurentXPow j (-(k : ℤ))) := by ring
      _ = E.gMat i j a b * (s.1 (singletonSimplex j) b).1 * laurentXPow i (-(k : ℤ)) := by
            rw [hexp]⟩
  map_add' s₁ s₂ := by
    apply Subtype.ext; funext i a
    change Ideal.Quotient.mk (chartIdeal F hF i)
        (dehomogLaurent i k (s₁.1 (singletonSimplex i) a + s₂.1 (singletonSimplex i) a)) =
      Ideal.Quotient.mk (chartIdeal F hF i) (dehomogLaurent i k (s₁.1 (singletonSimplex i) a)) +
      Ideal.Quotient.mk (chartIdeal F hF i) (dehomogLaurent i k (s₂.1 (singletonSimplex i) a))
    rw [← map_add]
    congr 1
    exact map_add (dehomogLaurent i k) _ _
  map_smul' c s := by
    apply Subtype.ext; funext i a
    change Ideal.Quotient.mk (chartIdeal F hF i)
        (dehomogLaurent i k (c • s.1 (singletonSimplex i) a)) =
      c • Ideal.Quotient.mk (chartIdeal F hF i) (dehomogLaurent i k (s.1 (singletonSimplex i) a))
    rw [← Ideal.Quotient.mkₐ_eq_mk ℂ, ← map_smul]
    congr 1
    exact map_smul (dehomogLaurent i k) c _

/-- Unconditional inclusion `im(D(f)) ⊆ ker(H^0(ℙ^m, E(d-1)) → H^0(Z, E|_Z(d-1)))`. -/
theorem range_zigzagF_le_ker_resBundle {n d : ℕ} {hn : 2 ≤ n} (hd : 1 ≤ d)
    {U : VeroneseUlrichBundle n d} (Z : ZigzagData hn U)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) :
    LinearMap.range (zigzagF Z F hF) ≤
      LinearMap.ker (resBundle F hF U.E (d - 1)) := by
  rintro _ ⟨v, rfl⟩
  change resBundle F hF U.E (d - 1) (zigzagF Z F hF v) = 0
  obtain ⟨z, _, _, hz_bot⟩ := zigzagF_trace Z F hF v
  apply Subtype.ext; funext i a
  change Ideal.Quotient.mk (chartIdeal F hF i)
    (dehomogLaurent i (d - 1) ((zigzagF Z F hF v).1 (singletonSimplex i) a)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, chartIdeal, Ideal.mem_span_range_iff_exists_fun]
  let z0 := z 0 (Nat.zero_le _)
  have h1 : ∀ b : Fin n,
      (z0 ⟨{b}, Finset.card_singleton b⟩ (singletonSimplex i) a).1 * laurentXPow i 1 ∈
        ChartRing n {i} := by
    intro b α hα
    obtain ⟨u', hu', v', hv', rfl⟩ := Finset.mem_add.mp
      (AddMonoidAlgebra.support_coeff_mul_subset
        (z0 ⟨{b}, Finset.card_singleton b⟩ (singletonSimplex i) a).1 (laurentXPow i 1) hα)
    have hu'' := (z0 ⟨{b}, Finset.card_singleton b⟩ (singletonSimplex i) a).2 u' hu'
    rw [laurentXPow, AddMonoidAlgebra.coeff_single] at hv'
    have hv_eq : v' = (1 : ℤ) • stdExp i := Finset.mem_singleton.mp (Finsupp.support_single_subset hv')
    subst hv_eq
    refine ⟨?_, fun j hj => ?_⟩
    · rw [laurentDeg_add, hu''.1, twistDeg_one hd, laurentDeg_zsmul, laurentDeg_stdExp]; ring
    · have hji : j ≠ i := by simpa using hj
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdExp, Pi.single_eq_of_ne hji,
        mul_zero, add_zero]
      exact hu''.2 j hj
  refine ⟨fun b => ⟨(z0 ⟨{b}, Finset.card_singleton b⟩ (singletonSimplex i) a).1 * laurentXPow i 1,
      h1 b⟩, Subtype.ext ?_⟩
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, dehomogChart, dehomog,
    dehomogLaurent, LinearMap.coe_mk, AddHom.coe_mk]
  have hval : ((zigzagF Z F hF v).1 (singletonSimplex i) a).1 =
      ∑ b : Fin n, formToLaurent n (F b) *
        (z0 ⟨{b}, Finset.card_singleton b⟩ (singletonSimplex i) a).1 := by
    rw [hz_bot]
    change (koszulDiff U.E d F hF 0 0 z0 ⟨∅, Finset.card_empty⟩ (singletonSimplex i) a).1 = _
    rw [koszulDiff_apply_val]
    refine Finset.sum_bij (fun b _ => b.1)
      (fun _ _ => Finset.mem_univ _)
      (fun b₁ _ b₂ _ h => Subtype.ext h)
      (fun b _ => ⟨⟨b, by simp⟩, Finset.mem_attach _ _, rfl⟩)
      (fun b _ => ?_)
    have hsign : altSign (insert b.1 ∅) b.1 = 1 := by
      simp [altSign, posIn, Finset.filter_singleton]
    have hKeq : insertKIdx ⟨∅, Finset.card_empty⟩ b.1 (Finset.mem_compl.mp b.2) =
        ⟨{b.1}, Finset.card_singleton b.1⟩ := Subtype.ext (by simp [insertKIdx])
    rw [hsign, one_smul, hKeq]
  rw [hval, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hexp : laurentXPow i 1 * laurentXPow i (-(d : ℤ)) = laurentXPow i (-((d - 1 : ℕ) : ℤ)) := by
    rw [laurentXPow_add]; congr 1; omega
  calc (z0 ⟨{b}, Finset.card_singleton b⟩ (singletonSimplex i) a).1 * laurentXPow i 1 *
        (formToLaurent n (F b) * laurentXPow i (-(d : ℤ)))
      = formToLaurent n (F b) * (z0 ⟨{b}, Finset.card_singleton b⟩ (singletonSimplex i) a).1 *
        (laurentXPow i 1 * laurentXPow i (-(d : ℤ))) := by ring
  _ = formToLaurent n (F b) * (z0 ⟨{b}, Finset.card_singleton b⟩ (singletonSimplex i) a).1 *
        laurentXPow i (-((d - 1 : ℕ) : ℤ)) := by rw [hexp]

private lemma rank_toMatrix_eq_finrank_range {V W : Type*} {N : ℕ}
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (b₁ : Module.Basis (Fin N) ℂ V) (b₂ : Module.Basis (Fin N) ℂ W) (f : V →ₗ[ℂ] W) :
    (LinearMap.toMatrix b₁ b₂ f).rank = Module.finrank ℂ (LinearMap.range f) := by
  rw [Matrix.rank_eq_finrank_range_toLin _ b₂ b₁, Matrix.toLin_toMatrix]

private lemma finrank_range_add_finrank_ker_via_basis {V W : Type*} {N : ℕ}
    [AddCommMonoid V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (b : Module.Basis (Fin N) ℂ V) (f : V →ₗ[ℂ] W) :
    Module.finrank ℂ (LinearMap.range f) + Module.finrank ℂ (LinearMap.ker f) = N := by
  let g : (Fin N → ℂ) →ₗ[ℂ] W := f.comp b.equivFun.symm.toLinearMap
  have hrange : LinearMap.range g = LinearMap.range f := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨b.equivFun.symm x, rfl⟩
    · rintro ⟨v, rfl⟩; exact ⟨b.equivFun v, by simp [g]⟩
  have hker : Module.finrank ℂ (LinearMap.ker g) = Module.finrank ℂ (LinearMap.ker f) := by
    let eKer : LinearMap.ker g ≃ₗ[ℂ] LinearMap.ker f :=
      { toFun := fun x => ⟨b.equivFun.symm x.1, x.2⟩
        invFun := fun y => ⟨b.equivFun y.1, by simp [g, LinearMap.mem_ker.mp y.2]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        left_inv := fun _ => Subtype.ext (b.equivFun.apply_symm_apply _)
        right_inv := fun _ => Subtype.ext (b.equivFun.symm_apply_apply _) }
    exact eKer.finrank_eq
  rw [← hrange, ← hker, finrank_range_eq_finrank_quotKer_monoid g,
    Submodule.finrank_quotient_add_finrank, Module.finrank_fin_fun]

private lemma finrank_mono_via_basis {V : Type*} {N : ℕ} [AddCommMonoid V] [Module ℂ V]
    (b : Module.Basis (Fin N) ℂ V) {p q : Submodule ℂ V} (h : p ≤ q) :
    Module.finrank ℂ p ≤ Module.finrank ℂ q := by
  have h1 := (Submodule.equivMapOfInjective b.equivFun.toLinearMap b.equivFun.injective p).finrank_eq
  have h2 := (Submodule.equivMapOfInjective b.equivFun.toLinearMap b.equivFun.injective q).finrank_eq
  rw [h1, h2]
  exact Submodule.finrank_mono (Submodule.map_mono h)

lemma zigzagF_congr {n d : ℕ} {hn : 2 ≤ n} {U : VeroneseUlrichBundle n d} (Z : ZigzagData hn U)
    {F₁ F₂ : Fin n → FormRing n} (h₁ : ∀ b, (F₁ b).IsHomogeneous d)
    (h₂ : ∀ b, (F₂ b).IsHomogeneous d) (heq : F₁ = F₂) :
    zigzagF Z F₁ h₁ = zigzagF Z F₂ h₂ := by
  subst heq; rfl

/-- **Verbatim Equation (3) of `paper.tex`**:
`dim im(H^0(ℙ^m, E(d-1)) → H^0(Z, E|_Z(d-1))) ≤ corank D(f)`. -/
theorem corank_resultantMatrix_ge_finrank_resBundle {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (U : VeroneseUlrichBundle n d)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) :
    Module.finrank ℂ (LinearMap.range (resBundle F hF U.E (d - 1))) ≤
      U.rank * d ^ (n - 1) -
        ((resultantMatrix hn U).map (MvPolynomial.eval (formsToCoeffs d F))).rank := by
  let Z := mkZigzagData hn U
  have hmat : (resultantMatrix hn U).map (MvPolynomial.eval (formsToCoeffs d F)) =
      LinearMap.toMatrix (ulrichBasisHm U) (ulrichBasisH0 U) (zigzagF Z F hF) := by
    rw [eval_resultantMatrix hn U (formsToCoeffs d F)]
    rw [zigzagF_congr Z _ hF (coeffsToForms_formsToCoeffs F hF)]
  have hrank : ((resultantMatrix hn U).map (MvPolynomial.eval (formsToCoeffs d F))).rank =
      Module.finrank ℂ (LinearMap.range (zigzagF Z F hF)) := by
    rw [hmat]
    exact rank_toMatrix_eq_finrank_range (ulrichBasisHm U) (ulrichBasisH0 U) (zigzagF Z F hF)
  have hinc := range_zigzagF_le_ker_resBundle hd Z F hF
  have hle_ker : Module.finrank ℂ (LinearMap.range (zigzagF Z F hF)) ≤
      Module.finrank ℂ (LinearMap.ker (resBundle F hF U.E (d - 1))) :=
    finrank_mono_via_basis (ulrichBasisH0 U) hinc
  have hquot_res : Module.finrank ℂ (LinearMap.range (resBundle F hF U.E (d - 1))) +
      Module.finrank ℂ (LinearMap.ker (resBundle F hF U.E (d - 1))) =
      U.rank * d ^ (n - 1) :=
    finrank_range_add_finrank_ker_via_basis (ulrichBasisH0 U) (resBundle F hF U.E (d - 1))
  rw [hrank]
  omega

/-- Combined Equations (2)+(3) of `paper.tex` + determinant corank lower bound:
`dim im(H^0(ℙ^m, E(d-1)) → H^0(Z, E|_Z(d-1))) ≤ r · mult_f Res`. -/
theorem rank_mul_polyMult_ge_finrank_resBundle {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    (R : MacaulayResultant n d) (U : VeroneseUlrichBundle n d)
    (F : Fin n → FormRing n) (hF : ∀ b, (F b).IsHomogeneous d) :
    Module.finrank ℂ (LinearMap.range (resBundle F hF U.E (d - 1))) ≤
      U.rank * polyMult (formsToCoeffs d F) R.poly := by
  obtain ⟨c, hc, hdet⟩ := det_resultantMatrix_eq_c_mul_res_pow hn hd R U
  have hmult_eq : polyMult (formsToCoeffs d F) (resultantMatrix hn U).det =
      U.rank * polyMult (formsToCoeffs d F) R.poly := by
    rw [hdet, polyMult_C_mul _ hc (pow_ne_zero U.rank R.ne_zero), polyMult_pow _ R.ne_zero]
  have hcorank := polyMult_det_ge_corank (resultantMatrix hn U) (formsToCoeffs d F)
    (resultantMatrix_det_ne_zero hn hd U)
  have hres := corank_resultantMatrix_ge_finrank_resBundle hn hd U F hF
  omega

end Galuppi
