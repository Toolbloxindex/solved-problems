module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Core Definitions for Zero-Sum Incidence Identities and Davenport Constants

This module defines the fundamental objects from Section 1 and Section 2 of
*Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness,
and Exact Thresholds for Elementary Abelian 2-Groups*:

- `zeroSets U`: the family `Z(U)` of nonempty zero-sum index subsets of `U : Fin N -> G`.
- `davenportConst G`: the Davenport constant `D(G)`.
- `davenportStar G`: the invariant-factor basis lower bound `D^*(G) = 1 + sum (n_i - 1)`,
  proved invariant-factor well-defined via existence and uniqueness of invariant factors.
- `IncidenceIdentity R U t` and `HasIncidenceIdentity R U t`: degree-`t` incidence identities
  over any commutative ring `R`.
- `Separator R U t` and `HasSeparator R U t`: degree-`t` separator polynomials over `R`.
- `kappa G K t`: the incidence threshold `kappa_t(G; K)`.
-/

@[expose] public section

namespace DavenportIncidence

open Finset

section ZeroSets

variable {G : Type*} [AddCommGroup G]

/-- Predicate that a subset `E` of indices is a nonempty zero-sum subsequence of `U`. -/
def IsZeroSet {N : ℕ} (U : Fin N → G) (E : Finset (Fin N)) : Prop :=
  E.Nonempty ∧ ∑ j ∈ E, U j = 0

/-- The finite family `Z(U)` of all nonempty zero-sum index subsets of `U`. -/
noncomputable def zeroSets {N : ℕ} (U : Fin N → G) : Finset (Finset (Fin N)) := by
  classical
  exact Finset.univ.filter (IsZeroSet U)

@[simp]
theorem mem_zeroSets {N : ℕ} (U : Fin N → G) (E : Finset (Fin N)) :
    E ∈ zeroSets U ↔ E.Nonempty ∧ ∑ j ∈ E, U j = 0 := by
  classical
  simp [zeroSets, IsZeroSet]

theorem zeroSets_map_addEquiv {G' : Type*} [AddCommGroup G'] (e : G ≃+ G')
    {N : ℕ} (U : Fin N → G) :
    zeroSets (e ∘ U) = zeroSets U := by
  ext E
  simp only [mem_zeroSets, Function.comp_apply]
  constructor
  · rintro ⟨hne, hsum⟩
    refine ⟨hne, ?_⟩
    apply e.injective
    rw [map_sum, hsum, map_zero]
  · rintro ⟨hne, hsum⟩
    refine ⟨hne, ?_⟩
    rw [← map_sum, hsum, map_zero]

/-- Every sequence of length `L` over `G` contains a nonempty zero-sum subsequence. -/
def HasZeroSumSeq (G : Type*) [AddCommGroup G] (L : ℕ) : Prop :=
  ∀ U : Fin L → G, (zeroSets U).Nonempty

theorem hasZeroSumSeq_of_le {M N : ℕ} (hMN : M ≤ N) (hM : HasZeroSumSeq G M) :
    HasZeroSumSeq G N := by
  intro U
  let U' : Fin M → G := fun i => U (Fin.castLE hMN i)
  obtain ⟨E, hE⟩ := hM U'
  rw [mem_zeroSets] at hE
  refine ⟨E.map (Fin.castLEEmb hMN), ?_⟩
  rw [mem_zeroSets]
  refine ⟨hE.1.map, ?_⟩
  rw [Finset.sum_map]
  exact hE.2

/-- Pigeonhole upper bound: every sequence of length `|G|` over a finite abelian group `G`
contains a nonempty zero-sum subsequence. -/
theorem hasZeroSumSeq_card (G : Type*) [AddCommGroup G] [Fintype G] :
    HasZeroSumSeq G (Fintype.card G) := by
  intro U
  let prefixSum : Fin (Fintype.card G + 1) → G := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < k.val), U i
  have hcard : Fintype.card G < Fintype.card (Fin (Fintype.card G + 1)) := by simp
  obtain ⟨a, b, hab, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt prefixSum hcard
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm hEq.symm (by omega)
  let E : Finset (Fin (Fintype.card G)) :=
    Finset.univ.filter (fun i => a.val ≤ i.val ∧ i.val < b.val)
  have hsub : Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < a.val) ⊆
      Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < b.val) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    omega
  have hsdiff :
      Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < b.val) \
        Finset.univ.filter (fun i : Fin (Fintype.card G) => i.val < a.val) = E := by
    ext i
    simp only [E, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hsum : ∑ i ∈ E, U i = 0 := by
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
    exact sub_eq_zero.mpr hEq.symm
  have hne : E.Nonempty := by
    refine ⟨⟨a.val, by omega⟩, ?_⟩
    simp [E, hlt]
  exact ⟨E, (mem_zeroSets U E).mpr ⟨hne, hsum⟩⟩

theorem exists_davenport_bound (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ L : ℕ, 1 ≤ L ∧ HasZeroSumSeq G L :=
  ⟨Fintype.card G, Fintype.card_pos, hasZeroSumSeq_card G⟩

/-- The Davenport constant `D(G)` of a finite additive commutative group `G`: the least
positive integer `L` such that every `L`-term sequence over `G` contains a nonempty
zero-sum subsequence. -/
noncomputable def davenportConst (G : Type*) [AddCommGroup G] [Fintype G] : ℕ := by
  classical
  exact Nat.find (exists_davenport_bound G)

theorem davenportConst_pos (G : Type*) [AddCommGroup G] [Fintype G] :
    1 ≤ davenportConst G := by
  classical
  exact (Nat.find_spec (exists_davenport_bound G)).1

theorem davenportConst_spec (G : Type*) [AddCommGroup G] [Fintype G] :
    HasZeroSumSeq G (davenportConst G) := by
  classical
  exact (Nat.find_spec (exists_davenport_bound G)).2

theorem davenportConst_le_of_hasZeroSumSeq {G : Type*} [AddCommGroup G] [Fintype G]
    {L : ℕ} (hL : 1 ≤ L) (h : HasZeroSumSeq G L) :
    davenportConst G ≤ L := by
  classical
  exact Nat.find_min' (exists_davenport_bound G) ⟨hL, h⟩

theorem davenportConst_le_card (G : Type*) [AddCommGroup G] [Fintype G] :
    davenportConst G ≤ Fintype.card G :=
  davenportConst_le_of_hasZeroSumSeq Fintype.card_pos (hasZeroSumSeq_card G)

theorem exists_zeroSumFree_of_lt_davenportConst {G : Type*} [AddCommGroup G] [Fintype G]
    {L : ℕ} (hL : L < davenportConst G) :
    ∃ U : Fin L → G, zeroSets U = ∅ := by
  classical
  by_cases h0 : L = 0
  · subst h0
    refine ⟨Fin.elim0, ?_⟩
    ext E
    simp only [mem_zeroSets, Finset.notMem_empty, iff_false, not_and]
    intro hne
    obtain ⟨x, _⟩ := hne
    exact Fin.elim0 x
  · have hnot : ¬ (1 ≤ L ∧ HasZeroSumSeq G L) :=
      Nat.find_min (exists_davenport_bound G) hL
    have hnotZ : ¬ HasZeroSumSeq G L := fun hz => hnot ⟨by omega, hz⟩
    unfold HasZeroSumSeq at hnotZ
    push Not at hnotZ
    obtain ⟨U, hU⟩ := hnotZ
    exact ⟨U, hU⟩

theorem lt_davenportConst_of_zeroSumFree {G : Type*} [AddCommGroup G] [Fintype G]
    {L : ℕ} (U : Fin L → G) (hU : zeroSets U = ∅) :
    L < davenportConst G := by
  by_contra h
  push Not at h
  have hZ := hasZeroSumSeq_of_le h (davenportConst_spec G) U
  rw [hU] at hZ
  exact Finset.not_nonempty_empty hZ

theorem davenportConst_eq_of_addEquiv {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') :
    davenportConst G = davenportConst G' := by
  have hiff : ∀ L, HasZeroSumSeq G L ↔ HasZeroSumSeq G' L := by
    intro L
    constructor
    · intro h U'
      obtain ⟨E, hE⟩ := h (e.symm ∘ U')
      refine ⟨E, ?_⟩
      have h1 := zeroSets_map_addEquiv e (e.symm ∘ U')
      have hcomp : e ∘ (e.symm ∘ U') = U' := by
        ext i; simp
      rw [hcomp] at h1
      rwa [h1]
    · intro h U
      obtain ⟨E, hE⟩ := h (e ∘ U)
      refine ⟨E, ?_⟩
      rwa [zeroSets_map_addEquiv] at hE
  apply le_antisymm
  · exact davenportConst_le_of_hasZeroSumSeq (davenportConst_pos G')
      ((hiff _).mpr (davenportConst_spec G'))
  · exact davenportConst_le_of_hasZeroSumSeq (davenportConst_pos G)
      ((hiff _).mp (davenportConst_spec G))

theorem davenportConst_of_subsingleton (G : Type*) [AddCommGroup G] [Fintype G]
    [Subsingleton G] : davenportConst G = 1 := by
  apply le_antisymm
  · exact davenportConst_le_of_hasZeroSumSeq le_rfl (fun U =>
      ⟨{0}, (mem_zeroSets U {0}).mpr ⟨Finset.singleton_nonempty 0, by simp [Subsingleton.elim (U 0) 0]⟩⟩)
  · exact davenportConst_pos G

theorem two_le_davenportConst_of_nontrivial (G : Type*) [AddCommGroup G] [Fintype G]
    [Nontrivial G] : 2 ≤ davenportConst G := by
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  have h1 : 1 < davenportConst G := by
    apply lt_davenportConst_of_zeroSumFree (fun _ : Fin 1 => g)
    ext E
    simp only [mem_zeroSets, Finset.notMem_empty, iff_false, not_and]
    intro hne
    have hE : E = {0} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim x 0
      · rintro rfl
        obtain ⟨y, hy⟩ := hne
        rwa [Subsingleton.elim 0 y]
    rw [hE, Finset.sum_singleton]
    exact hg
  omega

end ZeroSets

section InvariantFactors

/-!
### Existence and uniqueness of invariant factors and `D^*(G)`

We prove that every finite additive commutative group `G` admits an invariant-factor
decomposition `G ≃+ ∀ i : Fin r, ZMod (n i)` with `1 < n 0 ∣ n 1 ∣ ... ∣ n (r-1)`,
and that `1 + ∑ i, (n i - 1)` is uniquely determined by `G` (even allowing `n i = 1`).
-/

/-- Invariant-factor decomposition predicate for a finite additive commutative group. -/
def IsInvariantFactors (G : Type*) [AddCommGroup G] (r : ℕ) (n : Fin r → ℕ) : Prop :=
  (∀ i, 1 < n i) ∧ (∀ i j : Fin r, i ≤ j → n i ∣ n j) ∧
    Nonempty (G ≃+ ∀ i : Fin r, ZMod (n i))

/-- Number of elements `x` in `ZMod d` with `k • x = 0` equals `Nat.gcd k d` for `d > 0`. -/
lemma card_nsmul_eq_zero_zmod {d : ℕ} [NeZero d] (k : ℕ) :
    Fintype.card {x : ZMod d // k • x = 0} = Nat.gcd k d := by
  have hd : 0 < d := NeZero.pos d
  let g := Nat.gcd k d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hd
  let q := d / g
  have hqg : q * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_right k d)
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right k d)) hg_pos
  have hcop : Nat.Coprime (k / g) q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hkg : (k / g) * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k d)
  let f : Fin g → {x : ZMod d // k • x = 0} := fun j =>
    ⟨((j.val * q : ℕ) : ZMod d), by
      rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      have : k * (j.val * q) = d * ((k / g) * j.val) := by
        calc k * (j.val * q) = ((k / g) * g) * (j.val * q) := by rw [hkg]
          _ = (q * g) * ((k / g) * j.val) := by ring
          _ = d * ((k / g) * j.val) := by rw [hqg]
      exact ⟨(k / g) * j.val, this⟩⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hval : ((a.val * q : ℕ) : ZMod d) = ((b.val * q : ℕ) : ZMod d) :=
        congrArg Subtype.val hab
      have ha_lt : a.val * q < d := by
        calc a.val * q < g * q := Nat.mul_lt_mul_of_pos_right a.isLt hq_pos
          _ = d := by rw [mul_comm, hqg]
      have hb_lt : b.val * q < d := by
        calc b.val * q < g * q := Nat.mul_lt_mul_of_pos_right b.isLt hq_pos
          _ = d := by rw [mul_comm, hqg]
      have heq_nat : a.val * q = b.val * q := by
        have h1 := congrArg ZMod.val hval
        rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_natCast_of_lt hb_lt] at h1
        exact h1
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hq_pos heq_nat)
    · rintro ⟨x, hx⟩
      have hdvd : d ∣ k * x.val := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul]
        exact hx
      have hqdvd : q ∣ (k / g) * x.val := by
        have h1 : q * g ∣ ((k / g) * x.val) * g := by
          rw [hqg]
          have hmul : k * x.val = ((k / g) * x.val) * g := by
            calc k * x.val = ((k / g) * g) * x.val := by rw [hkg]
              _ = ((k / g) * x.val) * g := by ring
          rw [← hmul]
          exact hdvd
        exact (Nat.mul_dvd_mul_iff_right hg_pos).mp h1
      have hqx : q ∣ x.val := hcop.symm.dvd_of_dvd_mul_left hqdvd
      obtain ⟨j, hj⟩ := hqx
      have hj_lt : j < g := by
        have hxl : x.val < d := ZMod.val_lt x
        rw [hj, ← hqg] at hxl
        exact Nat.lt_of_mul_lt_mul_left hxl
      refine ⟨⟨j, hj_lt⟩, Subtype.ext ?_⟩
      change ((j * q : ℕ) : ZMod d) = x
      rw [mul_comm, ← hj, ZMod.natCast_zmod_val]
  rw [← Fintype.card_of_bijective hf_bij, Fintype.card_fin]

/-- Exact formula `Nat.gcd (p^k) d = p^(min k (d.factorization p))` for prime `p` and `d ≠ 0`. -/
lemma gcd_prime_pow_eq {p d : ℕ} (hp : p.Prime) (hd : d ≠ 0) (k : ℕ) :
    Nat.gcd (p ^ k) d = p ^ min k (d.factorization p) := by
  have hgcd_ne : Nat.gcd (p ^ k) d ≠ 0 := (Nat.gcd_pos_of_pos_right _ (Nat.pos_of_ne_zero hd)).ne'
  have hpow_ne : p ^ min k (d.factorization p) ≠ 0 := (pow_pos hp.pos _).ne'
  apply Nat.eq_of_factorization_eq hgcd_ne hpow_ne
  intro q
  rw [Nat.factorization_gcd (pow_pos hp.pos k).ne' hd, Finsupp.inf_apply, hp.factorization_pow,
      hp.factorization_pow]
  simp only [Finsupp.single_apply]
  by_cases hq : p = q
  · subst hq; simp
  · simp [hq]

/-- Ratio of `gcd (p^(k+1)) d` to `gcd (p^k) d` detects whether `p^(k+1) ∣ d`. -/
lemma gcd_prime_pow_succ {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (k : ℕ) :
    Nat.gcd (p ^ (k + 1)) d =
      (if p ^ (k + 1) ∣ d then p else 1) * Nat.gcd (p ^ k) d := by
  have hd0 : d ≠ 0 := hd.ne'
  rw [gcd_prime_pow_eq hp hd0 (k + 1), gcd_prime_pow_eq hp hd0 k]
  by_cases h : p ^ (k + 1) ∣ d
  · simp only [h, ↓reduceIte]
    have hle : k + 1 ≤ d.factorization p :=
      (hp.pow_dvd_iff_le_factorization hd0).mp h
    rw [min_eq_left hle, min_eq_left (by omega : k ≤ d.factorization p), pow_succ']
  · simp only [h, ↓reduceIte, one_mul]
    have hlt : d.factorization p ≤ k := by
      have hnot : ¬ k + 1 ≤ d.factorization p := fun hle =>
        h ((hp.pow_dvd_iff_le_factorization hd0).mpr hle)
      omega
    rw [min_eq_right (by omega : d.factorization p ≤ k + 1), min_eq_right hlt]

/-- Cardinality of `k`-torsion in a finite product of cyclic groups. -/
lemma card_nsmul_eq_zero_pi {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] (k : ℕ) :
    Fintype.card {x : ∀ i : Fin r, ZMod (n i) // k • x = 0} =
      ∏ i : Fin r, Nat.gcd k (n i) := by
  let e : {x : ∀ i : Fin r, ZMod (n i) // k • x = 0} ≃
      (∀ i : Fin r, {y : ZMod (n i) // k • y = 0}) :=
    { toFun := fun x i => ⟨x.1 i, congrFun x.2 i⟩
      invFun := fun f => ⟨fun i => (f i).1, funext fun i => (f i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_nsmul_eq_zero_zmod k

/-- For any cyclic product decomposition `G ≃+ ∀ i, ZMod (n i)`, the count of factors
divisible by `p^(k+1)` is an isomorphism invariant of `G`. -/
lemma card_filter_prime_pow_dvd_eq {G : Type*} [AddCommGroup G] [Fintype G]
    {r₁ r₂ : ℕ} (n₁ : Fin r₁ → ℕ) (n₂ : Fin r₂ → ℕ)
    (hpos₁ : ∀ i, 0 < n₁ i) (hpos₂ : ∀ i, 0 < n₂ i)
    (e₁ : G ≃+ ∀ i : Fin r₁, ZMod (n₁ i)) (e₂ : G ≃+ ∀ i : Fin r₂, ZMod (n₂ i))
    {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (Finset.univ.filter (fun i : Fin r₁ => p ^ (k + 1) ∣ n₁ i)).card =
      (Finset.univ.filter (fun i : Fin r₂ => p ^ (k + 1) ∣ n₂ i)).card := by
  have : ∀ i, NeZero (n₁ i) := fun i => ⟨(hpos₁ i).ne'⟩
  have : ∀ i, NeZero (n₂ i) := fun i => ⟨(hpos₂ i).ne'⟩
  have hcard_eq : ∀ m : ℕ,
      Fintype.card {x : ∀ i : Fin r₁, ZMod (n₁ i) // m • x = 0} =
      Fintype.card {x : ∀ i : Fin r₂, ZMod (n₂ i) // m • x = 0} := by
    intro m
    let φ := e₁.symm.trans e₂
    refine Fintype.card_congr
      { toFun := fun x => ⟨φ x.1, by rw [← map_nsmul, x.2, map_zero]⟩
        invFun := fun y => ⟨φ.symm y.1, by rw [← map_nsmul, y.2, map_zero]⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.1) }
  have hratio : ∀ {r : ℕ} (n : Fin r → ℕ) (hpos : ∀ i, 0 < n i),
      ∏ i : Fin r, Nat.gcd (p ^ (k + 1)) (n i) =
      p ^ (Finset.univ.filter (fun i : Fin r => p ^ (k + 1) ∣ n i)).card *
        ∏ i : Fin r, Nat.gcd (p ^ k) (n i) := by
    intro r n hpos
    calc ∏ i : Fin r, Nat.gcd (p ^ (k + 1)) (n i)
        = ∏ i : Fin r, ((if p ^ (k + 1) ∣ n i then p else 1) * Nat.gcd (p ^ k) (n i)) :=
          Finset.prod_congr rfl fun i _ => gcd_prime_pow_succ hp (hpos i) k
      _ = (∏ i : Fin r, if p ^ (k + 1) ∣ n i then p else 1) *
          ∏ i : Fin r, Nat.gcd (p ^ k) (n i) := Finset.prod_mul_distrib
      _ = p ^ (Finset.univ.filter (fun i : Fin r => p ^ (k + 1) ∣ n i)).card *
          ∏ i : Fin r, Nat.gcd (p ^ k) (n i) := by
          congr 1
          rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  have h1 := hcard_eq (p ^ (k + 1))
  have h0 := hcard_eq (p ^ k)
  rw [card_nsmul_eq_zero_pi n₁, card_nsmul_eq_zero_pi n₂] at h1 h0
  rw [hratio n₁ hpos₁, hratio n₂ hpos₂, h0] at h1
  have hprod_pos : 0 < ∏ i : Fin r₂, Nat.gcd (p ^ k) (n₂ i) :=
    Finset.prod_pos fun i _ => Nat.gcd_pos_of_pos_right _ (hpos₂ i)
  have hpow := Nat.eq_of_mul_eq_mul_right hprod_pos h1
  exact Nat.pow_right_injective hp.two_le hpow

/-- In a divisibility chain `n 0 ∣ n 1 ∣ ... ∣ n (r-1)` of positive integers, `d ∣ n i`
holds iff `i` lies in the top `c` indices, where `c = #{j | d ∣ n j}`. -/
lemma dvd_iff_rev_lt_card {r : ℕ} (n : Fin r → ℕ)
    (hdvd : ∀ i j : Fin r, i ≤ j → n i ∣ n j) (d : ℕ) (i : Fin r) :
    d ∣ n i ↔ r - 1 - i.val < (Finset.univ.filter (fun j : Fin r => d ∣ n j)).card := by
  have hi_lt : i.val < r := i.isLt
  constructor
  · intro hi
    have hsub : Finset.univ.filter (fun j : Fin r => i.val ≤ j.val) ⊆
        Finset.univ.filter (fun j : Fin r => d ∣ n j) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact dvd_trans hi (hdvd i j hj)
    have hcard_ge := Finset.card_le_card hsub
    have htail : (Finset.univ.filter (fun j : Fin r => i.val ≤ j.val)).card = r - i.val := by
      let f : Fin (r - i.val) → {j : Fin r // i.val ≤ j.val} := fun t =>
        ⟨⟨i.val + t.val, by omega⟩, by simp⟩
      have hf : Function.Bijective f := by
        constructor
        · intro a b hab
          have := congrArg (fun x => x.1.val) hab
          simp only [f] at this
          exact Fin.ext (by omega)
        · rintro ⟨⟨v, hv⟩, hle⟩
          change i.val ≤ v at hle
          refine ⟨⟨v - i.val, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
          change i.val + (v - i.val) = v
          omega
      rw [← Fintype.card_subtype, ← Fintype.card_of_bijective hf, Fintype.card_fin]
    omega
  · intro hlt
    by_contra hnot
    have hsub : Finset.univ.filter (fun j : Fin r => d ∣ n j) ⊆
        Finset.univ.filter (fun j : Fin r => i.val < j.val) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_contra hle
      push Not at hle
      exact hnot (dvd_trans hj (hdvd j i hle))
    have hcard_le := Finset.card_le_card hsub
    have htail : (Finset.univ.filter (fun j : Fin r => i.val < j.val)).card = r - 1 - i.val := by
      let f : Fin (r - 1 - i.val) → {j : Fin r // i.val < j.val} := fun t =>
        ⟨⟨i.val + 1 + t.val, by omega⟩, by simp; omega⟩
      have hf : Function.Bijective f := by
        constructor
        · intro a b hab
          have := congrArg (fun x => x.1.val) hab
          simp only [f] at this
          exact Fin.ext (by omega)
        · rintro ⟨⟨v, hv⟩, hlt'⟩
          change i.val < v at hlt'
          refine ⟨⟨v - i.val - 1, by omega⟩, Subtype.ext (Fin.ext ?_)⟩
          change i.val + 1 + (v - i.val - 1) = v
          omega
      rw [← Fintype.card_subtype, ← Fintype.card_of_bijective hf, Fintype.card_fin]
    omega

/-- Helper sum identity for right-aligned extension of a tuple of length `r` into `Fin R` (`r ≤ R`). -/
lemma sum_ext_rev {r R : ℕ} (hr : r ≤ R) (n : Fin r → ℕ) :
    ∑ i : Fin r, (n i - 1) =
      ∑ j : Fin R, ((if h : j.val < r then n ⟨r - 1 - j.val, by omega⟩ else 1) - 1) := by
  let ext : Fin R → ℕ := fun j =>
    if h : j.val < r then n ⟨r - 1 - j.val, by omega⟩ else 1
  have hsplit : ∑ j : Fin R, (ext j - 1) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin R => j.val < r), (ext j - 1) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    simp [ext, Nat.not_lt.mpr hj]
  rw [show (∑ j : Fin R, ((if h : j.val < r then n ⟨r - 1 - j.val, by omega⟩ else 1) - 1)) =
      ∑ j : Fin R, (ext j - 1) from rfl, hsplit]
  refine Finset.sum_bij (fun (i : Fin r) _ => (⟨r - 1 - i.val, by omega⟩ : Fin R))
    (fun i _ => by simp; omega)
    (fun a _ b _ h => by
      have hv := congrArg Fin.val h
      simp only at hv
      exact Fin.ext (by omega))
    (fun j hj => by
      have hjlt : j.val < r := (Finset.mem_filter.mp hj).2
      refine ⟨⟨r - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
    (fun i _ => by
      have hi : i.val < r := i.isLt
      have hlt : r - 1 - i.val < r := by omega
      simp only [ext, hlt, ↓reduceDIte]
      congr 2
      exact Fin.ext (by dsimp; omega))

/-- Uniqueness of `∑ i, (n i - 1)` across any two divisibility-chain decompositions
`G ≃+ ∀ i, ZMod (n i)` (allowing trivial factors `n i = 1`). -/
theorem sum_sub_one_eq_of_divChain {G : Type*} [AddCommGroup G] [Fintype G]
    {r₁ r₂ : ℕ} (n₁ : Fin r₁ → ℕ) (n₂ : Fin r₂ → ℕ)
    (hpos₁ : ∀ i, 0 < n₁ i) (hpos₂ : ∀ i, 0 < n₂ i)
    (hdvd₁ : ∀ i j : Fin r₁, i ≤ j → n₁ i ∣ n₁ j)
    (hdvd₂ : ∀ i j : Fin r₂, i ≤ j → n₂ i ∣ n₂ j)
    (e₁ : G ≃+ ∀ i : Fin r₁, ZMod (n₁ i)) (e₂ : G ≃+ ∀ i : Fin r₂, ZMod (n₂ i)) :
    ∑ i : Fin r₁, (n₁ i - 1) = ∑ i : Fin r₂, (n₂ i - 1) := by
  let R := max r₁ r₂
  let ext₁ : Fin R → ℕ := fun j =>
    if h : j.val < r₁ then n₁ ⟨r₁ - 1 - j.val, by omega⟩ else 1
  let ext₂ : Fin R → ℕ := fun j =>
    if h : j.val < r₂ then n₂ ⟨r₂ - 1 - j.val, by omega⟩ else 1
  rw [sum_ext_rev (le_max_left r₁ r₂) n₁, sum_ext_rev (le_max_right r₁ r₂) n₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  change ext₁ j - 1 = ext₂ j - 1
  congr 1
  have hpos_e1 : 0 < ext₁ j := by
    by_cases h : j.val < r₁
    · simp only [ext₁, h, ↓reduceDIte]; exact hpos₁ _
    · simp only [ext₁, h, ↓reduceDIte]; omega
  have hpos_e2 : 0 < ext₂ j := by
    by_cases h : j.val < r₂
    · simp only [ext₂, h, ↓reduceDIte]; exact hpos₂ _
    · simp only [ext₂, h, ↓reduceDIte]; omega
  have hpp : ∀ (p : ℕ) (_ : p.Prime) (k : ℕ),
      p ^ (k + 1) ∣ ext₁ j ↔ p ^ (k + 1) ∣ ext₂ j := by
    intro p hp k
    have hcard := card_filter_prime_pow_dvd_eq n₁ n₂ hpos₁ hpos₂ e₁ e₂ hp k
    have hge2 : 2 ≤ p ^ (k + 1) := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have h1 : p ^ (k + 1) ∣ ext₁ j ↔
        j.val < (Finset.univ.filter (fun i : Fin r₁ => p ^ (k + 1) ∣ n₁ i)).card := by
      by_cases h : j.val < r₁
      · simp only [ext₁, h, ↓reduceDIte]
        have hiff := dvd_iff_rev_lt_card n₁ hdvd₁ (p ^ (k + 1)) ⟨r₁ - 1 - j.val, by omega⟩
        have hrev : r₁ - 1 - (r₁ - 1 - j.val) = j.val := by omega
        simpa [hrev] using hiff
      · simp only [ext₁, h, ↓reduceDIte]
        have hcard_le : (Finset.univ.filter (fun i : Fin r₁ => p ^ (k + 1) ∣ n₁ i)).card ≤ r₁ := by
          calc _ ≤ (Finset.univ : Finset (Fin r₁)).card := Finset.card_filter_le _ _
            _ = r₁ := by simp
        constructor
        · intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
        · intro hlt; omega
    have h2 : p ^ (k + 1) ∣ ext₂ j ↔
        j.val < (Finset.univ.filter (fun i : Fin r₂ => p ^ (k + 1) ∣ n₂ i)).card := by
      by_cases h : j.val < r₂
      · simp only [ext₂, h, ↓reduceDIte]
        have hiff := dvd_iff_rev_lt_card n₂ hdvd₂ (p ^ (k + 1)) ⟨r₂ - 1 - j.val, by omega⟩
        have hrev : r₂ - 1 - (r₂ - 1 - j.val) = j.val := by omega
        simpa [hrev] using hiff
      · simp only [ext₂, h, ↓reduceDIte]
        have hcard_le : (Finset.univ.filter (fun i : Fin r₂ => p ^ (k + 1) ∣ n₂ i)).card ≤ r₂ := by
          calc _ ≤ (Finset.univ : Finset (Fin r₂)).card := Finset.card_filter_le _ _
            _ = r₂ := by simp
        constructor
        · intro hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega
        · intro hlt; omega
    rw [h1, h2, hcard]
  apply Nat.eq_of_factorization_eq hpos_e1.ne' hpos_e2.ne'
  intro p
  by_cases hp : p.Prime
  · apply le_antisymm
    · by_cases h0 : (ext₁ j).factorization p = 0
      · omega
      · have hle : p ^ ((ext₁ j).factorization p) ∣ ext₁ j := Nat.ordProj_dvd _ _
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hk] at hle ⊢
        exact (hp.pow_dvd_iff_le_factorization hpos_e2.ne').mp ((hpp p hp k).mp hle)
    · by_cases h0 : (ext₂ j).factorization p = 0
      · omega
      · have hle : p ^ ((ext₂ j).factorization p) ∣ ext₂ j := Nat.ordProj_dvd _ _
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
        rw [hk] at hle ⊢
        exact (hp.pow_dvd_iff_le_factorization hpos_e1.ne').mp ((hpp p hp k).mpr hle)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Chinese remainder isomorphism for a finite product of pairwise coprime moduli. -/
lemma zmod_prod_equiv_pi {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    Nonempty (ZMod (∏ a ∈ s, f a) ≃+ ∀ a : s, ZMod (f a.1)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨{
      toFun := fun _ a => (Finset.notMem_empty a.1 a.2).elim
      invFun := fun _ => 0
      left_inv := fun x => Subsingleton.elim _ x
      right_inv := fun g => funext fun a => (Finset.notMem_empty a.1 a.2).elim
      map_add' := fun _ _ => funext fun a => (Finset.notMem_empty a.1 a.2).elim }⟩
  | @insert a s ha ih =>
    have hcop_s : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Nat.Coprime (f x) (f y) :=
      fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy
    obtain ⟨es⟩ := ih hcop_s
    have hcop_a : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right fun x hx =>
        hcop a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
    have hc := (ZMod.chineseRemainder hcop_a).toAddEquiv
    rw [Finset.prod_insert ha]
    refine ⟨hc.trans ((AddEquiv.refl _).prodCongr es |>.trans ?_)⟩
    refine
      { toFun := fun p ⟨x, hx⟩ =>
          if h : x = a then h ▸ p.1 else p.2 ⟨x, (Finset.mem_insert.mp hx).resolve_left h⟩
        invFun := fun g =>
          (g ⟨a, Finset.mem_insert_self a s⟩, fun ⟨x, hx⟩ => g ⟨x, Finset.mem_insert_of_mem hx⟩)
        left_inv := fun ⟨u, v⟩ => by
          ext
          · simp
          · rename_i x
            have hne : x.1 ≠ a := fun h => ha (h ▸ x.2)
            simp [hne]
        right_inv := fun g => by
          funext ⟨x, hx⟩
          by_cases h : x = a
          · subst h; simp
          · simp [h]
        map_add' := fun p q => by
          funext ⟨x, hx⟩
          by_cases h : x = a
          · subst h; simp
          · simp [h] }

/-- Existence of an invariant-factor decomposition for every finite additive commutative group. -/
theorem exists_invariantFactors (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ r : ℕ, ∃ n : Fin r → ℕ, IsInvariantFactors G r n := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨iso0⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let _ := hι
  let ι' := {i : ι // e i ≠ 0}
  have iso1 : G ≃+ ∀ i : ι', ZMod (p i.1 ^ e i.1) := by
    refine iso0.trans ((DirectSum.addEquivProd _).trans ?_)
    refine
      { toFun := fun f i => f i.1
        invFun := fun g i => if h : e i ≠ 0 then g ⟨i, h⟩ else 0
        left_inv := fun f => by
          funext i
          by_cases h : e i ≠ 0
          · simp [h]
          · simp only [h, ↓reduceDIte]
            have h1 : p i ^ e i = 1 := by simp [not_not.mp h]
            have : Subsingleton (ZMod (p i ^ e i)) := h1 ▸ inferInstanceAs (Subsingleton (ZMod 1))
            exact Subsingleton.elim _ _
        right_inv := fun g => by
          funext ⟨i, hi⟩
          simp [hi]
        map_add' := fun _ _ => rfl }
  let P : Finset ℕ := Finset.univ.image (fun i : ι' => p i.1)
  have hP_prime : ∀ q ∈ P, q.Prime := by
    intro q hq
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
    exact hp i.1
  let fiber (q : ℕ) : Finset ι' := Finset.univ.filter (fun i : ι' => p i.1 = q)
  let r : ℕ := P.sup (fun q => (fiber q).card)
  let sortedList (q : ℕ) : List ι' := (fiber q).toList.mergeSort (fun a b => decide (e a.1 ≤ e b.1))
  have hlen (q : ℕ) : (sortedList q).length = (fiber q).card := by
    simp [sortedList]
  have hnodup (q : ℕ) : (sortedList q).Nodup :=
    (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr (Finset.nodup_toList _)
  have hmem_sl (q : ℕ) (x : ι') : x ∈ sortedList q ↔ x ∈ fiber q := by
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
  have hsorted (q : ℕ) : (sortedList q).Pairwise (fun a b => e a.1 ≤ e b.1) := by
    have hpw := List.pairwise_mergeSort (le := fun a b : ι' => decide (e a.1 ≤ e b.1))
      (fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (fun a b => by
        simp only [decide_eq_true_eq, Bool.or_eq_true]; omega)
      (fiber q).toList
    exact hpw.imp (fun {a b} h => by simpa using h)
  have hkr_all (q : ℕ) : (fiber q).card ≤ r := by
    by_cases hq : q ∈ P
    · exact Finset.le_sup (f := fun q => (fiber q).card) hq
    · have : fiber q = ∅ := by
        ext x
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        intro hx
        exact hq (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
      simp [this]
  let expAt (q : ℕ) (j : Fin r) : ℕ :=
    if h : r - (fiber q).card ≤ j.val then
      e ((sortedList q)[j.val - (r - (fiber q).card)]'(by
        have := hkr_all q; rw [hlen]; omega)).1
    else 0
  have hexp_mono : ∀ q ∈ P, ∀ j₁ j₂ : Fin r, j₁ ≤ j₂ → expAt q j₁ ≤ expAt q j₂ := by
    intro q _ j₁ j₂ hle
    have hkr := hkr_all q
    by_cases h1 : r - (fiber q).card ≤ j₁.val
    · have h2 : r - (fiber q).card ≤ j₂.val := le_trans h1 hle
      simp only [expAt, h1, h2, ↓reduceDIte]
      by_cases heq : j₁.val = j₂.val
      · simp [heq]
      · have hlt : j₁.val - (r - (fiber q).card) < j₂.val - (r - (fiber q).card) := by omega
        exact List.pairwise_iff_getElem.mp (hsorted q) _ _ _ _ hlt
    · simp only [expAt, h1, ↓reduceDIte]
      exact Nat.zero_le _
  let n : Fin r → ℕ := fun j => ∏ q ∈ P, q ^ expAt q j
  have h1lt : ∀ j : Fin r, 1 < n j := by
    intro j
    have hr_pos : 0 < r := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have hP_ne : P.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [r, h] at hr_pos
    obtain ⟨q₀, hq₀P, hq₀max⟩ := Finset.exists_mem_eq_sup P hP_ne (fun q => (fiber q).card)
    have hcard_q₀ : (fiber q₀).card = r := hq₀max.symm
    have hexp_pos : 0 < expAt q₀ j := by
      have h0 : r - (fiber q₀).card ≤ j.val := by omega
      simp only [expAt, h0, ↓reduceDIte]
      have hne := ((sortedList q₀)[j.val - (r - (fiber q₀).card)]'(by rw [hlen]; omega)).2
      exact Nat.pos_of_ne_zero hne
    have hq₀_gt1 : 1 < q₀ ^ expAt q₀ j :=
      one_lt_pow₀ (hP_prime q₀ hq₀P).one_lt hexp_pos.ne'
    have hprod_pos : ∀ q ∈ P, 0 < q ^ expAt q j := fun q hq =>
      pow_pos (hP_prime q hq).pos _
    have hle_n : q₀ ^ expAt q₀ j ≤ n j :=
      Nat.le_of_dvd (Finset.prod_pos hprod_pos) (Finset.dvd_prod_of_mem _ hq₀P)
    omega
  have hdvd : ∀ j₁ j₂ : Fin r, j₁ ≤ j₂ → n j₁ ∣ n j₂ := by
    intro j₁ j₂ hle
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq =>
      Nat.pow_dvd_pow q (hexp_mono q hq j₁ j₂ hle)
  let crtEquiv : ∀ j : Fin r, ZMod (n j) ≃+ ∀ q : P, ZMod (q.1 ^ expAt q.1 j) := fun j =>
    (zmod_prod_equiv_pi P (fun q => q ^ expAt q j) fun a ha b hb hab =>
      ((Nat.coprime_primes (hP_prime a ha) (hP_prime b hb)).mpr hab).pow _ _).some
  let iso_crt : (∀ j : Fin r, ZMod (n j)) ≃+ (∀ (q : P) (j : Fin r), ZMod (q.1 ^ expAt q.1 j)) :=
    (AddEquiv.piCongrRight crtEquiv).trans
      { toFun := fun f q j => f j q
        invFun := fun g j q => g q j
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
  have hfiber_iso : ∀ q : P,
      Nonempty ((∀ j : Fin r, ZMod (q.1 ^ expAt q.1 j)) ≃+
        ∀ i : fiber q.1, ZMod (p i.1.1 ^ e i.1.1)) := by
    intro q
    have hkr : (fiber q.1).card ≤ r := hkr_all q.1
    let idxOf (i : fiber q.1) : Fin (fiber q.1).card :=
      ⟨(sortedList q.1).idxOf i.1, by
        rw [← hlen]
        exact List.idxOf_lt_length_iff.mpr ((hmem_sl q.1 i.1).mpr i.2)⟩
    let jOf (i : fiber q.1) : Fin r := ⟨r - (fiber q.1).card + (idxOf i).val, by omega⟩
    have hget_idx (i : fiber q.1) :
        (sortedList q.1)[(idxOf i).val]'(by rw [hlen]; exact (idxOf i).isLt) = i.1 :=
      List.getElem_idxOf _
    have hexp_jOf (i : fiber q.1) : q.1 ^ expAt q.1 (jOf i) = p i.1.1 ^ e i.1.1 := by
      have hge : r - (fiber q.1).card ≤ (jOf i).val := by simp [jOf]
      have hsub : (jOf i).val - (r - (fiber q.1).card) = (idxOf i).val := by simp [jOf]
      have hpi : p i.1.1 = q.1 := (Finset.mem_filter.mp i.2).2
      rw [hpi]
      congr 1
      simp only [expAt, hge, ↓reduceDIte]
      congr 1
      have : (sortedList q.1)[(jOf i).val - (r - (fiber q.1).card)]'(by rw [hlen]; omega) =
          (sortedList q.1)[(idxOf i).val]'(by rw [hlen]; exact (idxOf i).isLt) := by
        congr 1
      rw [this, hget_idx]
    let toF : (∀ j : Fin r, ZMod (q.1 ^ expAt q.1 j)) → ∀ i : fiber q.1, ZMod (p i.1.1 ^ e i.1.1) :=
      fun f i => (ZMod.ringEquivCongr (hexp_jOf i)) (f (jOf i))
    let invF : (∀ i : fiber q.1, ZMod (p i.1.1 ^ e i.1.1)) → ∀ j : Fin r, ZMod (q.1 ^ expAt q.1 j) :=
      fun g j =>
        if h : r - (fiber q.1).card ≤ j.val then
          let elem : ι' := (sortedList q.1)[j.val - (r - (fiber q.1).card)]'(by rw [hlen]; omega)
          have helem : elem ∈ fiber q.1 := (hmem_sl q.1 elem).mp (List.getElem_mem _)
          have heq : p elem.1 ^ e elem.1 = q.1 ^ expAt q.1 j := by
            have hpi : p elem.1 = q.1 := (Finset.mem_filter.mp helem).2
            rw [hpi]
            congr 1
            simp only [expAt, h, ↓reduceDIte]
            rfl
          (ZMod.ringEquivCongr heq) (g ⟨elem, helem⟩)
        else 0
    have hcast : ∀ (a b : ℕ) (h1 : a = b) (h2 : b = a) (x : ZMod a),
        (ZMod.ringEquivCongr h2) ((ZMod.ringEquivCongr h1) x) = x := by
      rintro a _ rfl _ x
      cases a with
      | zero => rfl
      | succ n => exact Fin.ext rfl
    have hcast_fn : ∀ (f : ∀ j : Fin r, ZMod (q.1 ^ expAt q.1 j)) (j₁ j₂ : Fin r)
        (hj : j₁ = j₂) (b : ℕ) (h1 : q.1 ^ expAt q.1 j₁ = b) (h2 : b = q.1 ^ expAt q.1 j₂),
        (ZMod.ringEquivCongr h2) ((ZMod.ringEquivCongr h1) (f j₁)) = f j₂ := by
      rintro f j₁ _ rfl b h1 h2
      exact hcast _ _ h1 h2 (f j₁)
    have hcast_g : ∀ (g : ∀ i : fiber q.1, ZMod (p i.1.1 ^ e i.1.1)) (i₁ i₂ : fiber q.1)
        (hi : i₁ = i₂) (b : ℕ) (h1 : p i₁.1.1 ^ e i₁.1.1 = b) (h2 : b = p i₂.1.1 ^ e i₂.1.1),
        (ZMod.ringEquivCongr h2) ((ZMod.ringEquivCongr h1) (g i₁)) = g i₂ := by
      rintro g i₁ _ rfl b h1 h2
      exact hcast _ _ h1 h2 (g i₁)
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun f => by
        funext j
        by_cases h : r - (fiber q.1).card ≤ j.val
        · simp only [invF, toF, h, ↓reduceDIte]
          let t := j.val - (r - (fiber q.1).card)
          have ht : t < (sortedList q.1).length := by rw [hlen]; omega
          let elem := (sortedList q.1)[t]'ht
          have helem : elem ∈ fiber q.1 := (hmem_sl q.1 elem).mp (List.getElem_mem _)
          have hidx : (idxOf ⟨elem, helem⟩).val = t :=
            (hnodup q.1).idxOf_getElem t ht
          have hj_eq : jOf ⟨elem, helem⟩ = j := by
            ext; simp only [jOf, hidx, t]; omega
          exact hcast_fn f (jOf ⟨elem, helem⟩) j hj_eq _ _ _
        · simp only [invF, h, ↓reduceDIte]
          have hzero : expAt q.1 j = 0 := by simp only [expAt, h, ↓reduceDIte]
          have h1 : q.1 ^ expAt q.1 j = 1 := by simp [hzero]
          have : Subsingleton (ZMod (q.1 ^ expAt q.1 j)) :=
            h1 ▸ inferInstanceAs (Subsingleton (ZMod 1))
          exact Subsingleton.elim _ _
      right_inv := fun g => by
        funext i
        simp only [toF, invF]
        have hge : r - (fiber q.1).card ≤ (jOf i).val := by simp [jOf]
        simp only [hge, ↓reduceDIte]
        have hsub : (jOf i).val - (r - (fiber q.1).card) = (idxOf i).val := by simp [jOf]
        have helem :
            (⟨(sortedList q.1)[(jOf i).val - (r - (fiber q.1).card)]'(by rw [hlen]; omega),
              (hmem_sl q.1 _).mp (List.getElem_mem _)⟩ : fiber q.1) = i := by
          apply Subtype.ext
          change (sortedList q.1)[(jOf i).val - (r - (fiber q.1).card)]'(by rw [hlen]; omega) = i.1
          have hstep : (sortedList q.1)[(jOf i).val - (r - (fiber q.1).card)]'(by rw [hlen]; omega) =
              (sortedList q.1)[(idxOf i).val]'(by rw [hlen]; exact (idxOf i).isLt) := by
            congr 1
          rw [hstep, hget_idx]
        exact hcast_g g _ i helem _ _ _
      map_add' := fun f₁ f₂ => by
        funext i; simp [toF] }⟩
  let fiberIso := fun q : P => (hfiber_iso q).some
  let iso_fibers : (∀ (q : P) (i : fiber q.1), ZMod (p i.1.1 ^ e i.1.1)) ≃+
      (∀ i : ι', ZMod (p i.1 ^ e i.1)) :=
    { toFun := fun f i =>
        f ⟨p i.1, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
          ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      invFun := fun g _ i => g i.1
      left_inv := fun f => by
        funext ⟨q, hq⟩ ⟨i, hi⟩
        have hpi : p i.1 = q := (Finset.mem_filter.mp hi).2
        subst hpi
        rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let totalIso : G ≃+ ∀ j : Fin r, ZMod (n j) :=
    iso1.trans (iso_fibers.symm.trans ((AddEquiv.piCongrRight fiberIso).symm.trans iso_crt.symm))
  exact ⟨r, n, h1lt, hdvd, ⟨totalIso⟩⟩

/-- The classical basis lower bound `D^*(G) = 1 + ∑ (n_i - 1)` defined intrinsically via
the unique invariant factors `1 < n_1 ∣ ... ∣ n_r` of `G`. -/
noncomputable def davenportStar (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  1 + ∑ i : Fin (exists_invariantFactors G).choose,
    ((exists_invariantFactors G).choose_spec.choose i - 1)

/-- `D^*(G) = 1 + ∑ (n_i - 1)` for ANY divisibility-chain decomposition
`G ≃+ ∀ i : Fin r, ZMod (n i)` (allowing trivial factors `n i = 1`). -/
theorem davenportStar_eq_of_divChain {G : Type*} [AddCommGroup G] [Fintype G]
    {r : ℕ} (n : Fin r → ℕ) (hpos : ∀ i, 0 < n i)
    (hdvd : ∀ i j : Fin r, i ≤ j → n i ∣ n j)
    (e : G ≃+ ∀ i : Fin r, ZMod (n i)) :
    davenportStar G = 1 + ∑ i : Fin r, (n i - 1) := by
  unfold davenportStar
  congr 1
  have hspec := (exists_invariantFactors G).choose_spec.choose_spec
  obtain ⟨h1lt, hdvd0, ⟨e0⟩⟩ := hspec
  exact sum_sub_one_eq_of_divChain _ n (fun i => by have := h1lt i; omega) hpos hdvd0 hdvd e0 e

theorem davenportStar_eq_of_addEquiv {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') :
    davenportStar G = davenportStar G' := by
  obtain ⟨r, n, h1lt, hdvd, ⟨iso⟩⟩ := exists_invariantFactors G
  rw [davenportStar_eq_of_divChain n (fun i => by have := h1lt i; omega) hdvd iso,
      davenportStar_eq_of_divChain n (fun i => by have := h1lt i; omega) hdvd (e.symm.trans iso)]

theorem davenportStar_elemAbelian (r m : ℕ) [NeZero m] :
    davenportStar (Fin r → ZMod m) = 1 + r * (m - 1) := by
  rw [davenportStar_eq_of_divChain (fun _ : Fin r => m) (fun _ => NeZero.pos m)
    (fun _ _ _ => dvd_rfl) (AddEquiv.refl _)]
  simp

/-- Basis lower bound: `D^*(G) ≤ D(G)` for every finite additive commutative group `G`. -/
theorem davenportStar_le_davenportConst (G : Type*) [AddCommGroup G] [Fintype G] :
    davenportStar G ≤ davenportConst G := by
  obtain ⟨r, n, h1lt, hdvd, ⟨iso⟩⟩ := exists_invariantFactors G
  have : ∀ i, NeZero (n i) := fun i => ⟨by have := h1lt i; omega⟩
  rw [davenportStar_eq_of_divChain n (fun i => by have := h1lt i; omega) hdvd iso,
      davenportConst_eq_of_addEquiv iso]
  let ι := Σ i : Fin r, Fin (n i - 1)
  let L := Fintype.card ι
  have hL : L = ∑ i : Fin r, (n i - 1) := by simp [L, ι]
  let eIdx : Fin L ≃ ι := (Fintype.equivFin ι).symm
  let U : Fin L → (∀ i : Fin r, ZMod (n i)) := fun k i =>
    if (eIdx k).1 = i then (1 : ZMod (n i)) else 0
  have hlt : L < davenportConst (∀ i : Fin r, ZMod (n i)) := by
    apply lt_davenportConst_of_zeroSumFree U
    ext E
    simp only [mem_zeroSets, Finset.notMem_empty, iff_false, not_and]
    intro hne hsum
    obtain ⟨k₀, hk₀⟩ := hne
    let i₀ := (eIdx k₀).1
    have hcoord : (∑ k ∈ E, U k) i₀ = 0 := congrFun hsum i₀
    rw [Finset.sum_apply] at hcoord
    let E_i := E.filter (fun k => (eIdx k).1 = i₀)
    have hE_i_sum : ∑ k ∈ E, U k i₀ = (E_i.card : ZMod (n i₀)) := by
      simp only [U, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_zero,
        add_zero, E_i]
    rw [hE_i_sum, ZMod.natCast_eq_zero_iff] at hcoord
    have hpos_card : 0 < E_i.card := Finset.card_pos.mpr ⟨k₀, Finset.mem_filter.mpr ⟨hk₀, rfl⟩⟩
    have hle_card : E_i.card ≤ n i₀ - 1 := by
      let f : E_i → Fin (n i₀ - 1) := fun k =>
        cast (by rw [(Finset.mem_filter.mp k.2).2]) (eIdx k.1).2
      have hf_inj : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        apply eIdx.injective
        apply Sigma.ext
        · rw [(Finset.mem_filter.mp a.2).2, (Finset.mem_filter.mp b.2).2]
        · have h1 : HEq (f a) (eIdx a.1).2 := cast_heq _ _
          have h2 : HEq (f b) (eIdx b.1).2 := cast_heq _ _
          rw [hab] at h1
          exact h1.symm.trans h2
      simpa using Fintype.card_le_of_injective f hf_inj
    have hge : n i₀ ≤ E_i.card := Nat.le_of_dvd hpos_card hcoord
    have := h1lt i₀
    omega
  omega

end InvariantFactors

section IncidenceIdentities

/-- An `I_t`-identity over a commutative ring `R` for an indexed sequence `U : Fin N → G`. -/
structure IncidenceIdentity (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G]
    {N : ℕ} (U : Fin N → G) (t : ℕ) where
  coeff : Finset (Fin N) → R
  sum_eq_one : ∑ E ∈ zeroSets U, coeff E = 1
  moment_eq_zero : ∀ J : Finset (Fin N), 1 ≤ J.card → J.card ≤ t →
    ∑ E ∈ (zeroSets U).filter (fun E => J ⊆ E), coeff E = 0

/-- Existence of an `I_t`-identity for `U` over `R`. -/
def HasIncidenceIdentity (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G]
    {N : ℕ} (U : Fin N → G) (t : ℕ) : Prop :=
  Nonempty (IncidenceIdentity R U t)

/-- Pushforward of an `I_t`-identity along any ring homomorphism `f : R →+* S`. -/
def IncidenceIdentity.mapRingHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {G : Type*} [AddCommGroup G] {N : ℕ} {U : Fin N → G} {t : ℕ}
    (idR : IncidenceIdentity R U t) : IncidenceIdentity S U t where
  coeff E := f (idR.coeff E)
  sum_eq_one := by
    rw [← map_sum, idR.sum_eq_one, map_one]
  moment_eq_zero J h1 h2 := by
    rw [← map_sum, idR.moment_eq_zero J h1 h2, map_zero]

theorem HasIncidenceIdentity.mapRingHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) {G : Type*} [AddCommGroup G] {N : ℕ} {U : Fin N → G} {t : ℕ}
    (h : HasIncidenceIdentity R U t) : HasIncidenceIdentity S U t :=
  h.map (IncidenceIdentity.mapRingHom f)

/-- Any integral `I_t`-identity induces an `I_t`-identity over every commutative ring `R`. -/
theorem HasIncidenceIdentity.ofInt {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    {N : ℕ} {U : Fin N → G} {t : ℕ} (h : HasIncidenceIdentity ℤ U t) :
    HasIncidenceIdentity R U t :=
  h.mapRingHom (Int.castRingHom R)

/-- Indicator vector `1_E ∈ {0, 1}^N` viewed in `Fin N → R`. -/
def indVec (R : Type*) [CommRing R] {N : ℕ} (E : Finset (Fin N)) : Fin N → R :=
  fun j => if j ∈ E then 1 else 0

/-- A degree-`t` separator polynomial over `R` for `U : Fin N → G`. -/
structure Separator (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G]
    {N : ℕ} (U : Fin N → G) (t : ℕ) where
  poly : MvPolynomial (Fin N) R
  degree_le : poly.totalDegree ≤ t
  eval_zero : MvPolynomial.eval (0 : Fin N → R) poly = 1
  eval_zeroSets : ∀ E ∈ zeroSets U, MvPolynomial.eval (indVec R E) poly = 0

/-- Existence of a degree-`t` separator for `U` over `R`. -/
def HasSeparator (R : Type*) [CommRing R] {G : Type*} [AddCommGroup G]
    {N : ℕ} (U : Fin N → G) (t : ℕ) : Prop :=
  Nonempty (Separator R U t)

/-- Subsequence extension (Lemma 2.1(4)): if an embedded subsequence `U ∘ ι` admits an
`I_t`-identity over `R`, then so does `U`. -/
theorem hasIncidenceIdentity_of_emb {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    {M N : ℕ} {U : Fin N → G} {t : ℕ} (ι : Fin M ↪ Fin N)
    (h : HasIncidenceIdentity R (U ∘ ι) t) :
    HasIncidenceIdentity R U t := by
  classical
  obtain ⟨c⟩ := h
  refine ⟨{
    coeff := fun E =>
      if ∀ j ∈ E, j ∈ Set.range ι then
        c.coeff (Finset.univ.filter (fun i : Fin M => ι i ∈ E))
      else 0
    sum_eq_one := ?_
    moment_eq_zero := ?_ }⟩
  · have hbij :
        ∑ E ∈ (zeroSets U).filter (fun E => ∀ j ∈ E, j ∈ Set.range ι),
          c.coeff (Finset.univ.filter (fun i : Fin M => ι i ∈ E)) =
        ∑ E' ∈ zeroSets (U ∘ ι), c.coeff E' := by
      refine Finset.sum_bij (fun E _ => Finset.univ.filter (fun i : Fin M => ι i ∈ E))
        (fun E hE => ?_) (fun E₁ hE₁ E₂ hE₂ heq => ?_) (fun E' hE' => ?_) (fun _ _ => rfl)
      · simp only [Finset.mem_filter, mem_zeroSets] at hE ⊢
        obtain ⟨⟨⟨j₀, hj₀⟩, hsum⟩, hrange⟩ := hE
        obtain ⟨i₀, hi₀⟩ := hrange j₀ hj₀
        refine ⟨⟨i₀, by simp [hi₀, hj₀]⟩, ?_⟩
        have hmap : (Finset.univ.filter (fun i : Fin M => ι i ∈ E)).map ι = E := by
          ext j
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hj
            obtain ⟨i, rfl⟩ := hrange j hj
            exact ⟨i, hj, rfl⟩
        rw [← hmap, Finset.sum_map] at hsum
        exact hsum
      · simp only [Finset.mem_filter] at hE₁ hE₂
        ext j
        constructor
        · intro hj
          obtain ⟨i, rfl⟩ := hE₁.2 j hj
          have hi : i ∈ Finset.univ.filter (fun i : Fin M => ι i ∈ E₁) := by simp [hj]
          rw [heq] at hi
          exact (Finset.mem_filter.mp hi).2
        · intro hj
          obtain ⟨i, rfl⟩ := hE₂.2 j hj
          have hi : i ∈ Finset.univ.filter (fun i : Fin M => ι i ∈ E₂) := by simp [hj]
          rw [← heq] at hi
          exact (Finset.mem_filter.mp hi).2
      · rw [mem_zeroSets] at hE'
        refine ⟨E'.map ι, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_zeroSets]
          refine ⟨⟨hE'.1.map, ?_⟩, ?_⟩
          · rw [Finset.sum_map]; exact hE'.2
          · intro j hj
            obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
            exact ⟨i, rfl⟩
        · ext i; simp
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact hbij.trans c.sum_eq_one
  · intro J hJ1 hJt
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    by_cases hJrange : ∀ j ∈ J, j ∈ Set.range ι
    · let J' : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => ι i ∈ J)
      have hJmap : J'.map ι = J := by
        ext j
        simp only [J', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hj; obtain ⟨i, rfl⟩ := hJrange j hj; exact ⟨i, hj, rfl⟩
      have hJcard : J'.card = J.card := by
        rw [← Finset.card_map ι, hJmap]
      have hbij :
          ∑ E ∈ ((zeroSets U).filter (fun E => J ⊆ E)).filter (fun E => ∀ j ∈ E, j ∈ Set.range ι),
            c.coeff (Finset.univ.filter (fun i : Fin M => ι i ∈ E)) =
          ∑ E' ∈ (zeroSets (U ∘ ι)).filter (fun E' => J' ⊆ E'), c.coeff E' := by
        refine Finset.sum_bij (fun E _ => Finset.univ.filter (fun i : Fin M => ι i ∈ E))
          (fun E hE => ?_) (fun E₁ hE₁ E₂ hE₂ heq => ?_) (fun E' hE' => ?_) (fun _ _ => rfl)
        · simp only [Finset.mem_filter, mem_zeroSets] at hE ⊢
          obtain ⟨⟨⟨⟨j₀, hj₀⟩, hsum⟩, hJE⟩, hrange⟩ := hE
          obtain ⟨i₀, hi₀⟩ := hrange j₀ hj₀
          refine ⟨⟨⟨i₀, by simp [hi₀, hj₀]⟩, ?_⟩, ?_⟩
          · have hmap : (Finset.univ.filter (fun i : Fin M => ι i ∈ E)).map ι = E := by
              ext j
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨i, hi, rfl⟩; exact hi
              · intro hj; obtain ⟨i, rfl⟩ := hrange j hj; exact ⟨i, hj, rfl⟩
            rw [← hmap, Finset.sum_map] at hsum
            exact hsum
          · intro i hi
            simp only [J', Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hJE hi
        · simp only [Finset.mem_filter] at hE₁ hE₂
          ext j
          constructor
          · intro hj
            obtain ⟨i, rfl⟩ := hE₁.2 j hj
            have hi : i ∈ Finset.univ.filter (fun i : Fin M => ι i ∈ E₁) := by simp [hj]
            rw [heq] at hi
            exact (Finset.mem_filter.mp hi).2
          · intro hj
            obtain ⟨i, rfl⟩ := hE₂.2 j hj
            have hi : i ∈ Finset.univ.filter (fun i : Fin M => ι i ∈ E₂) := by simp [hj]
            rw [← heq] at hi
            exact (Finset.mem_filter.mp hi).2
        · simp only [Finset.mem_filter, mem_zeroSets] at hE'
          refine ⟨E'.map ι, ?_, ?_⟩
          · simp only [Finset.mem_filter, mem_zeroSets]
            refine ⟨⟨⟨hE'.1.1.map, ?_⟩, ?_⟩, ?_⟩
            · rw [Finset.sum_map]; exact hE'.1.2
            · rw [← hJmap]; exact Finset.map_subset_map.mpr hE'.2
            · intro j hj
              obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
              exact ⟨i, rfl⟩
          · ext i; simp
      rw [hbij]
      exact c.moment_eq_zero J' (by omega) (by omega)
    · apply Finset.sum_eq_zero
      intro E hE
      simp only [Finset.mem_filter] at hE
      exfalso
      exact hJrange (fun j hj => hE.2 j (hE.1.2 hj))

/-- Short-zero lifting (Lemma 2.1(2)) over any commutative ring `R`: if `B ∈ Z(U)` and
an embedded subsequence `U ∘ ι` disjoint from `B` admits an `I_{t-1}`-identity over `R`,
then `U` admits an `I_t`-identity over `R`. -/
theorem hasIncidenceIdentity_lift {R : Type*} [CommRing R] {G : Type*} [AddCommGroup G]
    {M N t : ℕ} {U : Fin N → G} {B : Finset (Fin N)} (ht : 1 ≤ t)
    (hB : B ∈ zeroSets U) (ι : Fin M ↪ Fin N)
    (hdisj : ∀ i : Fin M, ι i ∉ B)
    (h : HasIncidenceIdentity R (U ∘ ι) (t - 1)) :
    HasIncidenceIdentity R U t := by
  classical
  obtain ⟨c⟩ := h
  have hBne : B.Nonempty := ((mem_zeroSets U B).mp hB).1
  have hBsum : ∑ j ∈ B, U j = 0 := ((mem_zeroSets U B).mp hB).2
  let pre (E : Finset (Fin N)) : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => ι i ∈ E)
  have hmap_pre : ∀ E : Finset (Fin N), (∀ j ∈ E, j ∈ Set.range ι) → (pre E).map ι = E := by
    intro E hr
    ext j
    simp only [pre, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hj; obtain ⟨i, rfl⟩ := hr j hj; exact ⟨i, hj, rfl⟩
  have hdisj_map : ∀ E' : Finset (Fin M), Disjoint (E'.map ι) B := by
    intro E'
    rw [Finset.disjoint_left]
    intro j hj
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
    exact hdisj i
  let w : Finset (Fin N) → R := fun E =>
    if E = B then 1
    else if (∀ j ∈ E, j ∈ Set.range ι) ∧ pre E ∈ zeroSets (U ∘ ι) then c.coeff (pre E)
    else if B ⊆ E ∧ (∀ j ∈ E \ B, j ∈ Set.range ι) ∧ pre (E \ B) ∈ zeroSets (U ∘ ι) then
      - c.coeff (pre (E \ B))
    else 0
  have hmem1 : ∀ E' ∈ zeroSets (U ∘ ι), E'.map ι ∈ zeroSets U := by
    intro E' hE'
    rw [mem_zeroSets] at hE' ⊢
    exact ⟨hE'.1.map, by rw [Finset.sum_map]; exact hE'.2⟩
  have hmem2 : ∀ E' ∈ zeroSets (U ∘ ι), E'.map ι ∪ B ∈ zeroSets U := by
    intro E' hE'
    rw [mem_zeroSets] at hE' ⊢
    refine ⟨(hE'.1.map : (E'.map ι).Nonempty).mono Finset.subset_union_left, ?_⟩
    rw [Finset.sum_union (hdisj_map E'), Finset.sum_map]
    change (∑ j ∈ E', (U ∘ ι) j) + ∑ j ∈ B, U j = 0
    rw [hE'.2, hBsum, add_zero]
  have hwB : w B = 1 := by simp [w]
  have hw1 : ∀ E' ∈ zeroSets (U ∘ ι), w (E'.map ι) = c.coeff E' := by
    intro E' hE'
    have hneB : E'.map ι ≠ B := by
      intro heq
      obtain ⟨j, hj⟩ := hBne
      exact Finset.disjoint_left.mp (hdisj_map E') (heq.symm ▸ hj) hj
    have hpre : pre (E'.map ι) = E' := by ext i; simp [pre]
    have hr : ∀ j ∈ E'.map ι, j ∈ Set.range ι := by
      intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj; exact ⟨i, rfl⟩
    simp only [w, hneB, ↓reduceIte]
    rw [hpre]
    simp [hE']
  have hw2 : ∀ E' ∈ zeroSets (U ∘ ι), w (E'.map ι ∪ B) = - c.coeff E' := by
    intro E' hE'
    have hE'ne : E'.Nonempty := ((mem_zeroSets _ _).mp hE').1
    have hneB : E'.map ι ∪ B ≠ B := by
      intro heq
      obtain ⟨i, hi⟩ := hE'ne
      have hmem : ι i ∈ E'.map ι ∪ B := Finset.mem_union_left _ (Finset.mem_map_of_mem ι hi)
      rw [heq] at hmem
      exact hdisj i hmem
    have hnotr : ¬ ((∀ j ∈ E'.map ι ∪ B, j ∈ Set.range ι) ∧
        pre (E'.map ι ∪ B) ∈ zeroSets (U ∘ ι)) := by
      rintro ⟨hr, _⟩
      obtain ⟨j, hj⟩ := hBne
      obtain ⟨i, rfl⟩ := hr j (Finset.mem_union_right _ hj)
      exact hdisj i hj
    have hsdiff : (E'.map ι ∪ B) \ B = E'.map ι :=
      Finset.union_sdiff_cancel_right (hdisj_map E')
    have hpre : pre ((E'.map ι ∪ B) \ B) = E' := by
      rw [hsdiff]; ext i; simp [pre]
    have hr : ∀ j ∈ (E'.map ι ∪ B) \ B, j ∈ Set.range ι := by
      rw [hsdiff]; intro j hj; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj; exact ⟨i, rfl⟩
    simp only [w, hneB, hnotr, ↓reduceIte]
    rw [hpre]
    simp [hE']
  have hsum_decomp : ∀ P : Finset (Fin N) → Prop, [DecidablePred P] →
      ∑ E ∈ (zeroSets U).filter P, w E =
        (if P B then (1 : R) else 0) +
        (∑ E' ∈ (zeroSets (U ∘ ι)).filter (fun E' => P (E'.map ι)), c.coeff E') +
        (∑ E' ∈ (zeroSets (U ∘ ι)).filter (fun E' => P (E'.map ι ∪ B)), - c.coeff E') := by
    intro P _
    let S0 : Finset (Finset (Fin N)) := if P B then {B} else ∅
    let S1 : Finset (Finset (Fin N)) :=
      ((zeroSets (U ∘ ι)).filter (fun E' => P (E'.map ι))).image (fun E' => E'.map ι)
    let S2 : Finset (Finset (Fin N)) :=
      ((zeroSets (U ∘ ι)).filter (fun E' => P (E'.map ι ∪ B))).image (fun E' => E'.map ι ∪ B)
    have hdisj01 : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro E hE0 hE1
      have hEB : E = B := by
        by_cases hPB : P B
        · simpa [S0, hPB] using hE0
        · simp [S0, hPB] at hE0
      obtain ⟨E', _, rfl⟩ := Finset.mem_image.mp hE1
      obtain ⟨j, hj⟩ := hBne
      exact Finset.disjoint_left.mp (hdisj_map E') (hEB.symm ▸ hj) hj
    have hdisj02 : Disjoint S0 S2 := by
      rw [Finset.disjoint_left]
      intro E hE0 hE2
      have hEB : E = B := by
        by_cases hPB : P B
        · simpa [S0, hPB] using hE0
        · simp [S0, hPB] at hE0
      obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hE2
      obtain ⟨i, hi⟩ := ((mem_zeroSets _ _).mp (Finset.mem_filter.mp hE').1).1
      have hmem : ι i ∈ E'.map ι ∪ B := Finset.mem_union_left _ (Finset.mem_map_of_mem ι hi)
      rw [hEB] at hmem
      exact hdisj i hmem
    have hdisj12 : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro E hE1 hE2
      obtain ⟨E₁, _, rfl⟩ := Finset.mem_image.mp hE1
      obtain ⟨E₂, _, hEq⟩ := Finset.mem_image.mp hE2
      obtain ⟨j, hj⟩ := hBne
      have hmem : j ∈ E₁.map ι := hEq ▸ Finset.mem_union_right _ hj
      exact Finset.disjoint_left.mp (hdisj_map E₁) hmem hj
    have hsub : S0 ∪ S1 ∪ S2 ⊆ (zeroSets U).filter P := by
      intro E hE
      rcases Finset.mem_union.mp hE with h01 | h2
      · rcases Finset.mem_union.mp h01 with h0 | h1
        · by_cases hPB : P B
          · simp only [S0, hPB, ↓reduceIte, Finset.mem_singleton] at h0
            subst h0
            exact Finset.mem_filter.mpr ⟨hB, hPB⟩
          · simp [S0, hPB] at h0
        · obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨hE'z, hPE'⟩ := Finset.mem_filter.mp hE'
          exact Finset.mem_filter.mpr ⟨hmem1 E' hE'z, hPE'⟩
      · obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨hE'z, hPE'⟩ := Finset.mem_filter.mp hE'
        exact Finset.mem_filter.mpr ⟨hmem2 E' hE'z, hPE'⟩
    have hzero_outside : ∀ E ∈ (zeroSets U).filter P, E ∉ S0 ∪ S1 ∪ S2 → w E = 0 := by
      intro E hE hnot
      have hPE : P E := (Finset.mem_filter.mp hE).2
      simp only [w]
      split_ifs with hEB h1 h2
      · exfalso; apply hnot
        refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
        subst hEB; simp [S0, hPE]
      · exfalso; apply hnot
        refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_image.mpr ⟨pre E, Finset.mem_filter.mpr ⟨h1.2, ?_⟩, hmap_pre E h1.1⟩
        rwa [hmap_pre E h1.1]
      · exfalso; apply hnot
        refine Finset.mem_union_right _ ?_
        have hunion : (pre (E \ B)).map ι ∪ B = E := by
          rw [hmap_pre (E \ B) h2.2.1, Finset.sdiff_union_of_subset h2.1]
        refine Finset.mem_image.mpr ⟨pre (E \ B), Finset.mem_filter.mpr ⟨h2.2.2, ?_⟩, hunion⟩
        rwa [hunion]
      · rfl
    rw [← Finset.sum_subset hsub hzero_outside]
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
        Finset.sum_union hdisj01]
    congr 1
    · congr 1
      · by_cases hPB : P B <;> simp [S0, hPB, hwB]
      · rw [Finset.sum_image (fun a _ b _ hab => Finset.map_injective ι hab)]
        exact Finset.sum_congr rfl fun E' hE' => hw1 E' (Finset.mem_filter.mp hE').1
    · rw [Finset.sum_image (fun a _ b _ hab => by
        have h1 : (a.map ι ∪ B) \ B = (b.map ι ∪ B) \ B := congrArg (· \ B) hab
        rw [Finset.union_sdiff_cancel_right (hdisj_map a),
            Finset.union_sdiff_cancel_right (hdisj_map b)] at h1
        exact Finset.map_injective ι h1)]
      exact Finset.sum_congr rfl fun E' hE' => hw2 E' (Finset.mem_filter.mp hE').1
  refine ⟨{
    coeff := w
    sum_eq_one := ?_
    moment_eq_zero := ?_ }⟩
  · have h := hsum_decomp (fun _ => True)
    simp only [Finset.filter_true, ↓reduceIte, Finset.sum_neg_distrib] at h
    rw [h, c.sum_eq_one]
    ring
  · intro J hJ1 hJt
    have h := hsum_decomp (fun E => J ⊆ E)
    rw [h]
    by_cases hJB : Disjoint J B
    · have hnotB : ¬ J ⊆ B := by
        intro hsub
        obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
        exact Finset.disjoint_left.mp hJB hj (hsub hj)
      simp only [hnotB, ↓reduceIte, zero_add]
      have hiff : ∀ E' : Finset (Fin M), J ⊆ E'.map ι ∪ B ↔ J ⊆ E'.map ι := by
        intro E'
        constructor
        · intro hsub j hj
          rcases Finset.mem_union.mp (hsub hj) with h1 | h2
          · exact h1
          · exact (Finset.disjoint_left.mp hJB hj h2).elim
        · intro hsub; exact hsub.trans Finset.subset_union_left
      simp only [hiff, Finset.sum_neg_distrib, add_neg_cancel]
    · rw [Finset.not_disjoint_iff] at hJB
      obtain ⟨j₀, hj₀J, hj₀B⟩ := hJB
      have h1_empty : (zeroSets (U ∘ ι)).filter (fun E' => J ⊆ E'.map ι) = ∅ := by
        ext E'
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro _ hsub
        exact Finset.disjoint_left.mp (hdisj_map E') (hsub hj₀J) hj₀B
      rw [h1_empty, Finset.sum_empty, add_zero]
      let J1 := J \ B
      have hJ1_card : J1.card ≤ t - 1 := by
        have hlt : J1.card < J.card := Finset.card_lt_card (by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, fun heq => ?_⟩
          have hmem : j₀ ∈ J1 := by rw [heq]; exact hj₀J
          exact (Finset.mem_sdiff.mp hmem).2 hj₀B)
        omega
      by_cases hJsubB : J ⊆ B
      · simp only [hJsubB, ↓reduceIte]
        have hall : ∀ E' : Finset (Fin M), J ⊆ E'.map ι ∪ B :=
          fun E' => hJsubB.trans Finset.subset_union_right
        simp only [hall, Finset.filter_true, Finset.sum_neg_distrib, c.sum_eq_one, add_neg_cancel]
      · simp only [hJsubB, ↓reduceIte, zero_add]
        have hJ1_pos : 1 ≤ J1.card := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hJsubB)
        by_cases hJ1r : ∀ j ∈ J1, j ∈ Set.range ι
        · let J' : Finset (Fin M) := pre J1
          have hJ'map : J'.map ι = J1 := hmap_pre J1 hJ1r
          have hJ'card : J'.card = J1.card := by rw [← Finset.card_map ι, hJ'map]
          have hiff : ∀ E' : Finset (Fin M), J ⊆ E'.map ι ∪ B ↔ J' ⊆ E' := by
            intro E'
            constructor
            · intro hsub i hi
              have hiJ1 : ι i ∈ J1 := (Finset.mem_filter.mp hi).2
              rcases Finset.mem_union.mp (hsub (Finset.mem_sdiff.mp hiJ1).1) with h1 | h2
              · obtain ⟨i', hi', heq⟩ := Finset.mem_map.mp h1
                exact ι.injective heq ▸ hi'
              · exact ((Finset.mem_sdiff.mp hiJ1).2 h2).elim
            · intro hsub j hj
              by_cases hjB : j ∈ B
              · exact Finset.mem_union_right _ hjB
              · have hj1 : j ∈ J1 := Finset.mem_sdiff.mpr ⟨hj, hjB⟩
                rw [← hJ'map] at hj1
                exact Finset.mem_union_left _ (Finset.map_subset_map.mpr hsub hj1)
          simp only [hiff, Finset.sum_neg_distrib]
          rw [c.moment_eq_zero J' (by omega) (by omega), neg_zero]
        · have h2_empty : (zeroSets (U ∘ ι)).filter (fun E' => J ⊆ E'.map ι ∪ B) = ∅ := by
            ext E'
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro _ hsub
            apply hJ1r
            intro j hj
            rcases Finset.mem_union.mp (hsub (Finset.mem_sdiff.mp hj).1) with h1 | h2
            · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1; exact ⟨i, rfl⟩
            · exact ((Finset.mem_sdiff.mp hj).2 h2).elim
          rw [h2_empty, Finset.sum_empty]

/-- Disjoint blocks criterion (Lemma 2.1(3)): `t + 1` pairwise disjoint nonempty zero sets
yield an integral `I_t`-identity. -/
theorem hasIncidenceIdentity_of_disjoint_blocks {G : Type*} [AddCommGroup G]
    {N t : ℕ} {U : Fin N → G} (B : Fin (t + 1) → Finset (Fin N))
    (hB : ∀ k, B k ∈ zeroSets U)
    (hdisj : Pairwise fun k₁ k₂ => Disjoint (B k₁) (B k₂)) :
    HasIncidenceIdentity ℤ U t := by
  classical
  induction t generalizing N with
  | zero =>
    refine ⟨{
      coeff := fun E => if E = B 0 then 1 else 0
      sum_eq_one := by simp [hB 0]
      moment_eq_zero := fun J h1 h0 => by omega }⟩
  | succ t ih =>
    let lastB := B (Fin.last (t + 1))
    let rest := Finset.univ.filter (fun j : Fin N => j ∉ lastB)
    let M := rest.card
    let eRest : Fin M ≃ {j : Fin N // j ∈ rest} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe rest)).symm
    let ι : Fin M ↪ Fin N := ⟨fun i => (eRest i).1, fun a b hab => eRest.injective (Subtype.ext hab)⟩
    have hι_disj : ∀ i : Fin M, ι i ∉ lastB := fun i =>
      (Finset.mem_filter.mp (eRest i).2).2
    let B' : Fin (t + 1) → Finset (Fin M) := fun k =>
      Finset.univ.filter (fun i : Fin M => ι i ∈ B k.castSucc)
    have hB'map : ∀ k : Fin (t + 1), (B' k).map ι = B k.castSucc := by
      intro k
      ext j
      simp only [B', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj
        have hnot : j ∉ lastB :=
          Finset.disjoint_left.mp (hdisj (Fin.castSucc_ne_last k)) hj
        have hmem : j ∈ rest := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
        refine ⟨eRest.symm ⟨j, hmem⟩, ?_, ?_⟩
        · change (eRest (eRest.symm ⟨j, hmem⟩)).1 ∈ B k.castSucc
          simpa using hj
        · change (eRest (eRest.symm ⟨j, hmem⟩)).1 = j
          simp
    have hB'z : ∀ k : Fin (t + 1), B' k ∈ zeroSets (U ∘ ι) := by
      intro k
      have hk := (mem_zeroSets U (B k.castSucc)).mp (hB k.castSucc)
      rw [mem_zeroSets]
      refine ⟨?_, ?_⟩
      · obtain ⟨j, hj⟩ := hk.1
        rw [← hB'map k] at hj
        obtain ⟨i, hi, _⟩ := Finset.mem_map.mp hj
        exact ⟨i, hi⟩
      · have hsum := hk.2
        rw [← hB'map k, Finset.sum_map] at hsum
        exact hsum
    have hB'disj : Pairwise fun k₁ k₂ => Disjoint (B' k₁) (B' k₂) := by
      intro k₁ k₂ hne
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      exact Finset.disjoint_left.mp (hdisj (Fin.castSucc_injective _ |>.ne hne))
        (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
    have hsub := ih B' hB'z hB'disj
    exact hasIncidenceIdentity_lift (by omega) (hB (Fin.last (t + 1))) ι hι_disj hsub

/-- Every sequence of length `(t + 1) * D(G)` contains `t + 1` pairwise disjoint nonempty
zero-sum subsets and therefore admits an integral `I_t`-identity. -/
theorem hasIncidenceIdentity_int_mul_davenport (G : Type*) [AddCommGroup G] [Fintype G]
    (t : ℕ) (U : Fin ((t + 1) * davenportConst G) → G) :
    HasIncidenceIdentity ℤ U t := by
  let D := davenportConst G
  have hblock : ∀ k : Fin (t + 1), ∃ E : Finset (Fin ((t + 1) * D)),
      E ∈ zeroSets U ∧ ∀ j ∈ E, k.val * D ≤ j.val ∧ j.val < (k.val + 1) * D := by
    intro k
    let ι : Fin D ↪ Fin ((t + 1) * D) :=
      ⟨fun i => ⟨k.val * D + i.val, by
        have hk : k.val + 1 ≤ t + 1 := k.isLt
        calc k.val * D + i.val < k.val * D + D := Nat.add_lt_add_left i.isLt _
          _ = (k.val + 1) * D := by ring
          _ ≤ (t + 1) * D := Nat.mul_le_mul_right D hk⟩,
       fun a b hab => Fin.ext (by
        have := congrArg Fin.val hab; simp only at this; omega)⟩
    obtain ⟨E', hE'⟩ := davenportConst_spec G (U ∘ ι)
    rw [mem_zeroSets] at hE'
    refine ⟨E'.map ι, ?_, ?_⟩
    · rw [mem_zeroSets]
      exact ⟨hE'.1.map, by rw [Finset.sum_map]; exact hE'.2⟩
    · intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      refine ⟨Nat.le_add_right _ _, ?_⟩
      calc k.val * D + i.val < k.val * D + D := Nat.add_lt_add_left i.isLt _
        _ = (k.val + 1) * D := by ring
  choose B hB using hblock
  refine hasIncidenceIdentity_of_disjoint_blocks B (fun k => (hB k).1) ?_
  intro k₁ k₂ hne
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  have h1 := (hB k₁).2 j hj₁
  have h2 := (hB k₂).2 j hj₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have : (k₁.val + 1) * D ≤ k₂.val * D := Nat.mul_le_mul_right D hlt
    omega
  · have : (k₂.val + 1) * D ≤ k₁.val * D := Nat.mul_le_mul_right D hgt
    omega

/-- Existence of a finite incidence threshold `kappa_t(G; K)` for every finite abelian
group `G`, commutative ring `K`, and degree `t`. -/
theorem exists_kappa_bound (G : Type*) [AddCommGroup G] [Fintype G]
    (K : Type*) [CommRing K] (t : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ U : Fin N → G, HasIncidenceIdentity K U t := by
  refine ⟨(t + 1) * davenportConst G, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.succ_pos t) (davenportConst_pos G)
  · intro U
    exact (hasIncidenceIdentity_int_mul_davenport G t U).ofInt

/-- The incidence threshold `kappa_t(G; K)`: the least integer `N ≥ 1` such that every
indexed sequence of length `N` over `G` admits an `I_t`-identity over `K`. -/
noncomputable def kappa (G : Type*) [AddCommGroup G] [Fintype G]
    (K : Type*) [CommRing K] (t : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_kappa_bound G K t)

theorem kappa_pos (G : Type*) [AddCommGroup G] [Fintype G] (K : Type*) [CommRing K] (t : ℕ) :
    1 ≤ kappa G K t := by
  classical
  exact (Nat.find_spec (exists_kappa_bound G K t)).1

theorem kappa_spec (G : Type*) [AddCommGroup G] [Fintype G] (K : Type*) [CommRing K] (t : ℕ) :
    ∀ U : Fin (kappa G K t) → G, HasIncidenceIdentity K U t := by
  classical
  exact (Nat.find_spec (exists_kappa_bound G K t)).2

theorem kappa_le_of_forall {G : Type*} [AddCommGroup G] [Fintype G]
    {K : Type*} [CommRing K] {t N : ℕ} (hN : 1 ≤ N)
    (h : ∀ U : Fin N → G, HasIncidenceIdentity K U t) :
    kappa G K t ≤ N := by
  classical
  exact Nat.find_min' (exists_kappa_bound G K t) ⟨hN, h⟩

theorem hasIncidenceIdentity_of_ge_kappa {G : Type*} [AddCommGroup G] [Fintype G]
    {K : Type*} [CommRing K] {t N : ℕ} (hN : kappa G K t ≤ N) (U : Fin N → G) :
    HasIncidenceIdentity K U t :=
  hasIncidenceIdentity_of_emb (Fin.castLEEmb hN) (kappa_spec G K t (U ∘ Fin.castLE hN))

theorem lt_kappa_of_not_hasIncidenceIdentity {G : Type*} [AddCommGroup G] [Fintype G]
    {K : Type*} [CommRing K] {t N : ℕ} (U : Fin N → G)
    (h : ¬ HasIncidenceIdentity K U t) :
    N < kappa G K t := by
  by_contra hge
  push Not at hge
  exact h (hasIncidenceIdentity_of_ge_kappa hge U)

theorem kappa_eq_of_addEquiv {G G' : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup G'] [Fintype G'] (e : G ≃+ G') (K : Type*) [CommRing K] (t : ℕ) :
    kappa G K t = kappa G' K t := by
  have hiff : ∀ N, (∀ U : Fin N → G, HasIncidenceIdentity K U t) ↔
      (∀ U' : Fin N → G', HasIncidenceIdentity K U' t) := by
    intro N
    constructor
    · intro h U'
      obtain ⟨c⟩ := h (e.symm ∘ U')
      have hz : zeroSets (e.symm ∘ U') = zeroSets U' := zeroSets_map_addEquiv e.symm U'
      exact ⟨{ coeff := c.coeff, sum_eq_one := hz ▸ c.sum_eq_one,
               moment_eq_zero := fun J h1 h2 => hz ▸ c.moment_eq_zero J h1 h2 }⟩
    · intro h U
      obtain ⟨c⟩ := h (e ∘ U)
      have hz : zeroSets (e ∘ U) = zeroSets U := zeroSets_map_addEquiv e U
      exact ⟨{ coeff := c.coeff, sum_eq_one := hz ▸ c.sum_eq_one,
               moment_eq_zero := fun J h1 h2 => hz ▸ c.moment_eq_zero J h1 h2 }⟩
  apply le_antisymm
  · exact kappa_le_of_forall (kappa_pos G' K t) ((hiff _).mpr (kappa_spec G' K t))
  · exact kappa_le_of_forall (kappa_pos G K t) ((hiff _).mp (kappa_spec G K t))

theorem kappa_le_of_ringHom {G : Type*} [AddCommGroup G] [Fintype G]
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : ℕ) :
    kappa G S t ≤ kappa G R t :=
  kappa_le_of_forall (kappa_pos G R t) (fun U => (kappa_spec G R t U).mapRingHom f)

/-- At degree `t = 0`, `kappa_0(G; K) = D(G)` for every nontrivial commutative ring `K`
(in particular for every field `K`). -/
theorem kappa_zero_eq_davenportConst (G : Type*) [AddCommGroup G] [Fintype G]
    (K : Type*) [CommRing K] [Nontrivial K] :
    kappa G K 0 = davenportConst G := by
  have hiff : ∀ N (U : Fin N → G), HasIncidenceIdentity K U 0 ↔ (zeroSets U).Nonempty := by
    intro N U
    constructor
    · rintro ⟨c⟩
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h1 := c.sum_eq_one
      rw [hne, Finset.sum_empty] at h1
      exact zero_ne_one h1
    · rintro ⟨E₀, hE₀⟩
      classical
      exact ⟨{
        coeff := fun E => if E = E₀ then 1 else 0
        sum_eq_one := by simp [hE₀]
        moment_eq_zero := fun _ h1 h0 => by omega }⟩
  apply le_antisymm
  · exact kappa_le_of_forall (davenportConst_pos G) (fun U => (hiff _ U).mpr (davenportConst_spec G U))
  · exact davenportConst_le_of_hasZeroSumSeq (kappa_pos G K 0) (fun U => (hiff _ U).mp (kappa_spec G K 0 U))

end IncidenceIdentities

end DavenportIncidence
