module

public import DavenportIncidence.Prelim
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Cyclotomic-Fourier and Coding-Theoretic Incidence Criteria

This module formalizes Section 4 (**Theorem 2**, `thm:fourier`) of
*Coding-Theoretic Zero-Sum Incidence Identities, Characteristic-p Exactness,
and Exact Thresholds for Elementary Abelian 2-Groups*:

1. **Cyclotomic-Fourier criterion**: explicit integral `I_t`-identities obtained by
   retracting cyclotomic weights `(-1)^{|E|+1} zeta_m^{-b(E)}` via any `ℤ`-linear map
   `π : ℤ[zeta_m] → ℤ` with `π(1) = 1`, together with proof that such a retraction always exists.
2. **Sphere-packing volume bound**: `|Q| * ∑_{k=0}^t choose(N, k) * (m - 1)^{N - k} < m^N`
   implies every `N`-term sequence over `Q` admits an integral `I_t`-identity.
3. **Binary covering-radius criterion**: for `C_2^r`, any vector `w ∈ F_2^N` at Hamming
   distance `≥ t + 1` from the linear code `C(U)` defines a `{+1, -1}`-weighted integral
   `I_t`-identity `c_E = (-1)^{1 + ∑_{j ∈ E} w_j}`.
4. **Hyperplane-Fourier criterion**: for any injective `U : Fin N → C_2^r` with
   `N ≥ 2^{r-1} + t + 1`, `c_E = (-1)^{|E| + 1}` is an integral `I_t`-identity.
-/

@[expose] public section

namespace DavenportIncidence

open Finset Complex

section CyclotomicRetraction

/-- The primitive `m`-th root of unity `zeta_m = exp(2 * pi * i / m) ∈ ℂ`. -/
noncomputable def zetaC (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

/-- `zeta_m` viewed inside the cyclotomic subalgebra `ℤ[zeta_m] ⊆ ℂ`. -/
noncomputable def zetaSub (m : ℕ) : Algebra.adjoin ℤ ({zetaC m} : Set ℂ) :=
  ⟨zetaC m, Algebra.subset_adjoin rfl⟩

lemma isPrimitiveRoot_zetaC {m : ℕ} (hm : 0 < m) : IsPrimitiveRoot (zetaC m) m :=
  Complex.isPrimitiveRoot_exp m hm.ne'

lemma zetaC_pow_eq_one {m : ℕ} (hm : 0 < m) : zetaC m ^ m = 1 :=
  (isPrimitiveRoot_zetaC hm).pow_eq_one

lemma zetaC_pow_mod {m : ℕ} (hm : 0 < m) (k : ℕ) : zetaC m ^ (k % m) = zetaC m ^ k := by
  have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, zetaC_pow_eq_one hm, one_pow, one_mul]

lemma zetaC_pow_val_add {m : ℕ} [NeZero m] (a b : ZMod m) :
    zetaC m ^ (a + b).val = zetaC m ^ a.val * zetaC m ^ b.val := by
  rw [ZMod.val_add, zetaC_pow_mod (NeZero.pos m), pow_add]

lemma zetaC_pow_val_neg {m : ℕ} [NeZero m] (a : ZMod m) :
    zetaC m ^ (-a).val = (zetaC m ^ a.val)⁻¹ := by
  have hmul : zetaC m ^ (-a).val * zetaC m ^ a.val = 1 := by
    rw [← zetaC_pow_val_add, neg_add_cancel, ZMod.val_zero, pow_zero]
  exact eq_inv_of_mul_eq_one_left hmul

lemma zetaC_ne_zero (m : ℕ) : zetaC m ≠ 0 := Complex.exp_ne_zero _

/-- For every `m ≥ 1`, there exists a `ℤ`-linear retraction `π : ℤ[zeta_m] →ₗ[ℤ] ℤ`
satisfying `π(1) = 1` (extraction of the constant coefficient modulo `Φ_m`). -/
theorem exists_cyclotomic_retraction (m : ℕ) (hm : 0 < m) :
    ∃ π : Algebra.adjoin ℤ ({zetaC m} : Set ℂ) →ₗ[ℤ] ℤ, π 1 = 1 := by
  classical
  have hprim : IsPrimitiveRoot (zetaC m) m := isPrimitiveRoot_zetaC hm
  have hint : IsIntegral ℤ (zetaC m) := hprim.isIntegral hm
  have hmin : Polynomial.cyclotomic m ℤ = minpoly ℤ (zetaC m) :=
    Polynomial.cyclotomic_eq_minpoly hprim hm
  have hmon : (Polynomial.cyclotomic m ℤ).Monic := Polynomial.cyclotomic.monic m ℤ
  have hmem_range : ∀ x : Algebra.adjoin ℤ ({zetaC m} : Set ℂ),
      ∃ p : Polynomial ℤ, Polynomial.aeval (zetaC m) p = (x : ℂ) := by
    intro x
    have hx : (x : ℂ) ∈ (Polynomial.aeval (R := ℤ) (zetaC m)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact x.2
    exact hx
  choose polyOf hpolyOf using hmem_range
  have hmod_eq : ∀ p₁ p₂ : Polynomial ℤ,
      Polynomial.aeval (zetaC m) p₁ = Polynomial.aeval (zetaC m) p₂ →
      p₁ %ₘ Polynomial.cyclotomic m ℤ = p₂ %ₘ Polynomial.cyclotomic m ℤ := by
    intro p₁ p₂ heq
    have hzero : Polynomial.aeval (zetaC m) (p₁ - p₂) = 0 := by
      rw [map_sub, heq, sub_self]
    have hdvd : Polynomial.cyclotomic m ℤ ∣ p₁ - p₂ := by
      rw [hmin]
      exact minpoly.isIntegrallyClosed_dvd hint hzero
    have hmod0 : (p₁ - p₂) %ₘ Polynomial.cyclotomic m ℤ = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr hdvd
    rw [Polynomial.sub_modByMonic] at hmod0
    exact sub_eq_zero.mp hmod0
  let π : Algebra.adjoin ℤ ({zetaC m} : Set ℂ) →ₗ[ℤ] ℤ :=
    { toFun := fun x => (polyOf x %ₘ Polynomial.cyclotomic m ℤ).coeff 0
      map_add' := fun x y => by
        have heq : Polynomial.aeval (zetaC m) (polyOf (x + y)) =
            Polynomial.aeval (zetaC m) (polyOf x + polyOf y) := by
          rw [map_add, hpolyOf, hpolyOf, hpolyOf]; rfl
        rw [hmod_eq _ _ heq, Polynomial.add_modByMonic, Polynomial.coeff_add]
      map_smul' := fun r x => by
        have heq : Polynomial.aeval (zetaC m) (polyOf (r • x)) =
            Polynomial.aeval (zetaC m) (Polynomial.C r * polyOf x) := by
          rw [map_mul, Polynomial.aeval_C, hpolyOf, hpolyOf]
          change ((r • x : Algebra.adjoin ℤ ({zetaC m} : Set ℂ)) : ℂ) = (r : ℂ) * (x : ℂ)
          simp [zsmul_eq_mul]
        rw [hmod_eq _ _ heq, RingHom.id_apply, smul_eq_mul]
        have hC : (Polynomial.C r * polyOf x) %ₘ Polynomial.cyclotomic m ℤ =
            Polynomial.C r * (polyOf x %ₘ Polynomial.cyclotomic m ℤ) := by
          have hdiv := Polynomial.modByMonic_add_div (polyOf x) (Polynomial.cyclotomic m ℤ)
          have hdeg_lt : (Polynomial.C r * (polyOf x %ₘ Polynomial.cyclotomic m ℤ)).degree <
              (Polynomial.cyclotomic m ℤ).degree := by
            calc (Polynomial.C r * (polyOf x %ₘ Polynomial.cyclotomic m ℤ)).degree
                ≤ (Polynomial.C r).degree + (polyOf x %ₘ Polynomial.cyclotomic m ℤ).degree :=
                  Polynomial.degree_mul_le _ _
              _ ≤ 0 + (polyOf x %ₘ Polynomial.cyclotomic m ℤ).degree := by
                  gcongr; exact Polynomial.degree_C_le
              _ = (polyOf x %ₘ Polynomial.cyclotomic m ℤ).degree := zero_add _
              _ < (Polynomial.cyclotomic m ℤ).degree := Polynomial.degree_modByMonic_lt _ hmon
          have hEq : Polynomial.C r * polyOf x =
              Polynomial.C r * (polyOf x %ₘ Polynomial.cyclotomic m ℤ) +
                Polynomial.cyclotomic m ℤ * (Polynomial.C r * (polyOf x /ₘ Polynomial.cyclotomic m ℤ)) := by
            calc Polynomial.C r * polyOf x
                = Polynomial.C r * (polyOf x %ₘ Polynomial.cyclotomic m ℤ +
                    Polynomial.cyclotomic m ℤ * (polyOf x /ₘ Polynomial.cyclotomic m ℤ)) := by
                      rw [hdiv]
              _ = _ := by ring
          have hmul0 : (Polynomial.cyclotomic m ℤ *
              (Polynomial.C r * (polyOf x /ₘ Polynomial.cyclotomic m ℤ))) %ₘ
              Polynomial.cyclotomic m ℤ = 0 :=
            (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_right _ _)
          rw [hEq, Polynomial.add_modByMonic, hmul0, add_zero,
              Polynomial.modByMonic_eq_self_iff hmon]
          exact hdeg_lt
        rw [hC, Polynomial.coeff_C_mul] }
  refine ⟨π, ?_⟩
  have h1 : Polynomial.aeval (zetaC m) (polyOf 1) = Polynomial.aeval (zetaC m) (1 : Polynomial ℤ) := by
    rw [hpolyOf, map_one]; rfl
  change (polyOf 1 %ₘ Polynomial.cyclotomic m ℤ).coeff 0 = 1
  rw [hmod_eq _ _ h1]
  have hdeg1 : (1 : Polynomial ℤ).degree < (Polynomial.cyclotomic m ℤ).degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hmon.ne_zero,
        Polynomial.natDegree_cyclotomic m ℤ]
    exact WithBot.coe_lt_coe.mpr (Nat.totient_pos.mpr hm)
  rw [(Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg1]
  simp

end CyclotomicRetraction

section CharacterOrthogonality

/-!
### Pontryagin Character Group and Orthogonality for Finite Abelian Groups
-/

/-- Canonical additive character `x ↦ zeta_d ^ (a * x)` on `ZMod d`. -/
noncomputable def zmodAddChar (d : ℕ) [NeZero d] (a : ZMod d) : AddChar (ZMod d) ℂ where
  toFun x := zetaC d ^ (a.val * x.val)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    have hd : 0 < d := NeZero.pos d
    have hmod : (a.val * ((x.val + y.val) % d)) % d = (a.val * x.val + a.val * y.val) % d := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_add]
    rw [ZMod.val_add, ← zetaC_pow_mod hd, hmod, zetaC_pow_mod hd, pow_add]

lemma sum_zmodAddChar (d : ℕ) [NeZero d] (x : ZMod d) :
    ∑ a : ZMod d, zmodAddChar d a x = if x = 0 then (d : ℂ) else 0 := by
  have hd : 0 < d := NeZero.pos d
  by_cases hx : x = 0
  · subst hx
    simp [zmodAddChar]
  · simp only [hx, ↓reduceIte]
    let ω : ℂ := zetaC d ^ x.val
    have hω_ne : ω ≠ 1 := by
      have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
      have hlt : x.val < d := ZMod.val_lt x
      intro h1
      have hdvd := (isPrimitiveRoot_zetaC hd).dvd_of_pow_eq_one x.val h1
      have := Nat.le_of_dvd hpos hdvd
      omega
    have hω_pow : ω ^ d = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zetaC_pow_eq_one hd, one_pow]
    have hsum_eq : ∑ a : ZMod d, zmodAddChar d a x = ∑ k ∈ Finset.range d, ω ^ k := by
      refine Finset.sum_bij (fun (a : ZMod d) _ => a.val)
        (fun a _ => Finset.mem_range.mpr (ZMod.val_lt a))
        (fun a _ b _ hab => ZMod.val_injective d hab)
        (fun k hk => ⟨(k : ZMod d), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
        (fun a _ => by simp only [zmodAddChar, AddChar.coe_mk, ω, ← pow_mul, mul_comm])
    rw [hsum_eq]
    have hgeom : (ω - 1) * ∑ k ∈ Finset.range d, ω ^ k = 0 := by
      rw [mul_comm, geom_sum_mul, hω_pow, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hω_ne)

/-- Product character `x ↦ ∏ i, zeta_{n_i} ^ (a_i * x_i)` on `∀ i : Fin r, ZMod (n i)`. -/
noncomputable def piAddChar {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)]
    (a : ∀ i : Fin r, ZMod (n i)) : AddChar (∀ i : Fin r, ZMod (n i)) ℂ where
  toFun x := ∏ i : Fin r, zmodAddChar (n i) (a i) (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

lemma addChar_map_sum {G ι : Type*} [AddCommGroup G] (χ : AddChar G ℂ)
    (s : Finset ι) (f : ι → G) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma piAddChar_bijective {r : ℕ} (n : Fin r → ℕ) [∀ i, NeZero (n i)] :
    Function.Bijective (piAddChar n) := by
  classical
  constructor
  · intro a b hab
    funext i
    have hval := congrArg
      (fun χ : AddChar (∀ j : Fin r, ZMod (n j)) ℂ =>
        χ (Pi.single i (1 : ZMod (n i)) : ∀ j : Fin r, ZMod (n j))) hab
    simp only [piAddChar, AddChar.coe_mk] at hval
    have hsingle : ∀ c : ∀ j : Fin r, ZMod (n j),
        ∏ j : Fin r, zmodAddChar (n j) (c j)
            ((Pi.single i (1 : ZMod (n i)) : ∀ j : Fin r, ZMod (n j)) j) =
          zetaC (n i) ^ (c i).val := by
      intro c
      rw [Finset.prod_eq_single i]
      · simp only [Pi.single_eq_same, zmodAddChar, AddChar.coe_mk]
        by_cases h1 : n i = 1
        · have : Subsingleton (ZMod (n i)) := h1 ▸ inferInstanceAs (Subsingleton (ZMod 1))
          have hc0 : c i = 0 := Subsingleton.elim _ _
          simp [hc0]
        · have hgt : 1 < n i := by have := NeZero.pos (n i); omega
          have hv1 : (1 : ZMod (n i)).val = 1 := ZMod.val_one'' (by omega)
          rw [hv1, mul_one]
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [hsingle a, hsingle b] at hval
    have hinj := (isPrimitiveRoot_zetaC (NeZero.pos (n i))).injOn_pow
    have hveq : (a i).val = (b i).val :=
      hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (a i))))
           (Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt (b i)))) hval
    exact ZMod.val_injective (n i) hveq
  · intro χ
    have hex : ∀ i : Fin r, ∃ a_i : ZMod (n i), χ (Pi.single i 1) = zetaC (n i) ^ a_i.val := by
      intro i
      have hpow : χ (Pi.single i 1) ^ (n i) = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        have h0 : (n i) • (Pi.single i (1 : ZMod (n i)) : ∀ j : Fin r, ZMod (n j)) = 0 := by
          funext j
          by_cases h : j = i
          · subst h; simp [nsmul_eq_mul]
          · simp [Pi.single_eq_of_ne h]
        rw [h0, AddChar.map_zero_eq_one]
      obtain ⟨k, hkl, hk⟩ := (isPrimitiveRoot_zetaC (NeZero.pos (n i))).eq_pow_of_pow_eq_one hpow
      refine ⟨(k : ZMod (n i)), ?_⟩
      rw [ZMod.val_natCast_of_lt hkl, hk]
    choose a ha using hex
    refine ⟨a, ?_⟩
    ext x
    have hx_sum : x = ∑ i : Fin r, (x i).val • (Pi.single i (1 : ZMod (n i))) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [nsmul_eq_mul]
      · intro i _ hij; rw [Pi.smul_apply, Pi.single_eq_of_ne hij.symm, smul_zero]
      · intro h; exact (h (Finset.mem_univ j)).elim
    conv_rhs => rw [hx_sum]
    rw [addChar_map_sum]
    simp only [piAddChar, AddChar.coe_mk, AddChar.map_nsmul_eq_pow, ha, ← pow_mul]
    refine Finset.prod_congr rfl fun i _ => rfl

/-- Explicit equivalence `AddChar Q ℂ ≃ Q` for every finite additive commutative group `Q`. -/
noncomputable def addCharEquiv (Q : Type*) [AddCommGroup Q] [Fintype Q] :
    AddChar Q ℂ ≃ Q := by
  let r := (exists_invariantFactors Q).choose
  let n := (exists_invariantFactors Q).choose_spec.choose
  have hspec := (exists_invariantFactors Q).choose_spec.choose_spec
  haveI : ∀ i : Fin r, NeZero (n i) := fun i => ⟨by
    have hgt : 1 < n i := hspec.1 i
    omega⟩
  let iso : Q ≃+ ∀ i : Fin r, ZMod (n i) := hspec.2.2.some
  let e1 : AddChar Q ℂ ≃ AddChar (∀ i : Fin r, ZMod (n i)) ℂ :=
    { toFun := fun χ => χ.compAddMonoidHom iso.symm.toAddMonoidHom
      invFun := fun ψ => ψ.compAddMonoidHom iso.toAddMonoidHom
      left_inv := fun χ => by ext q; simp
      right_inv := fun ψ => by ext x; simp }
  exact (e1.trans (Equiv.ofBijective (piAddChar n) (piAddChar_bijective n)).symm).trans
    iso.symm.toEquiv

/-- The finite set of all complex characters `Q̂ = AddChar Q ℂ` of a finite abelian group `Q`. -/
noncomputable def addCharFinset (Q : Type*) [AddCommGroup Q] [Fintype Q] :
    Finset (AddChar Q ℂ) :=
  Finset.univ.map (addCharEquiv Q).symm.toEmbedding

theorem mem_addCharFinset {Q : Type*} [AddCommGroup Q] [Fintype Q] (χ : AddChar Q ℂ) :
    χ ∈ addCharFinset Q := by
  simp only [addCharFinset, Finset.mem_map, Finset.mem_univ, Equiv.coe_toEmbedding, true_and]
  exact ⟨addCharEquiv Q χ, (addCharEquiv Q).symm_apply_apply χ⟩

theorem card_addCharFinset (Q : Type*) [AddCommGroup Q] [Fintype Q] :
    (addCharFinset Q).card = Fintype.card Q := by
  simp [addCharFinset]

/-- **Character orthogonality** on any finite additive commutative group `Q`:
`∑_{χ ∈ Q̂} χ(q) = |Q|` if `q = 0`, and `0` otherwise. -/
theorem sum_addChar_eq_ite {Q : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (q : Q) :
    ∑ χ ∈ addCharFinset Q, χ q = if q = 0 then (Fintype.card Q : ℂ) else 0 := by
  let r := (exists_invariantFactors Q).choose
  let n := (exists_invariantFactors Q).choose_spec.choose
  have hspec := (exists_invariantFactors Q).choose_spec.choose_spec
  have : ∀ i : Fin r, NeZero (n i) := fun i => ⟨by
    have hgt : 1 < n i := hspec.1 i
    omega⟩
  let iso : Q ≃+ ∀ i : Fin r, ZMod (n i) := hspec.2.2.some
  have hcard : Fintype.card Q = ∏ i : Fin r, n i := by
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_pi]
    simp [ZMod.card]
  have hsum_pi :
      ∑ χ ∈ addCharFinset Q, χ q =
      ∑ a : (∀ i : Fin r, ZMod (n i)), piAddChar n a (iso q) := by
    unfold addCharFinset
    rw [Finset.sum_map]
    refine Fintype.sum_equiv iso.toEquiv _ _ fun y => ?_
    change ((addCharEquiv Q).symm y) q = piAddChar n (iso y) (iso q)
    simp only [addCharEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.ofBijective_apply]
    rfl
  rw [hsum_pi]
  simp only [piAddChar, AddChar.coe_mk]
  rw [← Fintype.prod_sum (fun i a_i => zmodAddChar (n i) a_i (iso q i))]
  simp_rw [sum_zmodAddChar]
  by_cases hq : q = 0
  · subst hq
    simp only [↓reduceIte, map_zero, Pi.zero_apply, hcard, Nat.cast_prod]
    rfl
  · simp only [hq, ↓reduceIte]
    have hiso_ne : iso q ≠ 0 := fun h => hq (iso.injective (by rw [h, map_zero]))
    have hex : ∃ i : Fin r, iso q i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hiso_ne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

end CharacterOrthogonality

section TheoremFourier

/-- **Theorem 2(1) (`thm:fourier`) (Cyclotomic-Fourier criterion)**:
Let `Q` be a finite abelian group annihilated by `m ≥ 1` (in particular `m = exp(Q)`).
If `b : Fin N → ZMod m` has at least `t + 1` coordinate agreements with every character
evaluation `(χ(u_1), ..., χ(u_N))`, and `π : ℤ[zeta_m] →ₗ[ℤ] ℤ` satisfies `π(1) = 1`, then
`c_E = (-1)^{|E| + 1} * π(zeta_m^{-∑_{j ∈ E} b_j})` defines an integral `I_t`-identity for `U`. -/
noncomputable def cyclotomicFourierIdentity {Q : Type*} [AddCommGroup Q] [Fintype Q]
    {m : ℕ} (hm : 0 < m) (_hexp : ∀ q : Q, m • q = 0)
    {N t : ℕ} (U : Fin N → Q) (b : Fin N → ZMod m)
    (hagree : ∀ χ : AddChar Q ℂ,
      t + 1 ≤ (Finset.univ.filter (fun j : Fin N => χ (U j) = zetaC m ^ (b j).val)).card)
    (π : Algebra.adjoin ℤ ({zetaC m} : Set ℂ) →ₗ[ℤ] ℤ) (hπ1 : π 1 = 1) :
    IncidenceIdentity ℤ U t := by
  classical
  haveI : NeZero m := ⟨hm.ne'⟩
  let valHom : Algebra.adjoin ℤ ({zetaC m} : Set ℂ) →+* ℂ :=
    (Algebra.adjoin ℤ ({zetaC m} : Set ℂ)).val.toRingHom
  let α : Finset (Fin N) → Algebra.adjoin ℤ ({zetaC m} : Set ℂ) := fun E =>
    ∏ j ∈ E, (-(zetaSub m ^ (-b j).val))
  have hα_coe : ∀ E : Finset (Fin N),
      ((α E : Algebra.adjoin ℤ ({zetaC m} : Set ℂ)) : ℂ) =
        ∏ j ∈ E, (-(zetaC m ^ (b j).val)⁻¹) := by
    intro E
    change valHom (∏ j ∈ E, -(zetaSub m ^ (-b j).val)) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_neg, map_pow]
    change -(zetaC m ^ (-b j).val) = -(zetaC m ^ (b j).val)⁻¹
    rw [zetaC_pow_val_neg]
  have hα_formula : ∀ E : Finset (Fin N),
      -(α E) = (-1 : ℤ) ^ (E.card + 1) • (zetaSub m ^ (-∑ j ∈ E, b j).val) := by
    intro E
    apply Subtype.ext
    change valHom (-(α E)) = valHom (((-1 : ℤ) ^ (E.card + 1)) • (zetaSub m ^ (-∑ j ∈ E, b j).val))
    rw [map_neg, map_zsmul, map_pow]
    change -((α E : Algebra.adjoin ℤ ({zetaC m} : Set ℂ)) : ℂ) =
      ((-1 : ℤ) ^ (E.card + 1)) • (zetaC m ^ (-∑ j ∈ E, b j).val)
    rw [hα_coe]
    have hprod_neg : ∏ j ∈ E, (-(zetaC m ^ (b j).val)⁻¹) =
        (-1 : ℂ) ^ E.card * ∏ j ∈ E, (zetaC m ^ (b j).val)⁻¹ := by
      have : ∀ j ∈ E, (-(zetaC m ^ (b j).val)⁻¹) = (-1 : ℂ) * (zetaC m ^ (b j).val)⁻¹ :=
        fun j _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    have hprod_zeta : ∏ j ∈ E, (zetaC m ^ (b j).val)⁻¹ = zetaC m ^ (-∑ j ∈ E, b j).val := by
      clear hprod_neg
      rw [← Finset.sum_neg_distrib]
      induction E using Finset.induction_on with
      | empty => simp
      | @insert j E hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, zetaC_pow_val_add, zetaC_pow_val_neg, ih]
    rw [hprod_neg, hprod_zeta, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_succ]
    ring
  have hvanish : ∀ J : Finset (Fin N), J.card ≤ t →
      ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E ∧ ∑ j ∈ E, U j = 0), α E = 0 := by
    intro J hJt
    apply Subtype.ext
    change valHom (∑ E ∈ Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E ∧ ∑ j ∈ E, U j = 0), α E) = 0
    rw [map_sum]
    change ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E ∧ ∑ j ∈ E, U j = 0), (α E : ℂ) = 0
    have hcard_ne : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    apply (mul_right_inj' hcard_ne).mp
    rw [mul_zero]
    -- Multiply by `|Q|` and expand indicator `1[∑_{j ∈ E} U j = 0]` via character orthogonality.
    have hstep1 :
        (Fintype.card Q : ℂ) *
          ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E ∧ ∑ j ∈ E, U j = 0),
            (α E : ℂ) =
        ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E),
          (α E : ℂ) * ∑ χ ∈ addCharFinset Q, χ (∑ j ∈ E, U j) := by
      simp_rw [sum_addChar_eq_ite]
      rw [Finset.mul_sum]
      have hfilt :
          ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E),
            (α E : ℂ) * (if ∑ j ∈ E, U j = 0 then (Fintype.card Q : ℂ) else 0) =
          ∑ E ∈ (Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E)).filter
              (fun E => ∑ j ∈ E, U j = 0),
            (α E : ℂ) * (Fintype.card Q : ℂ) := by
        rw [Finset.sum_filter (s := Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E))
            (p := fun E => ∑ j ∈ E, U j = 0)]
        refine Finset.sum_congr rfl fun E _ => ?_
        split_ifs <;> ring
      rw [hfilt, Finset.filter_filter]
      refine Finset.sum_congr rfl fun E _ => mul_comm _ _
    rw [hstep1]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro χ _
    -- Factor `E = J ∪ F` with `F ⊆ univ \ J`.
    have hfactor :
        ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E),
          (α E : ℂ) * χ (∑ j ∈ E, U j) =
        (∏ j ∈ J, (-(zetaC m ^ (b j).val)⁻¹ * χ (U j))) *
          ∏ j ∈ Finset.univ \ J, (1 - (zetaC m ^ (b j).val)⁻¹ * χ (U j)) := by
      have hbij :
          ∑ E ∈ Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E),
            (α E : ℂ) * χ (∑ j ∈ E, U j) =
          ∑ F ∈ (Finset.univ \ J).powerset,
            (∏ j ∈ J, (-(zetaC m ^ (b j).val)⁻¹ * χ (U j))) *
              ∏ j ∈ F, (-(zetaC m ^ (b j).val)⁻¹ * χ (U j)) := by
        refine Finset.sum_bij (fun E _ => E \ J)
          (fun E _ => Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.subset_univ E) le_rfl))
          (fun E₁ hE₁ E₂ hE₂ heq => by
            have h1 := (Finset.mem_filter.mp hE₁).2
            have h2 := (Finset.mem_filter.mp hE₂).2
            rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq])
          (fun F hF => by
            have hFsub : F ⊆ Finset.univ \ J := Finset.mem_powerset.mp hF
            have hdisj : Disjoint F J := Finset.sdiff_disjoint.mono_left hFsub
            refine ⟨F ∪ J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩,
              Finset.union_sdiff_cancel_right hdisj⟩)
          (fun E hE => by
            have hJE : J ⊆ E := (Finset.mem_filter.mp hE).2
            rw [hα_coe, addChar_map_sum, ← Finset.prod_mul_distrib]
            have hdisj : Disjoint J (E \ J) := Finset.disjoint_sdiff
            have hunion : J ∪ (E \ J) = E := Finset.union_sdiff_of_subset hJE
            conv_lhs => rw [← hunion, Finset.prod_union hdisj])
      rw [hbij, ← Finset.mul_sum]
      congr 1
      have hprod := Finset.prod_add
        (f := fun j : Fin N => (-(zetaC m ^ (b j).val)⁻¹ * χ (U j)))
        (g := fun _ : Fin N => (1 : ℂ)) (Finset.univ \ J)
      simp only [Finset.prod_const_one, mul_one] at hprod
      rw [← hprod]
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hfactor]
    -- Find an index `j₀ ∈ A(χ) \ J` where the factor vanishes.
    let A := Finset.univ.filter (fun j : Fin N => χ (U j) = zetaC m ^ (b j).val)
    have hAcard : t + 1 ≤ A.card := hagree χ
    have hex : ∃ j₀ ∈ A, j₀ ∉ J := by
      by_contra hnone
      push Not at hnone
      have hle := Finset.card_le_card (hnone : A ⊆ J)
      omega
    obtain ⟨j₀, hj₀A, hj₀J⟩ := hex
    have hj₀_eq : χ (U j₀) = zetaC m ^ (b j₀).val := (Finset.mem_filter.mp hj₀A).2
    have hj₀_mem : j₀ ∈ Finset.univ \ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj₀J⟩
    have hfac0 : 1 - (zetaC m ^ (b j₀).val)⁻¹ * χ (U j₀) = 0 := by
      rw [hj₀_eq, inv_mul_cancel₀ (pow_ne_zero _ (zetaC_ne_zero m)), sub_self]
    rw [Finset.prod_eq_zero hj₀_mem hfac0, mul_zero]
  -- Assemble the `IncidenceIdentity ℤ U t`.
  refine
    { coeff := fun E => (-1 : ℤ) ^ (E.card + 1) * π (zetaSub m ^ (-∑ j ∈ E, b j).val)
      sum_eq_one := ?_
      moment_eq_zero := ?_ }
  · have hcoeff : ∀ E : Finset (Fin N),
        (-1 : ℤ) ^ (E.card + 1) * π (zetaSub m ^ (-∑ j ∈ E, b j).val) = π (-(α E)) := by
      intro E
      rw [hα_formula E, map_zsmul, zsmul_eq_mul, Int.cast_id]
    simp_rw [hcoeff]
    rw [← map_sum]
    have h0 := hvanish ∅ (Nat.zero_le t)
    have hsplit :
        Finset.univ.filter (fun E : Finset (Fin N) => ∅ ⊆ E ∧ ∑ j ∈ E, U j = 0) =
        insert ∅ (zeroSets U) := by
      ext E
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.empty_subset, true_and,
        Finset.mem_insert, mem_zeroSets]
      by_cases hE : E = ∅
      · subst hE; simp
      · simp [hE, Finset.ne_empty_iff_nonempty.mp hE]
    have hnotmem : (∅ : Finset (Fin N)) ∉ zeroSets U := by simp [mem_zeroSets]
    rw [hsplit, Finset.sum_insert hnotmem] at h0
    have hα0 : α ∅ = 1 := by simp [α]
    rw [hα0] at h0
    have hneg_sum : ∑ E ∈ zeroSets U, -α E = 1 := by
      rw [Finset.sum_neg_distrib]
      have h0' : ∑ E ∈ zeroSets U, α E + 1 = 0 := by rw [add_comm]; exact h0
      exact add_eq_zero_iff_neg_eq.mp h0'
    rw [hneg_sum, hπ1]
  · intro J hJ1 hJt
    have hcoeff : ∀ E : Finset (Fin N),
        (-1 : ℤ) ^ (E.card + 1) * π (zetaSub m ^ (-∑ j ∈ E, b j).val) = π (-(α E)) := by
      intro E
      rw [hα_formula E, map_zsmul, zsmul_eq_mul, Int.cast_id]
    simp_rw [hcoeff]
    rw [← map_sum, Finset.sum_neg_distrib]
    have hfilt : (zeroSets U).filter (fun E => J ⊆ E) =
        Finset.univ.filter (fun E : Finset (Fin N) => J ⊆ E ∧ ∑ j ∈ E, U j = 0) := by
      ext E
      simp only [Finset.mem_filter, mem_zeroSets, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, hsum⟩, hJE⟩; exact ⟨hJE, hsum⟩
      · rintro ⟨hJE, hsum⟩
        have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
        exact ⟨⟨hJne.mono hJE, hsum⟩, hJE⟩
    rw [hfilt, hvanish J hJt, neg_zero, map_zero]

/-- **Theorem 2(2) (`thm:fourier`) (Sphere-packing volume bound)**:
If `Q` is annihilated by `m ≥ 2` and `|Q| * ∑_{k=0}^t choose(N, k) * (m - 1)^{N - k} < m^N`,
then every `N`-term sequence `U` over `Q` admits an integral `I_t`-identity. -/
theorem sphere_packing_identity {Q : Type*} [AddCommGroup Q] [Fintype Q]
    {m : ℕ} (hm : 2 ≤ m) (hexp : ∀ q : Q, m • q = 0)
    {N t : ℕ}
    (hvol : Fintype.card Q *
      ∑ k ∈ Finset.range (t + 1), N.choose k * (m - 1) ^ (N - k) < m ^ N)
    (U : Fin N → Q) :
    HasIncidenceIdentity ℤ U t := by
  classical
  have hm_pos : 0 < m := by omega
  have : NeZero m := ⟨hm_pos.ne'⟩
  -- For each character `χ` and index `j`, pick `a χ j ∈ ZMod m` with `χ (U j) = zetaC m ^ (a χ j).val`.
  have ha_ex : ∀ (χ : AddChar Q ℂ) (j : Fin N),
      ∃ r : ZMod m, χ (U j) = zetaC m ^ r.val := by
    intro χ j
    have hpow : χ (U j) ^ m = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, hexp (U j), AddChar.map_zero_eq_one]
    obtain ⟨k, hkl, hk⟩ := (isPrimitiveRoot_zetaC hm_pos).eq_pow_of_pow_eq_one hpow
    exact ⟨(k : ZMod m), by rw [ZMod.val_natCast_of_lt hkl, hk]⟩
  choose a ha using ha_ex
  -- Count bad vectors `b : Fin N → ZMod m` agreeing with `a χ` in at most `t` coordinates.
  let Bad (χ : AddChar Q ℂ) : Finset (Fin N → ZMod m) :=
    Finset.univ.filter (fun b => (Finset.univ.filter (fun j : Fin N => b j = a χ j)).card ≤ t)
  have hBad_card : ∀ χ : AddChar Q ℂ,
      (Bad χ).card ≤ ∑ k ∈ Finset.range (t + 1), N.choose k * (m - 1) ^ (N - k) := by
    intro χ
    let fiber (A : Finset (Fin N)) : Finset (Fin N → ZMod m) :=
      Finset.univ.filter (fun b => Finset.univ.filter (fun j : Fin N => b j = a χ j) = A)
    have hfiber_card : ∀ A : Finset (Fin N), (fiber A).card = (m - 1) ^ (N - A.card) := by
      intro A
      -- Biject `fiber A` with `∀ j : {j : Fin N // j ∉ A}, {x : ZMod m // x ≠ a χ j}`.
      let e : {b : Fin N → ZMod m // b ∈ fiber A} ≃
          (∀ j : {j : Fin N // j ∉ A}, {x : ZMod m // x ≠ a χ j.1}) :=
        { toFun := fun ⟨b, hb⟩ ⟨j, hj⟩ => ⟨b j, by
            have hEq := (Finset.mem_filter.mp hb).2
            intro hba
            have : j ∈ A := by
              rw [← hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩
            exact hj this⟩
          invFun := fun f =>
            ⟨fun j => if h : j ∈ A then a χ j else (f ⟨j, h⟩).1,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h : j ∈ A
              · simp [h]
              · simp only [h, ↓reduceDIte, iff_false]
                exact (f ⟨j, h⟩).2⟩⟩
          left_inv := fun ⟨b, hb⟩ => by
            apply Subtype.ext
            funext j
            have hEq := (Finset.mem_filter.mp hb).2
            by_cases h : j ∈ A
            · simp only [h, ↓reduceDIte]
              have : j ∈ Finset.univ.filter (fun j : Fin N => b j = a χ j) := hEq.symm ▸ h
              exact (Finset.mem_filter.mp this).2.symm
            · simp [h]
          right_inv := fun f => by
            funext ⟨j, hj⟩
            apply Subtype.ext
            simp [hj] }
      rw [← Fintype.card_coe (fiber A), Fintype.card_congr e, Fintype.card_pi]
      have hne_card : ∀ j : {j : Fin N // j ∉ A},
          Fintype.card {x : ZMod m // x ≠ a χ j.1} = m - 1 := by
        intro j
        rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype_eq]
      simp_rw [hne_card]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_fin,
          Fintype.card_coe]
    have hBad_sub : Bad χ ⊆
        ((Finset.range (t + 1)).biUnion (fun k => (Finset.univ : Finset (Fin N)).powersetCard k)).biUnion fiber := by
      intro b hb
      let A := Finset.univ.filter (fun j : Fin N => b j = a χ j)
      have hAle : A.card ≤ t := (Finset.mem_filter.mp hb).2
      refine Finset.mem_biUnion.mpr ⟨A, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      exact Finset.mem_biUnion.mpr ⟨A.card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    have hsum_biUnion : ∀ (s : Finset ℕ) (f : ℕ → Finset (Finset (Fin N)))
        (g : Finset (Fin N) → ℕ), ∑ x ∈ s.biUnion f, g x ≤ ∑ a ∈ s, ∑ x ∈ f a, g x := by
      intro s f g
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hunion_le : ∑ x ∈ f a ∪ s.biUnion f, g x ≤
            ∑ x ∈ f a, g x + ∑ x ∈ s.biUnion f, g x := by
          have := Finset.sum_union_inter (s₁ := f a) (s₂ := s.biUnion f) (f := g)
          omega
        omega
    calc (Bad χ).card
        ≤ (((Finset.range (t + 1)).biUnion
            (fun k => (Finset.univ : Finset (Fin N)).powersetCard k)).biUnion fiber).card :=
          Finset.card_le_card hBad_sub
      _ ≤ ∑ A ∈ (Finset.range (t + 1)).biUnion
            (fun k => (Finset.univ : Finset (Fin N)).powersetCard k), (fiber A).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range (t + 1),
            ∑ A ∈ (Finset.univ : Finset (Fin N)).powersetCard k, (fiber A).card :=
          hsum_biUnion (Finset.range (t + 1)) (fun k => (Finset.univ : Finset (Fin N)).powersetCard k)
            (fun A => (fiber A).card)
      _ = ∑ k ∈ Finset.range (t + 1), N.choose k * (m - 1) ^ (N - k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hterm : ∀ A ∈ (Finset.univ : Finset (Fin N)).powersetCard k,
              (fiber A).card = (m - 1) ^ (N - k) := fun A hA => by
            rw [hfiber_card A, (Finset.mem_powersetCard.mp hA).2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hunion_lt : ((addCharFinset Q).biUnion Bad).card < (Finset.univ : Finset (Fin N → ZMod m)).card := by
    calc ((addCharFinset Q).biUnion Bad).card
        ≤ ∑ χ ∈ addCharFinset Q, (Bad χ).card := Finset.card_biUnion_le
      _ ≤ ∑ _χ ∈ addCharFinset Q, ∑ k ∈ Finset.range (t + 1), N.choose k * (m - 1) ^ (N - k) :=
          Finset.sum_le_sum fun χ _ => hBad_card χ
      _ = Fintype.card Q * ∑ k ∈ Finset.range (t + 1), N.choose k * (m - 1) ^ (N - k) := by
          rw [Finset.sum_const, card_addCharFinset, smul_eq_mul]
      _ < m ^ N := hvol
      _ = (Finset.univ : Finset (Fin N → ZMod m)).card := by
          simp [ZMod.card]
  have hne : ((Finset.univ : Finset (Fin N → ZMod m)) \ (addCharFinset Q).biUnion Bad).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
    omega
  obtain ⟨b, hb⟩ := hne
  have hb_not : b ∉ (addCharFinset Q).biUnion Bad := (Finset.mem_sdiff.mp hb).2
  have hagree : ∀ χ : AddChar Q ℂ,
      t + 1 ≤ (Finset.univ.filter (fun j : Fin N => χ (U j) = zetaC m ^ (b j).val)).card := by
    intro χ
    have hnotBad : b ∉ Bad χ := fun h =>
      hb_not (Finset.mem_biUnion.mpr ⟨χ, mem_addCharFinset χ, h⟩)
    have hgt : t < (Finset.univ.filter (fun j : Fin N => b j = a χ j)).card := by
      simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotBad
      exact hnotBad
    have hsub : Finset.univ.filter (fun j : Fin N => b j = a χ j) ⊆
        Finset.univ.filter (fun j : Fin N => χ (U j) = zetaC m ^ (b j).val) := by
      intro j hj
      have hba : b j = a χ j := (Finset.mem_filter.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hba, ha χ j]⟩
    have := Finset.card_le_card hsub
    omega
  obtain ⟨π, hπ1⟩ := exists_cyclotomic_retraction m hm_pos
  exact ⟨cyclotomicFourierIdentity hm_pos hexp U b hagree π hπ1⟩

section BinaryCoveringRadius

/-- The binary linear code `C(U) = { (ℓ(u_1), ..., ℓ(u_N)) : ℓ ∈ (F_2^r)^* } ⊆ F_2^N`
associated to a sequence `U : Fin N → C_2^r`. -/
def binaryCode {r N : ℕ} (U : Fin N → (Fin r → ZMod 2)) : Finset (Fin N → ZMod 2) :=
  Finset.univ.image (fun ℓ : Fin r → ZMod 2 => fun j : Fin N => ∑ i : Fin r, ℓ i * U j i)

lemma zero_mem_binaryCode {r N : ℕ} (U : Fin N → (Fin r → ZMod 2)) :
    (0 : Fin N → ZMod 2) ∈ binaryCode U := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
  funext j; simp

lemma binaryCode_nonempty {r N : ℕ} (U : Fin N → (Fin r → ZMod 2)) :
    (binaryCode U).Nonempty :=
  ⟨0, zero_mem_binaryCode U⟩

/-- Distance from a vector `w ∈ F_2^N` to a nonempty binary code `C ⊆ F_2^N`. -/
def codeDist {N : ℕ} (w : Fin N → ZMod 2) (C : Finset (Fin N → ZMod 2)) (hC : C.Nonempty) : ℕ :=
  (C.image (fun c => hammingDist w c)).min' (hC.image _)

/-- Covering radius `ρ(C) = max_{w ∈ F_2^N} min_{c ∈ C} d_H(w, c)` of a nonempty binary code `C`. -/
def coveringRadius {N : ℕ} (C : Finset (Fin N → ZMod 2)) (hC : C.Nonempty) : ℕ :=
  Finset.univ.sup (fun w : Fin N → ZMod 2 => codeDist w C hC)

lemma le_codeDist_iff {N : ℕ} (w : Fin N → ZMod 2) (C : Finset (Fin N → ZMod 2))
    (hC : C.Nonempty) (d : ℕ) :
    d ≤ codeDist w C hC ↔ ∀ c ∈ C, d ≤ hammingDist w c := by
  unfold codeDist
  rw [Finset.le_min'_iff]
  simp only [Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

lemma exists_vector_of_le_coveringRadius {N : ℕ} (C : Finset (Fin N → ZMod 2))
    (hC : C.Nonempty) {d : ℕ} (hd : d ≤ coveringRadius C hC) :
    ∃ w : Fin N → ZMod 2, ∀ c ∈ C, d ≤ hammingDist w c := by
  unfold coveringRadius at hd
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun w : Fin N → ZMod 2 => codeDist w C hC)
  refine ⟨w, (le_codeDist_iff w C hC d).mp ?_⟩
  omega

lemma zetaC_two : zetaC 2 = -1 := by
  unfold zetaC
  have h : (2 : ℂ) * Real.pi * Complex.I / (2 : ℕ) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

/-- Every character `χ : AddChar (Fin r → ZMod 2) ℂ` has the form `u ↦ (-1)^{ℓ · u}`. -/
lemma exists_linear_of_addChar_elemTwo {r : ℕ} (χ : AddChar (Fin r → ZMod 2) ℂ) :
    ∃ ℓ : Fin r → ZMod 2, ∀ u : Fin r → ZMod 2,
      χ u = (-1 : ℂ) ^ (∑ i : Fin r, ℓ i * u i).val := by
  have hbij := piAddChar_bijective (fun _ : Fin r => 2)
  obtain ⟨ℓ, rfl⟩ := hbij.2 χ
  refine ⟨ℓ, fun u => ?_⟩
  simp only [piAddChar, AddChar.coe_mk, zmodAddChar, zetaC_two]
  have hpow : ∀ x : ZMod 2, (-1 : ℂ) ^ x.val = (-1 : ℂ) ^ x.val := fun _ => rfl
  have hprod : ∏ i : Fin r, (-1 : ℂ) ^ ((ℓ i).val * (u i).val) =
      (-1 : ℂ) ^ (∑ i : Fin r, ℓ i * u i).val := by
    have hterm : ∀ i : Fin r,
        (-1 : ℂ) ^ ((ℓ i).val * (u i).val) = (-1 : ℂ) ^ (ℓ i * u i).val := by
      intro i
      rw [← zetaC_two, ← zetaC_pow_mod (by omega : 0 < 2), ← ZMod.val_mul, zetaC_two]
    simp_rw [hterm]
    clear hterm
    induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← zetaC_two, zetaC_pow_val_add]
  exact hprod

lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Explicit `ℤ`-linear retraction `π_2 : ℤ[-1] →ₗ[ℤ] ℤ` with `π_2(1) = 1` and `π_2((-1)^k) = (-1)^k`. -/
lemma exists_retraction_two :
    ∃ π : Algebra.adjoin ℤ ({zetaC 2} : Set ℂ) →ₗ[ℤ] ℤ,
      π 1 = 1 ∧ ∀ k : ℕ, π (zetaSub 2 ^ k) = (-1 : ℤ) ^ k := by
  obtain ⟨π, hπ1⟩ := exists_cyclotomic_retraction 2 (by omega)
  refine ⟨π, hπ1, fun k => ?_⟩
  have hz : zetaSub 2 = -1 := by
    apply Subtype.ext
    change zetaC 2 = -1
    exact zetaC_two
  rw [hz]
  have hpow : (-1 : Algebra.adjoin ℤ ({zetaC 2} : Set ℂ)) ^ k = ((-1 : ℤ) ^ k) • (1 : _) := by
    apply Subtype.ext
    let valHom : Algebra.adjoin ℤ ({zetaC 2} : Set ℂ) →+* ℂ :=
      (Algebra.adjoin ℤ ({zetaC 2} : Set ℂ)).val.toRingHom
    change valHom ((-1) ^ k) = valHom (((-1 : ℤ) ^ k) • (1 : _))
    rw [map_pow, map_neg, map_one, map_zsmul, map_one, zsmul_eq_mul, mul_one]
    norm_cast
  rw [hpow, map_zsmul, hπ1, zsmul_eq_mul, mul_one, Int.cast_id]

/-- **Theorem 2(3) (`thm:fourier`) (Binary covering-radius criterion)**:
For `U : Fin N → C_2^r`, any vector `w ∈ F_2^N` at Hamming distance `≥ t + 1` from `C(U)`
yields an explicit `{+1, -1}`-weighted integral `I_t`-identity
`c_E = (-1)^{1 + ∑_{j ∈ E} w_j}`. -/
noncomputable def binaryCoveringRadiusIdentity {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2))
    (w : Fin N → ZMod 2)
    (hdist : ∀ c ∈ binaryCode U, t + 1 ≤ hammingDist w c) :
    IncidenceIdentity ℤ U t := by
  classical
  have hexp2 : ∀ q : Fin r → ZMod 2, (2 : ℕ) • q = 0 := by
    intro q; funext i
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rfl
  let b : Fin N → ZMod 2 := fun j => 1 - w j
  have hagree : ∀ χ : AddChar (Fin r → ZMod 2) ℂ,
      t + 1 ≤ (Finset.univ.filter (fun j : Fin N => χ (U j) = zetaC 2 ^ (b j).val)).card := by
    intro χ
    obtain ⟨ℓ, hℓ⟩ := exists_linear_of_addChar_elemTwo χ
    let c : Fin N → ZMod 2 := fun j => ∑ i : Fin r, ℓ i * U j i
    have hc_mem : c ∈ binaryCode U := Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, rfl⟩
    have hhd : t + 1 ≤ hammingDist w c := hdist c hc_mem
    refine hhd.trans ?_
    unfold hammingDist
    refine Finset.card_le_card ?_
    intro j hj
    have hne : w j ≠ c j := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hℓ (U j), zetaC_two]
    have hcb : c j = b j := by
      dsimp only [b]
      rcases zmod2_eq_zero_or_one (w j) with hw0 | hw1 <;>
        rcases zmod2_eq_zero_or_one (c j) with hc0 | hc1
      · exact (hne (hw0.trans hc0.symm)).elim
      · rw [hw0, hc1, sub_zero]
      · rw [hw1, hc0, sub_self]
      · exact (hne (hw1.trans hc1.symm)).elim
    rw [← hcb]
  let π := (exists_retraction_two).choose
  have hπ_spec := (exists_retraction_two).choose_spec
  let base := cyclotomicFourierIdentity (by omega : 0 < 2) hexp2 U b hagree π hπ_spec.1
  have hcoeff_eq : ∀ E : Finset (Fin N),
      base.coeff E = (-1 : ℤ) ^ (1 + ∑ j ∈ E, (w j).val) := by
    intro E
    change (-1 : ℤ) ^ (E.card + 1) * π (zetaSub 2 ^ (-∑ j ∈ E, b j).val) =
      (-1 : ℤ) ^ (1 + ∑ j ∈ E, (w j).val)
    rw [hπ_spec.2, ← pow_add]
    have hmod2 : (E.card + 1 + (-∑ j ∈ E, b j).val) % 2 = (1 + ∑ j ∈ E, (w j).val) % 2 := by
      have hcast : (((E.card + 1 + (-∑ j ∈ E, b j).val : ℕ) : ZMod 2)) =
          (((1 + ∑ j ∈ E, (w j).val : ℕ) : ZMod 2)) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
        have hsum_b : ∑ j ∈ E, b j = (E.card : ZMod 2) - ∑ j ∈ E, w j := by
          simp only [b, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsum_w : (∑ j ∈ E, ((w j).val : ZMod 2)) = ∑ j ∈ E, w j :=
          Finset.sum_congr rfl fun j _ => ZMod.natCast_zmod_val (w j)
        rw [hsum_b, hsum_w]
        have h2 : ∀ x : ZMod 2, -x = x := fun x => by
          rcases zmod2_eq_zero_or_one x with rfl | rfl
          · simp
          · exact ZMod.val_injective 2 rfl
        have hself : ∀ x : ZMod 2, x + x = 0 := fun x => by
          rcases zmod2_eq_zero_or_one x with rfl | rfl
          · simp
          · exact ZMod.val_injective 2 rfl
        calc (E.card : ZMod 2) + 1 + -((E.card : ZMod 2) - ∑ j ∈ E, w j)
            = (E.card : ZMod 2) + 1 + ((E.card : ZMod 2) + ∑ j ∈ E, w j) := by
                rw [h2, sub_eq_add_neg, h2]
          _ = ((E.card : ZMod 2) + (E.card : ZMod 2)) + (1 + ∑ j ∈ E, w j) := by ring
          _ = 1 + ∑ j ∈ E, w j := by rw [hself, zero_add]
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv
      exact hv
    have hpow_mod : ∀ n : ℕ, (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n % 2) := by
      intro n
      have hd := (Nat.div_add_mod n 2).symm
      conv_lhs => rw [hd, pow_add, pow_mul]
      norm_num
    rw [hpow_mod, hpow_mod (1 + ∑ j ∈ E, (w j).val), hmod2]
  exact
    { coeff := fun E => (-1 : ℤ) ^ (1 + ∑ j ∈ E, (w j).val)
      sum_eq_one := by
        simp_rw [← hcoeff_eq]
        exact base.sum_eq_one
      moment_eq_zero := fun J h1 h2 => by
        simp_rw [← hcoeff_eq]
        exact base.moment_eq_zero J h1 h2 }

theorem binaryCoveringRadiusIdentity_pm_one {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2))
    (w : Fin N → ZMod 2) (hdist : ∀ c ∈ binaryCode U, t + 1 ≤ hammingDist w c)
    (E : Finset (Fin N)) :
    (binaryCoveringRadiusIdentity U w hdist).coeff E = 1 ∨
      (binaryCoveringRadiusIdentity U w hdist).coeff E = -1 := by
  change (-1 : ℤ) ^ (1 + ∑ j ∈ E, (w j).val) = 1 ∨ (-1 : ℤ) ^ (1 + ∑ j ∈ E, (w j).val) = -1
  exact neg_one_pow_eq_or ℤ _

/-- Binary covering-radius existence form: if `ρ(C(U)) ≥ t + 1`, then `U` admits an integral
`I_t`-identity with all weights in `{+1, -1}`. -/
theorem exists_pm_one_identity_of_coveringRadius {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2))
    (hρ : t + 1 ≤ coveringRadius (binaryCode U) (binaryCode_nonempty U)) :
    ∃ c : IncidenceIdentity ℤ U t, ∀ E ∈ zeroSets U, c.coeff E = 1 ∨ c.coeff E = -1 := by
  obtain ⟨w, hw⟩ := exists_vector_of_le_coveringRadius (binaryCode U) (binaryCode_nonempty U) hρ
  exact ⟨binaryCoveringRadiusIdentity U w hw,
    fun E _ => binaryCoveringRadiusIdentity_pm_one U w hw E⟩

/-- Binary sphere-packing bound with `{+1, -1}` weights: if `2^r * ∑_{k=0}^t choose(N, k) < 2^N`,
then every `U : Fin N → C_2^r` admits an integral `I_t`-identity with weights in `{+1, -1}`. -/
theorem sphere_packing_binary_pm_one {r N t : ℕ}
    (hvol : 2 ^ r * ∑ k ∈ Finset.range (t + 1), N.choose k < 2 ^ N)
    (U : Fin N → (Fin r → ZMod 2)) :
    ∃ c : IncidenceIdentity ℤ U t, ∀ E ∈ zeroSets U, c.coeff E = 1 ∨ c.coeff E = -1 := by
  classical
  -- Count the Hamming ball of radius `t` around each codeword `c ∈ binaryCode U`.
  let Ball (c : Fin N → ZMod 2) : Finset (Fin N → ZMod 2) :=
    Finset.univ.filter (fun w => hammingDist w c ≤ t)
  have hBall_card : ∀ c : Fin N → ZMod 2,
      (Ball c).card ≤ ∑ k ∈ Finset.range (t + 1), N.choose k := by
    intro c
    let diffSet (w : Fin N → ZMod 2) : Finset (Fin N) :=
      Finset.univ.filter (fun j : Fin N => w j ≠ c j)
    have hinj : Set.InjOn diffSet (Ball c : Set (Fin N → ZMod 2)) := by
      intro w₁ _ w₂ _ hEq
      funext j
      have hiff : w₁ j ≠ c j ↔ w₂ j ≠ c j := by
        have hmem := Finset.ext_iff.mp hEq j
        simpa [diffSet] using hmem
      rcases zmod2_eq_zero_or_one (w₁ j) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (w₂ j) with hb | hb <;>
        rcases zmod2_eq_zero_or_one (c j) with hc | hc <;>
        simp_all
    have hmaps : Set.MapsTo diffSet (Ball c : Set (Fin N → ZMod 2))
        ((Finset.range (t + 1)).biUnion (fun k => (Finset.univ : Finset (Fin N)).powersetCard k) :
          Set (Finset (Fin N))) := by
      intro w hw
      have hd : (diffSet w).card ≤ t := (Finset.mem_filter.mp hw).2
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨(diffSet w).card, Finset.mem_range.mpr (by omega),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩)
    calc (Ball c).card
        ≤ ((Finset.range (t + 1)).biUnion
            (fun k => (Finset.univ : Finset (Fin N)).powersetCard k)).card :=
          Finset.card_le_card_of_injOn diffSet hmaps hinj
      _ ≤ ∑ k ∈ Finset.range (t + 1), ((Finset.univ : Finset (Fin N)).powersetCard k).card :=
          Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (t + 1), N.choose k := by
          refine Finset.sum_congr rfl fun k _ => by simp
  have hcode_le : (binaryCode U).card ≤ 2 ^ r := by
    calc (binaryCode U).card ≤ (Finset.univ : Finset (Fin r → ZMod 2)).card := Finset.card_image_le
      _ = 2 ^ r := by simp [ZMod.card]
  have hunion_lt : ((binaryCode U).biUnion Ball).card <
      (Finset.univ : Finset (Fin N → ZMod 2)).card := by
    calc ((binaryCode U).biUnion Ball).card
        ≤ ∑ c ∈ binaryCode U, (Ball c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ binaryCode U, ∑ k ∈ Finset.range (t + 1), N.choose k :=
          Finset.sum_le_sum fun c _ => hBall_card c
      _ = (binaryCode U).card * ∑ k ∈ Finset.range (t + 1), N.choose k := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 ^ r * ∑ k ∈ Finset.range (t + 1), N.choose k :=
          Nat.mul_le_mul_right _ hcode_le
      _ < 2 ^ N := hvol
      _ = (Finset.univ : Finset (Fin N → ZMod 2)).card := by simp [ZMod.card]
  have hne : ((Finset.univ : Finset (Fin N → ZMod 2)) \ (binaryCode U).biUnion Ball).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
    omega
  obtain ⟨w, hw⟩ := hne
  have hw_not : w ∉ (binaryCode U).biUnion Ball := (Finset.mem_sdiff.mp hw).2
  have hdist : ∀ c ∈ binaryCode U, t + 1 ≤ hammingDist w c := by
    intro c hc
    have hnotB : w ∉ Ball c := fun h => hw_not (Finset.mem_biUnion.mpr ⟨c, hc, h⟩)
    simp only [Ball, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotB
    omega
  exact ⟨binaryCoveringRadiusIdentity U w hdist,
    fun E _ => binaryCoveringRadiusIdentity_pm_one U w hdist E⟩

/-- An affine hyperplane `{x ∈ F_2^r : ℓ · x = 1}` for nonzero `ℓ ∈ F_2^r` has cardinality `2^(r-1)`. -/
theorem card_affine_hyperplane_elemTwo {r : ℕ} (ℓ : Fin r → ZMod 2) (hℓ : ℓ ≠ 0) :
    (Finset.univ.filter (fun x : Fin r → ZMod 2 => ∑ i : Fin r, ℓ i * x i = 1)).card =
      2 ^ (r - 1) := by
  classical
  have hex : ∃ i₀ : Fin r, ℓ i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hℓ (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hr_pos : 1 ≤ r := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
  have hℓi₀ : ℓ i₀ = 1 := by
    rcases zmod2_eq_zero_or_one (ℓ i₀) with h0 | h1
    · exact (hi₀ h0).elim
    · exact h1
  let S1 := Finset.univ.filter (fun x : Fin r → ZMod 2 => ∑ i : Fin r, ℓ i * x i = 1)
  let S0 := Finset.univ.filter (fun x : Fin r → ZMod 2 => ∑ i : Fin r, ℓ i * x i = 0)
  let flip : (Fin r → ZMod 2) → (Fin r → ZMod 2) := fun x => x + Pi.single i₀ 1
  have hflip_dot : ∀ x : Fin r → ZMod 2,
      ∑ i : Fin r, ℓ i * (flip x) i = (∑ i : Fin r, ℓ i * x i) + 1 := by
    intro x
    have hterm : ∀ i : Fin r,
        ℓ i * (flip x) i = ℓ i * x i + (if i = i₀ then 1 else 0) := by
      intro i
      simp only [flip, Pi.add_apply, mul_add]
      congr 1
      by_cases h : i = i₀
      · subst h; simp [hℓi₀]
      · simp only [h, ↓reduceIte, Pi.single_eq_of_ne h, mul_zero]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
  have hcard_eq : S1.card = S0.card := by
    refine Finset.card_bij (fun x _ => flip x)
      (fun x hx => by
        have h1 := (Finset.mem_filter.mp hx).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hflip_dot, h1]
        exact ZMod.val_injective 2 rfl)
      (fun x _ y _ hxy => by
        have := congrArg (fun v => v - Pi.single i₀ (1 : ZMod 2)) hxy
        simpa [flip] using this)
      (fun y hy => by
        have h0 := (Finset.mem_filter.mp hy).2
        refine ⟨flip y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [hflip_dot, h0, zero_add]
        · funext i
          simp only [flip, Pi.add_apply]
          have h2 : ∀ a : ZMod 2, a + a = 0 := fun a => by
            rcases zmod2_eq_zero_or_one a with rfl | rfl
            · simp
            · exact ZMod.val_injective 2 rfl
          rw [add_assoc, h2, add_zero])
  have hdisj : Disjoint S1 S0 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    rw [h1] at h0
    exact one_ne_zero h0
  have hunion : S1 ∪ S0 = Finset.univ := by
    ext x
    simp only [S1, S0, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases zmod2_eq_zero_or_one (∑ i : Fin r, ℓ i * x i) with h0 | h1
    · exact Or.inr h0
    · exact Or.inl h1
  have htot : S1.card + S0.card = 2 ^ r := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  have h2pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  change S1.card = 2 ^ (r - 1)
  omega

/-- **Theorem 2(4) (`thm:fourier`) (Hyperplane-Fourier criterion for `C_2^r`)**:
If `U : Fin N → C_2^r` has pairwise distinct terms and `N ≥ 2^{r-1} + t + 1`, then
`c_E = (-1)^{|E| + 1}` is an integral `I_t`-identity for `U`. -/
noncomputable def hyperplaneFourierIdentity {r N t : ℕ} (U : Fin N → (Fin r → ZMod 2))
    (hinj : Function.Injective U) (hN : 2 ^ (r - 1) + t + 1 ≤ N) :
    IncidenceIdentity ℤ U t := by
  classical
  let w : Fin N → ZMod 2 := fun _ => 1
  have hdist : ∀ c ∈ binaryCode U, t + 1 ≤ hammingDist w c := by
    intro c hc
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases hℓ : ℓ = 0
    · subst hℓ
      have hhd : hammingDist w (fun j : Fin N => ∑ i : Fin r, (0 : Fin r → ZMod 2) i * U j i) = N := by
        unfold hammingDist
        simp [w]
      rw [hhd]
      calc t + 1 ≤ 2 ^ (r - 1) + (t + 1) := Nat.le_add_left _ _
        _ = 2 ^ (r - 1) + t + 1 := by ring
        _ ≤ N := hN
    · let ones := Finset.univ.filter (fun j : Fin N => ∑ i : Fin r, ℓ i * U j i = 1)
      have hones_le : ones.card ≤ 2 ^ (r - 1) := by
        rw [← card_affine_hyperplane_elemTwo ℓ hℓ]
        refine Finset.card_le_card_of_injOn U (fun j hj => ?_) (fun a _ b _ hab => hinj hab)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
      have hhd_eq : hammingDist w (fun j : Fin N => ∑ i : Fin r, ℓ i * U j i) + ones.card = N := by
        unfold hammingDist
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin N => w j ≠ ∑ i : Fin r, ℓ i * U j i)) ones := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          exact (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2.symm
        have hunion :
            (Finset.univ.filter (fun j : Fin N => w j ≠ ∑ i : Fin r, ℓ i * U j i)) ∪ ones =
              Finset.univ := by
          ext j
          simp only [ones, w, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h : ∑ i : Fin r, ℓ i * U j i = 1
          · exact Or.inr h
          · exact Or.inl (Ne.symm h)
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      omega
  let base := binaryCoveringRadiusIdentity U w hdist
  have hcoeff : ∀ E : Finset (Fin N), base.coeff E = (-1 : ℤ) ^ (E.card + 1) := by
    intro E
    change (-1 : ℤ) ^ (1 + ∑ j ∈ E, (1 : ZMod 2).val) = (-1 : ℤ) ^ (E.card + 1)
    have h1 : (1 : ZMod 2).val = 1 := rfl
    simp_rw [h1]
    simp [add_comm]
  exact
    { coeff := fun E => (-1 : ℤ) ^ (E.card + 1)
      sum_eq_one := by simp_rw [← hcoeff]; exact base.sum_eq_one
      moment_eq_zero := fun J h1 h2 => by simp_rw [← hcoeff]; exact base.moment_eq_zero J h1 h2 }

end BinaryCoveringRadius

end TheoremFourier

end DavenportIncidence
