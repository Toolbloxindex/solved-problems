module

public import Kanakubo.Adapted
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.Abel

/-!
# Monomial Realization Crystal, Tropicalization, and Lemma 3

This file formalizes Kanakubo (2026) §3 and §4.1 and `RESULT-3.md` Lemma 3:
- `LaurentMonomial I`: the set `Y` of finitely supported Laurent monomials in `Y_{s,i}` (`s ∈ ℤ, i ∈ I`),
  with submonoid `InPosLayers` (`Y'`, `s ≥ 0`) and tropicalization homomorphism `trop : Y → Form I`;
- `dualRootFactor`: the Langlands-dual root factor `A^L_{s,k}` (Kanakubo eq. (19)) whose
  tropicalization equals `betaDouble A ι hι (t, k)`;
- Crystal data `prefixSum`, `totalSum`, `suffixSum`, `phi`, `eps`, `nf`, `ne`, `fTilde`, `eTilde`;
- Complete proofs of Kanakubo Lemma 3.2(1), (2), (3) and crystal reciprocity `fTilde_eTilde`;
- `MonomialComp A ι hι s k` (`M_{s,k,ι}`): the lowering component of `Y_{s,k}`;
- `lemma3_orbit_eq`: full proof of Lemma 3 of `RESULT-3.md` identifying any signed-closed set `W`
  containing `x_b` with nonnegative layer-`s` coefficients and nonnegative root-factor expansions
  with `U(b) = U^+(b) = Trop(M_{s,k,ι})`.
-/

@[expose] public section

namespace Kanakubo

open Finset

section MonomialCrystal

section BasicMonomial

variable {I : Type*}

/-- The abelian group `Y` of Laurent monomials `∏ Y_{s,i}^{ζ_{s,i}}` (Kanakubo eq. (18)),
stored by its finitely supported exponent vector `exp : (ℤ × I) →₀ ℤ`. -/
@[ext]
structure LaurentMonomial (I : Type*) where
  exp : (ℤ × I) →₀ ℤ

noncomputable instance : One (LaurentMonomial I) := ⟨⟨0⟩⟩
noncomputable instance : Mul (LaurentMonomial I) := ⟨fun X Y => ⟨X.exp + Y.exp⟩⟩
noncomputable instance : Inv (LaurentMonomial I) := ⟨fun X => ⟨-X.exp⟩⟩

@[simp] lemma one_exp : (1 : LaurentMonomial I).exp = 0 := rfl
@[simp] lemma mul_exp (X Y : LaurentMonomial I) : (X * Y).exp = X.exp + Y.exp := rfl
@[simp] lemma inv_exp (X : LaurentMonomial I) : X⁻¹.exp = -X.exp := rfl

lemma inv_mul_cancel_mon (X : LaurentMonomial I) : X⁻¹ * X = 1 := by
  ext p
  simp

lemma mul_assoc_mon (X Y Z : LaurentMonomial I) : (X * Y) * Z = X * (Y * Z) := by
  ext p
  simp [add_assoc]

/-- Generator variable `Y_{s,i}` (`s ∈ ℤ, i ∈ I`). -/
noncomputable def YVar (s : ℤ) (i : I) : LaurentMonomial I :=
  ⟨Finsupp.single (s, i) 1⟩

@[simp]
lemma YVar_exp [DecidableEq I] (s : ℤ) (i : I) (p : ℤ × I) :
    (YVar s i).exp p = if (s, i) = p then 1 else 0 := by
  simp [YVar, Finsupp.single_apply]

/-- Membership in `Y'`: exponents vanish on negative layers (`s < 0`, matching `s ≥ 1` in 1-based). -/
def InPosLayers (X : LaurentMonomial I) : Prop :=
  ∀ s : ℤ, s < 0 → ∀ i : I, X.exp (s, i) = 0

lemma natPair_injective : Function.Injective (fun u : ℕ × I => ((u.1 : ℤ), u.2)) := by
  intro a b h
  exact Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2

/-- Tropicalization map `Trop : Y → H = Form I` sending `Y_{t,i} ↦ x_{t,i}` and products to sums. -/
noncomputable def trop (X : LaurentMonomial I) : Form I :=
  Finsupp.comapDomain (fun u : ℕ × I => ((u.1 : ℤ), u.2)) X.exp
    (natPair_injective.injOn)

@[simp]
lemma trop_apply (X : LaurentMonomial I) (u : ℕ × I) :
    trop X u = X.exp ((u.1 : ℤ), u.2) :=
  Finsupp.comapDomain_apply _ _ _ u

lemma trop_mul (X Y : LaurentMonomial I) : trop (X * Y) = trop X + trop Y := by
  ext u
  simp

lemma trop_inv (X : LaurentMonomial I) : trop X⁻¹ = -trop X := by
  ext u
  simp

lemma trop_YVar [DecidableEq I] (t : ℕ) (i : I) : trop (YVar (t : ℤ) i) = xCoord (t, i) := by
  ext u
  rw [trop_apply, YVar_exp, xCoord_apply]
  by_cases h : (t, i) = u
  · subst h; simp
  · have h' : ((t : ℤ), i) ≠ ((u.1 : ℤ), u.2) := fun heq => h (natPair_injective heq)
    simp [h, h']

/-- Lifting a linear form `φ ∈ H` to a monomial in `Y'` (inverse of `trop` on `Y'`). -/
noncomputable def ofForm (φ : Form I) : LaurentMonomial I :=
  ⟨Finsupp.mapDomain (fun u : ℕ × I => ((u.1 : ℤ), u.2)) φ⟩

lemma ofForm_exp_nat (φ : Form I) (t : ℕ) (i : I) :
    (ofForm φ).exp ((t : ℤ), i) = φ (t, i) :=
  Finsupp.mapDomain_apply_of_injective natPair_injective φ (t, i)

lemma ofForm_inPosLayers (φ : Form I) : InPosLayers (ofForm φ) := by
  intro s hs i
  unfold ofForm
  dsimp only
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨⟨t, j⟩, heq⟩
  have h1 : (t : ℤ) = s := (Prod.mk.inj heq).1
  omega

@[simp]
lemma trop_ofForm (φ : Form I) : trop (ofForm φ) = φ := by
  ext ⟨t, i⟩
  rw [trop_apply, ofForm_exp_nat]

lemma ofForm_trop {X : LaurentMonomial I} (hX : InPosLayers X) : ofForm (trop X) = X := by
  ext ⟨s, i⟩
  by_cases hs : 0 ≤ s
  · lift s to ℕ using hs
    rw [ofForm_exp_nat, trop_apply]
  · have hlt : s < 0 := lt_of_not_ge hs
    rw [ofForm_inPosLayers (trop X) s hlt i, hX s hlt i]

lemma trop_injOn : Set.InjOn (trop (I := I)) {X | InPosLayers X} := by
  intro X hX Y hY hEq
  rw [← ofForm_trop hX, ← ofForm_trop hY, hEq]

end BasicMonomial

section DualFactors

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Langlands dual monomial root factor `A^L_{s,k}` (Kanakubo eq. (19) for `g^L` with `A^L = Aᵀ`). -/
noncomputable def dualRootFactor (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (s : ℤ) (k : I) : LaurentMonomial I :=
  ⟨Finsupp.single (s, k) 1 + Finsupp.single (s + 1, k) 1 +
    ∑ j : I, if A.transpose.entry j k < 0 then
      A.transpose.entry j k • Finsupp.single (s + (offset ι hι j k : ℤ), j) 1
    else 0⟩

lemma dualRootFactor_exp (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (s : ℤ) (k : I) (p : ℤ × I) :
    (dualRootFactor A ι hι s k).exp p =
      (if (s, k) = p then 1 else 0) +
      (if (s + 1, k) = p then 1 else 0) +
      (if A.entry k p.2 < 0 ∧ s + (offset ι hι p.2 k : ℤ) = p.1 then A.entry k p.2 else 0) := by
  unfold dualRootFactor
  simp only [Finsupp.add_apply, Finsupp.single_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  congr 1
  have hterm : ∀ j : I,
      (if A.transpose.entry j k < 0 then
        A.transpose.entry j k • Finsupp.single (s + (offset ι hι j k : ℤ), j) (1 : ℤ)
      else 0) p =
      if j = p.2 then
        (if A.entry k p.2 < 0 ∧ s + (offset ι hι p.2 k : ℤ) = p.1 then A.entry k p.2 else 0)
      else 0 := by
    intro j
    by_cases hj : j = p.2
    · subst hj
      by_cases hneg : A.entry k p.2 < 0
      · have hneg' : A.transpose.entry p.2 k < 0 := hneg
        rw [ite_eq_left hneg', ite_eq_left rfl]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
          GCM.transpose_entry]
        by_cases hp : s + (offset ι hι p.2 k : ℤ) = p.1
        · simp [hneg, hp]
        · have hpair : (s + (offset ι hι p.2 k : ℤ), p.2) ≠ p :=
            fun h => hp (congrArg Prod.fst h)
          simp [hp, hpair]
      · have hneg' : ¬ A.transpose.entry p.2 k < 0 := hneg
        rw [ite_eq_right hneg', ite_eq_left rfl]
        simp [hneg]
    · have hpair : (s + (offset ι hι j k : ℤ), j) ≠ p := fun h => hj (congrArg Prod.snd h)
      by_cases hneg : A.transpose.entry j k < 0
      · rw [ite_eq_left hneg, ite_eq_right hj]
        simp [hpair]
      · rw [ite_eq_right hneg, ite_eq_right hj]
        simp
  simp_rw [hterm]
  simp

lemma dualRootFactor_exp_same_color (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (s r : ℤ) (k : I) :
    (dualRootFactor A ι hι s k).exp (r, k) =
      (if s = r then 1 else 0) + (if s + 1 = r then 1 else 0) := by
  rw [dualRootFactor_exp]
  have hdiag : ¬ A.entry k k < 0 := by rw [A.diag]; omega
  simp [hdiag]

lemma dualRootFactor_support_ge (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    {s r : ℤ} {k j : I} (h : (dualRootFactor A ι hι s k).exp (r, j) ≠ 0) :
    s ≤ r := by
  rw [dualRootFactor_exp] at h
  by_contra hlt
  have h1 : (s, k) ≠ (r, j) := fun heq => hlt (by have := (Prod.mk.inj heq).1; omega)
  have h2 : (s + 1, k) ≠ (r, j) := fun heq => hlt (by have := (Prod.mk.inj heq).1; omega)
  have h3 : ¬ (A.entry k j < 0 ∧ s + (offset ι hι j k : ℤ) = r) := by
    rintro ⟨_, heq⟩; omega
  simp [h1, h2, h3] at h

/-- Tropicalization of the Langlands dual root factor `A^L_{t,k}` is `β^A_{t,k}`. -/
lemma trop_dualRootFactor (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (t : ℕ) (k : I) :
    trop (dualRootFactor A ι hι (t : ℤ) k) = betaDouble A ι hι (t, k) := by
  ext ⟨r, j⟩
  rw [trop_apply, dualRootFactor_exp, betaDouble_apply]
  have h1 : ((t : ℤ), k) = ((r : ℤ), j) ↔ (t, k) = (r, j) := by
    constructor
    · intro h; exact Prod.ext (Int.ofNat.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl
  have h2 : ((t : ℤ) + 1, k) = ((r : ℤ), j) ↔ (t + 1, k) = (r, j) := by
    constructor
    · intro h
      have hf : (t : ℤ) + 1 = (r : ℤ) := (Prod.mk.inj h).1
      exact Prod.ext (by omega) (Prod.mk.inj h).2
    · intro h
      have hf : t + 1 = r := (Prod.mk.inj h).1
      have hs : k = j := (Prod.mk.inj h).2
      exact Prod.ext (by omega) hs
  have h3 : (t : ℤ) + (offset ι hι j k : ℤ) = (r : ℤ) ↔ t + offset ι hι j k = r := by
    omega
  simp only [h1, h2, h3]

end DualFactors

section CrystalOperators

section PrefixSums

variable {I : Type*}

/-- Strictly lower bound below every support layer of `X`. -/
def loLayer (X : LaurentMonomial I) : ℤ :=
  (insert (0 : ℤ) (X.exp.support.image Prod.fst)).min' (Finset.insert_nonempty _ _) - 1

/-- Upper bound above or equal to every support layer of `X`. -/
def hiLayer (X : LaurentMonomial I) : ℤ :=
  (insert (0 : ℤ) (X.exp.support.image Prod.fst)).max' (Finset.insert_nonempty _ _)

lemma loLayer_lt_mem {X : LaurentMonomial I} {p : ℤ × I} (hp : p ∈ X.exp.support) :
    loLayer X < p.1 := by
  have hmem : p.1 ∈ insert (0 : ℤ) (X.exp.support.image Prod.fst) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hp)
  have hle := Finset.min'_le _ _ hmem
  unfold loLayer
  omega

lemma mem_le_hiLayer {X : LaurentMonomial I} {p : ℤ × I} (hp : p ∈ X.exp.support) :
    p.1 ≤ hiLayer X := by
  have hmem : p.1 ∈ insert (0 : ℤ) (X.exp.support.image Prod.fst) :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem Prod.fst hp)
  exact Finset.le_max' _ _ hmem

lemma loLayer_lt_hiLayer (X : LaurentMonomial I) : loLayer X < hiLayer X := by
  have h0 : (0 : ℤ) ∈ insert (0 : ℤ) (X.exp.support.image Prod.fst) := Finset.mem_insert_self _ _
  have h1 := Finset.min'_le _ _ h0
  have h2 := Finset.le_max' _ _ h0
  unfold loLayer hiLayer
  exact lt_of_lt_of_le (sub_lt_self _ Int.zero_lt_one) (le_trans h1 h2)

variable [DecidableEq I]

/-- Prefix sum `∑_{k ≤ r} ζ_{k, i}` of exponents of color `i` up to layer `r`. -/
def prefixSum (X : LaurentMonomial I) (i : I) (r : ℤ) : ℤ :=
  ∑ p ∈ X.exp.support.filter (fun p => p.2 = i ∧ p.1 ≤ r), X.exp p

/-- Suffix sum `∑_{k > r} ζ_{k, i}` of exponents of color `i` strictly above layer `r`. -/
def suffixSum (X : LaurentMonomial I) (i : I) (r : ℤ) : ℤ :=
  ∑ p ∈ X.exp.support.filter (fun p => p.2 = i ∧ r < p.1), X.exp p

/-- Total color-`i` weight `∑_k ζ_{k, i}`. -/
def totalSum (X : LaurentMonomial I) (i : I) : ℤ :=
  ∑ p ∈ X.exp.support.filter (fun p => p.2 = i), X.exp p

lemma prefixSum_add_suffixSum (X : LaurentMonomial I) (i : I) (r : ℤ) :
    prefixSum X i r + suffixSum X i r = totalSum X i := by
  unfold prefixSum suffixSum totalSum
  have hdisj : Disjoint
      (X.exp.support.filter (fun p => p.2 = i ∧ p.1 ≤ r))
      (X.exp.support.filter (fun p => p.2 = i ∧ r < p.1)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  rw [← Finset.sum_union hdisj]
  congr 1
  ext p
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hp, hi, _⟩ | ⟨hp, hi, _⟩) <;> exact ⟨hp, hi⟩
  · rintro ⟨hp, hi⟩
    by_cases hle : p.1 ≤ r
    · exact Or.inl ⟨hp, hi, hle⟩
    · exact Or.inr ⟨hp, hi, lt_of_not_ge hle⟩

lemma prefixSum_succ (X : LaurentMonomial I) (i : I) (r : ℤ) :
    prefixSum X i (r + 1) = prefixSum X i r + X.exp (r + 1, i) := by
  unfold prefixSum
  by_cases hmem : (r + 1, i) ∈ X.exp.support
  · have hnot : (r + 1, i) ∉ X.exp.support.filter (fun p => p.2 = i ∧ p.1 ≤ r) := by
      simp
    have hset : X.exp.support.filter (fun p => p.2 = i ∧ p.1 ≤ r + 1) =
        insert (r + 1, i) (X.exp.support.filter (fun p => p.2 = i ∧ p.1 ≤ r)) := by
      ext ⟨s, j⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq]
      constructor
      · rintro ⟨hs, rfl, hle⟩
        by_cases heq : s = r + 1
        · exact Or.inl ⟨heq, rfl⟩
        · exact Or.inr ⟨hs, rfl, by omega⟩
      · rintro (⟨rfl, rfl⟩ | ⟨hs, rfl, hle⟩)
        · exact ⟨hmem, rfl, le_refl _⟩
        · exact ⟨hs, rfl, by omega⟩
    rw [hset, Finset.sum_insert hnot, add_comm]
  · have hzero : X.exp (r + 1, i) = 0 := Finsupp.notMem_support_iff.mp hmem
    rw [hzero, add_zero]
    congr 1
    ext ⟨s, j⟩
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hs, rfl, hle⟩
      refine ⟨hs, rfl, ?_⟩
      by_contra hgt
      have : s = r + 1 := by omega
      subst this
      exact hmem hs
    · rintro ⟨hs, rfl, hle⟩
      exact ⟨hs, rfl, by omega⟩

lemma prefixSum_sub_prev (X : LaurentMonomial I) (i : I) (r : ℤ) :
    prefixSum X i r - prefixSum X i (r - 1) = X.exp (r, i) := by
  have h := prefixSum_succ X i (r - 1)
  have hr : r - 1 + 1 = r := by ring
  rw [hr] at h
  omega

lemma prefixSum_eq_zero_of_le_loLayer (X : LaurentMonomial I) (i : I) {r : ℤ}
    (hr : r ≤ loLayer X) : prefixSum X i r = 0 := by
  unfold prefixSum
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_filter] at hp
  have := loLayer_lt_mem hp.1
  omega

lemma prefixSum_eq_totalSum_of_hiLayer_le (X : LaurentMonomial I) (i : I) {r : ℤ}
    (hr : hiLayer X ≤ r) : prefixSum X i r = totalSum X i := by
  unfold prefixSum totalSum
  congr 1
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hp, hi, _⟩; exact ⟨hp, hi⟩
  · rintro ⟨hp, hi⟩; exact ⟨hp, hi, le_trans (mem_le_hiLayer hp) hr⟩

lemma suffixSum_eq_zero_of_hiLayer_le (X : LaurentMonomial I) (i : I) {r : ℤ}
    (hr : hiLayer X ≤ r) : suffixSum X i r = 0 := by
  have h1 := prefixSum_add_suffixSum X i r
  rw [prefixSum_eq_totalSum_of_hiLayer_le X i hr] at h1
  omega

omit [DecidableEq I] in
lemma icc_lo_hi_nonempty (X : LaurentMonomial I) :
    (Finset.Icc (loLayer X) (hiLayer X)).Nonempty :=
  ⟨loLayer X, Finset.left_mem_Icc.mpr (le_of_lt (loLayer_lt_hiLayer X))⟩

/-- `φ_i(X) = max_{r ∈ ℤ} ∑_{k ≤ r} ζ_{k, i}` (Kanakubo §3). -/
def phi (X : LaurentMonomial I) (i : I) : ℤ :=
  (Finset.Icc (loLayer X) (hiLayer X)).sup' (icc_lo_hi_nonempty X) (fun r => prefixSum X i r)

/-- `ε_i(X) = φ_i(X) - ∑_k ζ_{k, i} = max_{r ∈ ℤ} (- ∑_{k > r} ζ_{k, i})` (Kanakubo §3). -/
def eps (X : LaurentMonomial I) (i : I) : ℤ :=
  phi X i - totalSum X i

lemma prefixSum_le_phi (X : LaurentMonomial I) (i : I) (r : ℤ) :
    prefixSum X i r ≤ phi X i := by
  unfold phi
  by_cases h1 : r < loLayer X
  · rw [prefixSum_eq_zero_of_le_loLayer X i (le_of_lt h1),
      ← prefixSum_eq_zero_of_le_loLayer X i (le_refl (loLayer X))]
    exact Finset.le_sup' (fun s => prefixSum X i s)
      (Finset.left_mem_Icc.mpr (le_of_lt (loLayer_lt_hiLayer X)))
  · by_cases h2 : hiLayer X < r
    · rw [prefixSum_eq_totalSum_of_hiLayer_le X i (le_of_lt h2),
        ← prefixSum_eq_totalSum_of_hiLayer_le X i (le_refl (hiLayer X))]
      exact Finset.le_sup' (fun s => prefixSum X i s)
        (Finset.right_mem_Icc.mpr (le_of_lt (loLayer_lt_hiLayer X)))
    · exact Finset.le_sup' (fun s => prefixSum X i s)
        (Finset.mem_Icc.mpr ⟨le_of_not_gt h1, le_of_not_gt h2⟩)

lemma exists_prefixSum_eq_phi (X : LaurentMonomial I) (i : I) :
    ∃ r ∈ Finset.Icc (loLayer X) (hiLayer X), prefixSum X i r = phi X i := by
  unfold phi
  rcases Finset.exists_mem_eq_sup' (icc_lo_hi_nonempty X) (fun r => prefixSum X i r) with
    ⟨r, hr, heq⟩
  exact ⟨r, hr, heq.symm⟩

lemma zero_le_phi (X : LaurentMonomial I) (i : I) : 0 ≤ phi X i := by
  rw [← prefixSum_eq_zero_of_le_loLayer X i (le_refl (loLayer X))]
  exact prefixSum_le_phi X i (loLayer X)

lemma totalSum_le_phi (X : LaurentMonomial I) (i : I) : totalSum X i ≤ phi X i := by
  rw [← prefixSum_eq_totalSum_of_hiLayer_le X i (le_refl (hiLayer X))]
  exact prefixSum_le_phi X i (hiLayer X)

lemma zero_le_eps (X : LaurentMonomial I) (i : I) : 0 ≤ eps X i := by
  unfold eps
  linarith [totalSum_le_phi X i]

lemma neg_suffixSum_le_eps (X : LaurentMonomial I) (i : I) (r : ℤ) :
    -suffixSum X i r ≤ eps X i := by
  unfold eps
  have h1 := prefixSum_add_suffixSum X i r
  have h2 := prefixSum_le_phi X i r
  omega

/-- Finite nonempty set of maximizers in `[loLayer X, hiLayer X]`. -/
def maxSet (X : LaurentMonomial I) (i : I) : Finset ℤ :=
  (Finset.Icc (loLayer X) (hiLayer X)).filter (fun r => prefixSum X i r = phi X i)

lemma maxSet_nonempty (X : LaurentMonomial I) (i : I) : (maxSet X i).Nonempty := by
  rcases Finset.exists_mem_eq_sup' (icc_lo_hi_nonempty X) (fun r => prefixSum X i r) with
    ⟨r, hr, heq⟩
  exact ⟨r, Finset.mem_filter.mpr ⟨hr, heq.symm⟩⟩

/-- `n_{f_i}(X) = min { r ∈ ℤ | ∑_{k ≤ r} ζ_{k, i} = φ_i(X) }` (for `φ_i(X) > 0`). -/
def nf (X : LaurentMonomial I) (i : I) : ℤ :=
  (maxSet X i).min' (maxSet_nonempty X i)

/-- `n_{e_i}(X) = max { r ∈ ℤ | ∑_{k ≤ r} ζ_{k, i} = φ_i(X) }` (for `ε_i(X) > 0`). -/
def ne (X : LaurentMonomial I) (i : I) : ℤ :=
  (maxSet X i).max' (maxSet_nonempty X i)

lemma prefixSum_nf (X : LaurentMonomial I) (i : I) : prefixSum X i (nf X i) = phi X i :=
  (Finset.mem_filter.mp (Finset.min'_mem (maxSet X i) (maxSet_nonempty X i))).2

lemma prefixSum_ne (X : LaurentMonomial I) (i : I) : prefixSum X i (ne X i) = phi X i :=
  (Finset.mem_filter.mp (Finset.max'_mem (maxSet X i) (maxSet_nonempty X i))).2

lemma prefixSum_lt_phi_of_lt_nf {X : LaurentMonomial I} {i : I} (hphi : 0 < phi X i)
    {r : ℤ} (hr : r < nf X i) : prefixSum X i r < phi X i := by
  have hle := prefixSum_le_phi X i r
  by_contra hnot
  have heq : prefixSum X i r = phi X i := by omega
  have hgt_lo : loLayer X < r := by
    by_contra hle_lo
    rw [prefixSum_eq_zero_of_le_loLayer X i (le_of_not_gt hle_lo)] at heq
    omega
  have hnf_le_hi : nf X i ≤ hiLayer X :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ (maxSet_nonempty X i))).1).2
  have hmem : r ∈ maxSet X i :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_of_lt hgt_lo, le_of_lt (lt_of_lt_of_le hr hnf_le_hi)⟩, heq⟩
  have hmin : nf X i ≤ r := Finset.min'_le _ _ hmem
  omega

lemma prefixSum_lt_phi_of_gt_ne {X : LaurentMonomial I} {i : I} (heps : 0 < eps X i)
    {r : ℤ} (hr : ne X i < r) : prefixSum X i r < phi X i := by
  have hle := prefixSum_le_phi X i r
  by_contra hnot
  have heq : prefixSum X i r = phi X i := by omega
  have hlt_hi : r < hiLayer X := by
    by_contra hge_hi
    rw [prefixSum_eq_totalSum_of_hiLayer_le X i (le_of_not_gt hge_hi)] at heq
    unfold eps at heps
    omega
  have hlo_le_ne : loLayer X ≤ ne X i :=
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.max'_mem _ (maxSet_nonempty X i))).1).1
  have hmem : r ∈ maxSet X i :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_of_lt (lt_of_le_of_lt hlo_le_ne hr), le_of_lt hlt_hi⟩, heq⟩
  have hmax : r ≤ ne X i := Finset.le_max' _ _ hmem
  omega

/-- **Kanakubo Lemma 3.2(1)**: when `φ_i(X) > 0`, the exponent at `(nf X i, i)` is strictly positive. -/
lemma kanakubo_lemma_3_2_1 {X : LaurentMonomial I} {i : I} (hphi : 0 < phi X i) :
    0 < X.exp (nf X i, i) := by
  rw [← prefixSum_sub_prev, prefixSum_nf]
  have hlt := prefixSum_lt_phi_of_lt_nf hphi (r := nf X i - 1) (by omega)
  omega

/-- **Kanakubo Lemma 3.2(2)**: when `ε_i(X) > 0`, the exponent at `(ne X i + 1, i)` is strictly negative. -/
lemma kanakubo_lemma_3_2_2 {X : LaurentMonomial I} {i : I} (heps : 0 < eps X i) :
    X.exp (ne X i + 1, i) < 0 := by
  have h := prefixSum_succ X i (ne X i)
  rw [prefixSum_ne] at h
  have hlt := prefixSum_lt_phi_of_gt_ne heps (r := ne X i + 1) (by omega)
  omega

/-- **Kanakubo Lemma 3.2(3)**: if `ζ_{s, j} < 0` and `ζ_{s', j} = 0` for all `s' > s`,
then `ε_j(X) > 0`. -/
lemma kanakubo_lemma_3_2_3 {X : LaurentMonomial I} {j : I} {s : ℤ}
    (hneg : X.exp (s, j) < 0) (hzero : ∀ s' : ℤ, s < s' → X.exp (s', j) = 0) :
    0 < eps X j := by
  have hsuff : suffixSum X j (s - 1) = X.exp (s, j) := by
    unfold suffixSum
    have hmem : (s, j) ∈ X.exp.support := Finsupp.mem_support_iff.mpr (ne_of_lt hneg)
    have hset : X.exp.support.filter (fun p => p.2 = j ∧ s - 1 < p.1) = {(s, j)} := by
      ext ⟨r, i⟩
      simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hr, rfl, hgt⟩
        refine ⟨?_, rfl⟩
        by_contra hne
        have hlt : s < r := by omega
        exact (Finsupp.mem_support_iff.mp hr) (hzero r hlt)
      · rintro ⟨rfl, rfl⟩
        exact ⟨hmem, rfl, by omega⟩
    rw [hset, Finset.sum_singleton]
  have hle := neg_suffixSum_le_eps X j (s - 1)
  rw [hsuff] at hle
  omega

end PrefixSums

section FintypeCrystal

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Canonical lowering operator `f̃_i` on `Y` for the Langlands dual `g^L`. -/
noncomputable def fTilde (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (i : I) (X : LaurentMonomial I) : Option (LaurentMonomial I) :=
  if 0 < phi X i then some ((dualRootFactor A ι hι (nf X i) i)⁻¹ * X) else none

/-- Canonical raising operator `ẽ_i` on `Y` for the Langlands dual `g^L`. -/
noncomputable def eTilde (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (i : I) (X : LaurentMonomial I) : Option (LaurentMonomial I) :=
  if 0 < eps X i then some (dualRootFactor A ι hι (ne X i) i * X) else none

/-- Prefix sums after multiplying by `A^L_{m, i}`: shift by `+1` at `m` and `+2` for `r ≥ m + 1`. -/
lemma prefixSum_mul_dualRootFactor (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (m r : ℤ) (i : I) (X : LaurentMonomial I) :
    prefixSum (dualRootFactor A ι hι m i * X) i r =
      prefixSum X i r + (if m ≤ r then 1 else 0) + (if m + 1 ≤ r then 1 else 0) := by
  let S : Finset (ℤ × I) :=
    ((dualRootFactor A ι hι m i * X).exp.support ∪ X.exp.support ∪ {(m, i), (m + 1, i)}).filter
      (fun p => p.2 = i ∧ p.1 ≤ r)
  have h1 : prefixSum (dualRootFactor A ι hι m i * X) i r =
      ∑ p ∈ S, (dualRootFactor A ι hι m i * X).exp p := by
    unfold prefixSum
    apply Finset.sum_subset
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hp.1), hp.2⟩
    · intro p hp hpnot
      by_contra hne
      apply hpnot
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finsupp.mem_support_iff.mpr hne, hp.2⟩
  have h2 : prefixSum X i r = ∑ p ∈ S, X.exp p := by
    unfold prefixSum
    apply Finset.sum_subset
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ hp.1), hp.2⟩
    · intro p hp hpnot
      by_contra hne
      apply hpnot
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finsupp.mem_support_iff.mpr hne, hp.2⟩
  rw [h1, h2]
  simp only [mul_exp, Finsupp.add_apply]
  rw [Finset.sum_add_distrib, add_comm]
  rw [add_assoc]
  congr 1
  have hsum : (∑ p ∈ S, (dualRootFactor A ι hι m i).exp p) =
      ∑ p ∈ S, ((if (m, i) = p then (1 : ℤ) else 0) + (if (m + 1, i) = p then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro ⟨s, j⟩ hp
    have hj : j = i := (Finset.mem_filter.mp hp).2.1
    subst hj
    rw [dualRootFactor_exp_same_color]
    simp
  rw [hsum, Finset.sum_add_distrib]
  have hm_mem : (m, i) ∈ S ↔ m ≤ r := by
    simp [S]
  have hm1_mem : (m + 1, i) ∈ S ↔ m + 1 ≤ r := by
    simp [S]
  simp only [Finset.sum_ite_eq, hm_mem, hm1_mem]

/-- Crystal reciprocity `f̃_i(ẽ_i X) = X` whenever `ε_i(X) > 0`. -/
lemma fTilde_eTilde (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (i : I) {X : LaurentMonomial I} (heps : 0 < eps X i) :
    fTilde A ι hι i (dualRootFactor A ι hι (ne X i) i * X) = some X := by
  let m := ne X i
  let X' := dualRootFactor A ι hι m i * X
  have hval : ∀ r : ℤ,
      prefixSum X' i r = prefixSum X i r + (if m ≤ r then 1 else 0) + (if m + 1 ≤ r then 1 else 0) :=
    fun r => prefixSum_mul_dualRootFactor A ι hι m r i X
  have hXm : prefixSum X' i m = phi X i + 1 := by
    rw [hval m]
    have hnot : ¬ m + 1 ≤ m := by omega
    simp [m, prefixSum_ne, hnot]
  have hle_all : ∀ r : ℤ, prefixSum X' i r ≤ phi X i + 1 := by
    intro r
    rw [hval r]
    by_cases h1 : r < m
    · have ha : ¬ m ≤ r := by omega
      have hb : ¬ m + 1 ≤ r := by omega
      simp only [ha, hb, ↓reduceIte, add_zero]
      linarith [prefixSum_le_phi X i r]
    · by_cases h2 : r = m
      · subst h2
        have hb : ¬ m + 1 ≤ m := by omega
        simp only [le_refl, ↓reduceIte, hb, add_zero]
        rw [prefixSum_ne]
      · have hgt : m < r := by omega
        have ha : m ≤ r := le_of_lt hgt
        have hb : m + 1 ≤ r := by omega
        simp only [ha, hb, ↓reduceIte]
        have hlt := prefixSum_lt_phi_of_gt_ne heps hgt
        omega
  have hphi' : phi X' i = phi X i + 1 := by
    apply le_antisymm
    · rcases exists_prefixSum_eq_phi X' i with ⟨r, _, hr⟩
      rw [← hr]
      exact hle_all r
    · rw [← hXm]
      exact prefixSum_le_phi X' i m
  have hphi'_pos : 0 < phi X' i := by
    rw [hphi']
    linarith [zero_le_phi X i]
  have hnf' : nf X' i = m := by
    apply le_antisymm
    · by_contra hgt
      have hlt : m < nf X' i := lt_of_not_ge hgt
      have hstrict := prefixSum_lt_phi_of_lt_nf hphi'_pos hlt
      rw [hXm, hphi'] at hstrict
      omega
    · by_contra hlt
      have hlt' : nf X' i < m := lt_of_not_ge hlt
      have ha : ¬ m ≤ nf X' i := by omega
      have hb : ¬ m + 1 ≤ nf X' i := by omega
      have h1 := prefixSum_nf X' i
      rw [hval (nf X' i), hphi'] at h1
      simp only [ha, hb, ↓reduceIte, add_zero] at h1
      linarith [prefixSum_le_phi X i (nf X' i)]
  unfold fTilde
  rw [ite_eq_left hphi'_pos, hnf']
  congr 1
  change (dualRootFactor A ι hι m i)⁻¹ * (dualRootFactor A ι hι m i * X) = X
  rw [← mul_assoc_mon, inv_mul_cancel_mon]
  ext p
  simp

/-- The fundamental monomial crystal component `M_{s,k,ι}` (Kanakubo Theorem 3.1(ii)) for `g^L`. -/
inductive MonomialComp (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (s : ℕ) (k : I) :
    LaurentMonomial I → Prop
  | seed : MonomialComp A ι hι s k (YVar (s : ℤ) k)
  | step (i : I) {X X' : LaurentMonomial I} :
      MonomialComp A ι hι s k X → fTilde A ι hι i X = some X' →
      MonomialComp A ι hι s k X'

lemma monomialComp_support_ge (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (s : ℕ) (k : I)
    {X : LaurentMonomial I} (hX : MonomialComp A ι hι s k X) :
    ∀ r : ℤ, r < (s : ℤ) → ∀ j : I, X.exp (r, j) = 0 := by
  induction hX with
  | seed =>
    intro r hr j
    rw [YVar_exp]
    have hne : ((s : ℤ), k) ≠ (r, j) := fun h => by have := (Prod.mk.inj h).1; omega
    simp [hne]
  | @step i Y Y' _ hf ih =>
    unfold fTilde at hf
    split_ifs at hf with hphi
    · injection hf with hY'
      rw [← hY']
      have hpos := kanakubo_lemma_3_2_1 hphi
      have hnf_ge : (s : ℤ) ≤ nf Y i := by
        by_contra hlt
        have hzero := ih (nf Y i) (lt_of_not_ge hlt) i
        omega
      intro r hr j
      rw [mul_exp, inv_exp, Finsupp.add_apply, Finsupp.neg_apply, ih r hr j, add_zero]
      have hfac : (dualRootFactor A ι hι (nf Y i) i).exp (r, j) = 0 := by
        by_contra hne
        have := dualRootFactor_support_ge A ι hι hne
        omega
      simp [hfac]

lemma monomialComp_inPosLayers (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι) (s : ℕ) (k : I)
    {X : LaurentMonomial I} (hX : MonomialComp A ι hι s k X) : InPosLayers X :=
  fun r hr j => monomialComp_support_ge A ι hι s k hX r (by omega) j

lemma trop_monomialComp_subset_posOrbit (A : GCM I) (ι : ℕ → I) (hι : IsValidSeq ι)
    (s : ℕ) (k : I) :
    trop '' {X | MonomialComp A ι hι s k X} ⊆ {φ | PosOrbit A ι hι (s, k) φ} := by
  rintro φ ⟨X, hX, rfl⟩
  induction hX with
  | seed =>
    rw [trop_YVar]
    exact PosOrbit.seed
  | @step i Y Y' hY hf ih =>
    unfold fTilde at hf
    split_ifs at hf with hphi
    · injection hf with hY'
      rw [← hY']
      have hpos := kanakubo_lemma_3_2_1 hphi
      have hnf_ge : (s : ℤ) ≤ nf Y i := by
        by_contra hlt
        have := monomialComp_support_ge A ι hι s k hY (nf Y i) (lt_of_not_ge hlt) i
        omega
      have hnf_nonneg : 0 ≤ nf Y i := by omega
      lift (nf Y i) to ℕ using hnf_nonneg with m hm
      have hpos_trop : 0 < trop Y (m, i) := by
        rw [trop_apply]
        exact hpos
      have heq : trop ((dualRootFactor A ι hι (m : ℤ) i)⁻¹ * Y) =
          posAction A ι hι (m, i) (trop Y) := by
        rw [trop_mul, trop_inv, trop_dualRootFactor]
        unfold posAction
        rw [ite_eq_left hpos_trop]
        abel
      rw [heq]
      exact PosOrbit.step (m, i) ih

end FintypeCrystal

end CrystalOperators

section Lemma3

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Lemma 3 (`RESULT-3.md` §2)**:
Suppose a set `W` of forms contains `x_b` (`b = (s, k)`), is closed under signed unit actions,
and every element `f ∈ W` has nonnegative coefficients at layer `s` and an expansion
`f = x_b - ∑_{u.1 ≥ s} n_u β_u^A` (`n_u ∈ ℕ`, finitely supported).
Then `W = U(b) = U^+(b) = Trop(M_{s,k,ι})`. -/
theorem lemma3_orbit_eq {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι) (b : ℕ × I)
    (W : Set (Form I))
    (h_seed : xCoord b ∈ W)
    (h_closed : ∀ (u : ℕ × I) {φ : Form I}, φ ∈ W → unitAction A ι hA.valid u φ ∈ W)
    (h_layer : ∀ {φ : Form I}, φ ∈ W → ∀ j : I, 0 ≤ φ (b.1, j))
    (h_expand : ∀ {φ : Form I}, φ ∈ W →
      ∃ n : (ℕ × I) →₀ ℕ,
        (∀ u ∈ n.support, b.1 ≤ u.1) ∧
        φ = xCoord b - n.sum (fun u c => (c : ℤ) • betaDouble A ι hA.valid u)) :
    W = {φ | SignedOrbit A ι hA.valid b φ} ∧
    {φ | SignedOrbit A ι hA.valid b φ} = {φ | PosOrbit A ι hA.valid b φ} ∧
    {φ | PosOrbit A ι hA.valid b φ} = trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X} := by
  -- Step 1: SignedOrbit ⊆ W
  have hSigned_sub_W : {φ | SignedOrbit A ι hA.valid b φ} ⊆ W := by
    intro φ hφ
    induction hφ with
    | seed => exact h_seed
    | step u _ ih => exact h_closed u ih
  -- Step 2: W ⊆ trop '' MonomialComp by induction on the total count sum `N = ∑ n_u`
  have hW_sub_M : ∀ (N : ℕ) (φ : Form I), φ ∈ W →
      ∀ (n : (ℕ × I) →₀ ℕ),
        (∀ u ∈ n.support, b.1 ≤ u.1) →
        φ = xCoord b - n.sum (fun u c => (c : ℤ) • betaDouble A ι hA.valid u) →
        (n.sum fun _ c => c) = N →
        φ ∈ trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X} := by
    intro N
    induction N with
    | zero =>
      intro φ _ n _ hφ hN
      have hn0 : n = 0 := by
        ext u
        by_contra hne
        have hu : u ∈ n.support := Finsupp.mem_support_iff.mpr hne
        have hpos : 0 < n u := Nat.pos_of_ne_zero hne
        have hle : n u ≤ n.sum (fun _ c => c) :=
          Finset.single_le_sum (f := fun u => n u) (fun _ _ => Nat.zero_le _) hu
        omega
      rw [hn0] at hφ
      simp only [Finsupp.sum_zero_index, sub_zero] at hφ
      rw [hφ]
      exact ⟨YVar (b.1 : ℤ) b.2, MonomialComp.seed, trop_YVar b.1 b.2⟩
    | succ N ih =>
      intro φ hφW n hnsupp hφ hN
      have hne : n ≠ 0 := by
        rintro rfl
        simp at hN
      have hsupp_ne : n.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
      -- Pick u₀ = (t₀, j) ∈ n.support maximizing posOf (u₀.1 + 1, u₀.2)
      obtain ⟨u₀, hu₀, hmax⟩ :=
        Finset.exists_max_image n.support (fun u => posOf ι hA.valid (u.1 + 1) u.2) hsupp_ne
      rcases u₀ with ⟨t₀, j⟩
      have ht₀_ge : b.1 ≤ t₀ := hnsupp (t₀, j) hu₀
      -- Helper: for any l ≥ t₀ + 1, only u₀ can contribute at (l, j)
      have hcoeff_at : ∀ l : ℕ, t₀ + 1 ≤ l →
          φ (l, j) = if l = t₀ + 1 then -(n (t₀, j) : ℤ) else 0 := by
        intro l hl
        rw [hφ, Finsupp.sub_apply, xCoord_apply]
        have hxb : b ≠ (l, j) := fun heq => by
          have := congrArg Prod.fst heq; omega
        rw [ite_eq_right hxb, zero_sub]
        simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hleq : l = t₀ + 1
        · subst hleq
          rw [ite_eq_left rfl]
          have hother : ∀ u ∈ n.support, u ≠ (t₀, j) →
              (n u : ℤ) * betaDouble A ι hA.valid u (t₀ + 1, j) = 0 := by
            intro u hu hneu
            have hne_pos : posOf ι hA.valid (u.1 + 1) u.2 ≠ posOf ι hA.valid (t₀ + 1) j := by
              intro heq
              have hp := posOf_inj ι hA.valid (u := (u.1 + 1, u.2)) (v := (t₀ + 1, j)) heq
              apply hneu
              exact Prod.ext (Nat.succ.inj (Prod.mk.inj hp).1) (Prod.mk.inj hp).2
            have hlt : posOf ι hA.valid (u.1 + 1) u.2 < posOf ι hA.valid (t₀ + 1) j :=
              lt_of_le_of_ne (hmax u hu) hne_pos
            have hb0 : betaDouble A ι hA.valid u (t₀ + 1, j) = 0 := by
              by_contra hbne
              have hbd := (betaDouble_pos_bounds hA hbne).2
              dsimp only at hbd
              omega
            simp [hb0]
          rw [Finset.sum_eq_single (t₀, j) hother (fun h => absurd hu₀ h),
            betaDouble_apply_succ, mul_one]
        · rw [ite_eq_right hleq]
          have hgt : t₀ + 1 < l := by omega
          have hall0 : ∀ u ∈ n.support, (n u : ℤ) * betaDouble A ι hA.valid u (l, j) = 0 := by
            intro u hu
            have hlt1 : posOf ι hA.valid (t₀ + 1) j < posOf ι hA.valid l j :=
              posOf_strictMono ι hA.valid j hgt
            have hle2 := hmax u hu
            have hb0 : betaDouble A ι hA.valid u (l, j) = 0 := by
              by_contra hbne
              have hbd := (betaDouble_pos_bounds hA hbne).2
              dsimp only at hbd hle2
              omega
            simp [hb0]
          rw [Finset.sum_eq_zero hall0, neg_zero]
      -- Lift φ to X = ofForm φ ∈ Y'
      let X := ofForm φ
      have hX_neg : X.exp (((t₀ + 1 : ℕ) : ℤ), j) < 0 := by
        rw [ofForm_exp_nat, hcoeff_at (t₀ + 1) (le_refl _), ite_eq_left rfl]
        have hpos : 0 < n (t₀, j) := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu₀)
        omega
      have hX_zero_above : ∀ s' : ℤ, ((t₀ + 1 : ℕ) : ℤ) < s' → X.exp (s', j) = 0 := by
        intro s' hs'
        have hs'_nonneg : 0 ≤ s' := by omega
        lift s' to ℕ using hs'_nonneg with l hl
        rw [ofForm_exp_nat, hcoeff_at l (by omega), ite_eq_right (by omega)]
      -- Apply Kanakubo Lemma 3.2(3) and 3.2(2)
      have heps : 0 < eps X j := kanakubo_lemma_3_2_3 hX_neg hX_zero_above
      have hneg_ne : X.exp (ne X j + 1, j) < 0 := kanakubo_lemma_3_2_2 heps
      -- Show φ vanishes strictly below layer b.1
      have hφ_zero_below : ∀ u : ℕ × I, u.1 < b.1 → φ u = 0 := by
        intro u hu
        rw [hφ, Finsupp.sub_apply, xCoord_apply]
        have hxb : b ≠ u := fun heq => by rw [heq] at hu; exact lt_irrefl _ hu
        rw [ite_eq_right hxb, zero_sub]
        simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply,
          Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        have hsum0 : ∑ v ∈ n.support, (n v : ℤ) * betaDouble A ι hA.valid v u = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have hvge := hnsupp v hv
          have hb0 : betaDouble A ι hA.valid v u = 0 := by
            by_contra hbne
            have := betaDouble_layer_ge A ι hA.valid hbne
            omega
          simp [hb0]
        rw [hsum0, neg_zero]
      -- Deduce ne X j + 1 ≥ b.1 + 1, so ne X j ≥ b.1 ≥ 0
      have hne_ge : (b.1 : ℤ) ≤ ne X j := by
        by_contra hlt
        by_cases hneg_idx : ne X j + 1 < 0
        · have h0 : X.exp (ne X j + 1, j) = 0 := ofForm_inPosLayers φ (ne X j + 1) hneg_idx j
          omega
        · have hnn : 0 ≤ ne X j + 1 := le_of_not_gt hneg_idx
          lift (ne X j + 1) to ℕ using hnn with r hr
          rw [ofForm_exp_nat] at hneg_ne
          by_cases hreq : r = b.1
          · rw [hreq] at hneg_ne
            have := h_layer hφW j
            omega
          · have hrlt : r < b.1 := by omega
            have := hφ_zero_below (r, j) hrlt
            omega
      have hne_nn : 0 ≤ ne X j := by omega
      lift (ne X j) to ℕ using hne_nn with m hm
      -- Now unitAction at (m + 1, j) realizes φ + β_{(m, j)} = trop (ẽ_j X)
      have hφ_neg_m1 : φ (m + 1, j) < 0 := by
        have hcast : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
        rw [hcast, ofForm_exp_nat] at hneg_ne
        exact hneg_ne
      let φ' := unitAction A ι hA.valid (m + 1, j) φ
      have hφ'_eq : φ' = φ + betaDouble A ι hA.valid (m, j) := by
        change unitAction A ι hA.valid (m + 1, j) φ = _
        unfold unitAction
        have hnotpos : ¬ 0 < φ (m + 1, j) := by omega
        simp [hnotpos, hφ_neg_m1]
      have hφ'_mem : φ' ∈ W := h_closed (m + 1, j) hφW
      -- Obtain expansion of φ' ∈ W and compare via linear independence of β
      rcases h_expand hφ'_mem with ⟨n', hn'supp, hφ'_exp⟩
      -- Define integer Finsupp difference: (n' + single (m,j) 1) - n
      let diff : (ℕ × I) →₀ ℤ :=
        n'.mapRange Nat.cast (by simp) + Finsupp.single (m, j) 1 -
          n.mapRange Nat.cast (by simp)
      have hdiff_sum : (diff.sum fun u c => c • betaDouble A ι hA.valid u) = 0 := by
        have hlin : ∀ (f g : (ℕ × I) →₀ ℤ),
            ((f + g).sum fun u c => c • betaDouble A ι hA.valid u) =
              (f.sum fun u c => c • betaDouble A ι hA.valid u) +
              (g.sum fun u c => c • betaDouble A ι hA.valid u) := fun f g =>
          Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)
        have hsub_lin : ∀ (f g : (ℕ × I) →₀ ℤ),
            ((f - g).sum fun u c => c • betaDouble A ι hA.valid u) =
              (f.sum fun u c => c • betaDouble A ι hA.valid u) -
              (g.sum fun u c => c • betaDouble A ι hA.valid u) := fun f g =>
          Finsupp.sum_sub_index (fun _ c₁ c₂ => by rw [sub_zsmul, sub_eq_add_neg])
        have hmap_sum : ∀ (k : (ℕ × I) →₀ ℕ),
            ((k.mapRange Nat.cast (by simp)).sum fun u (c : ℤ) => c • betaDouble A ι hA.valid u) =
              k.sum (fun u c => (c : ℤ) • betaDouble A ι hA.valid u) := fun k =>
          Finsupp.sum_mapRange_index (fun _ => zero_zsmul _)
        dsimp only [diff]
        rw [hsub_lin, hlin, hmap_sum, hmap_sum, Finsupp.sum_single_index (zero_zsmul _), one_zsmul]
        have hcomb :
            xCoord b - n'.sum (fun u c => (c : ℤ) • betaDouble A ι hA.valid u) =
              (xCoord b - n.sum (fun u c => (c : ℤ) • betaDouble A ι hA.valid u)) +
              betaDouble A ι hA.valid (m, j) := by
          rw [← hφ'_exp, hφ'_eq, hφ]
        ext v
        have hv := congrArg (fun f : Form I => f v) hcomb
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.zero_apply] at hv ⊢
        linarith
      have hdiff0 : diff = 0 := (betaDouble_sum_eq_zero_iff hA diff).mp hdiff_sum
      have hn_eq : ∀ u : ℕ × I, n u = n' u + (if (m, j) = u then 1 else 0) := by
        intro u
        have hu := congrArg (fun f : (ℕ × I) →₀ ℤ => f u) hdiff0
        simp only [diff, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.mapRange_apply,
          Finsupp.single_apply, Finsupp.zero_apply] at hu
        split_ifs at hu ⊢ <;> omega
      have hn_eq_finsupp : n = n' + Finsupp.single (m, j) 1 := by
        ext u
        rw [Finsupp.add_apply, Finsupp.single_apply, hn_eq u]
      have hN' : (n'.sum fun _ c => c) = N := by
        have hsum_add : (n.sum fun _ c => c) =
            (n'.sum fun _ c => c) + ((Finsupp.single (m, j) 1).sum fun _ c => c) := by
          rw [hn_eq_finsupp]
          exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [Finsupp.sum_single_index rfl] at hsum_add
        omega
      -- By induction hypothesis, φ' ∈ trop '' MonomialComp
      have hφ'_in_M := ih φ' hφ'_mem n' hn'supp hφ'_exp hN'
      rcases hφ'_in_M with ⟨X', hX'M, hX'trop⟩
      -- Show X' = ẽ_j X = dualRootFactor (m, j) * X
      let Xraised := dualRootFactor A ι hA.valid (m : ℤ) j * X
      have hXraised_trop : trop Xraised = φ' := by
        rw [trop_mul, trop_dualRootFactor, trop_ofForm, hφ'_eq, add_comm]
      have hXraised_pos : InPosLayers Xraised := by
        intro r hr i'
        rw [mul_exp, Finsupp.add_apply, ofForm_inPosLayers φ r hr i', add_zero]
        by_contra hne_exp
        have := dualRootFactor_support_ge A ι hA.valid hne_exp
        omega
      have hX'_eq : X' = Xraised :=
        trop_injOn (monomialComp_inPosLayers A ι hA.valid b.1 b.2 hX'M) hXraised_pos
          (hX'trop.trans hXraised_trop.symm)
      -- Apply crystal reciprocity f̃_j (ẽ_j X) = X to put X in MonomialComp!
      have hf_rec : fTilde A ι hA.valid j X' = some X := by
        rw [hX'_eq]
        dsimp only [Xraised]
        rw [hm]
        exact fTilde_eTilde A ι hA.valid j heps
      exact ⟨X, MonomialComp.step j hX'M hf_rec, trop_ofForm φ⟩
  have hW_sub_M' : W ⊆ trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X} := by
    intro φ hφW
    rcases h_expand hφW with ⟨n, hnsupp, hφ⟩
    exact hW_sub_M (n.sum fun _ c => c) φ hφW n hnsupp hφ rfl
  have hM_sub_Pos := trop_monomialComp_subset_posOrbit A ι hA.valid b.1 b.2
  have hPos_sub_Signed := posOrbit_subset_signedOrbit A ι hA.valid b
  refine ⟨Set.Subset.antisymm (hW_sub_M'.trans (hM_sub_Pos.trans hPos_sub_Signed)) hSigned_sub_W,
    Set.Subset.antisymm (hSigned_sub_W.trans (hW_sub_M'.trans hM_sub_Pos)) hPos_sub_Signed,
    Set.Subset.antisymm (hPos_sub_Signed.trans (hSigned_sub_W.trans hW_sub_M')) hM_sub_Pos⟩

end Lemma3

end MonomialCrystal

end Kanakubo
