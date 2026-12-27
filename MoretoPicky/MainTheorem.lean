module

public import MoretoPicky.Defs
public import MoretoPicky.Groups
public import MoretoPicky.WreathChars
public import MoretoPicky.FactorChars

/-!
# Infinite Solvable Disproof of Moretó's Conjectures 2.4 and 2.5

Combining the group construction (`Groups.lean`), the complete irreducible character tables of
`FactorB = C_3 × Q_8` and `FactorT m = E_m ⋊ Q_8` (`FactorChars.lean`), and the quotient-free
wreath-product base-support formula (`WreathChars.lean`), this module proves:

1. For every odd `m ≥ 1` and every subset `Y ⊆ X_m = {(z,z,i), (z,z,j), (z,z,k)}`:
   - `|Y| = 0`: `|Irr_Y(G_m)| = 0   = |Irr_Y(N_{G_m}(P_m))|`
   - `|Y| = 1`: `|Irr_Y(G_m)| = 932 = |Irr_Y(N_{G_m}(P_m))|`
   - `|Y| = 2`: `|Irr_Y(G_m)| = 1040 = |Irr_Y(N_{G_m}(P_m))|`
   - `|Y| = 3`: `|Irr_Y(G_m)| = 1100 ≠ 1148 = |Irr_Y(N_{G_m}(P_m))|`.
2. `not_moretoConjecture24_solvable : ¬ MoretoConjecture24_solvable`
3. `not_moretoConjecture24 : ¬ MoretoConjecture24`
4. `not_moretoConjecture25 : ¬ MoretoConjecture25`

All counting identities are proved algebraically via the 4-bucket decomposition
`|Irr_Y| = 716 + 3 * N(Y)` together with kernel-checked `Fin 4 × Fin 4` pair counts (zero
`native_decide`, zero `sorry`, zero extra axioms).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Classical

namespace MoretoPicky

/-! ### 1. Exact 4-Bucket Algebraic Counting over 15-Element Character Tables -/

section TableCounting

/-- The 15 active factor character indices `ZMod 3 × Fin 5`. -/
abbrev Idx15 := ZMod 3 × Fin 5

/-- The 12 sign-row indices `ZMod 3 × Fin 4` (`c ∈ {0, 1, 2, 3}`). -/
abbrev SignIdx := ZMod 3 × Fin 4

/-- Embed a sign-row index `(k, c)` into `Idx15 = ZMod 3 × Fin 5`. -/
def signEmbed (p : SignIdx) : Idx15 := (p.1, ⟨p.2.1, by omega⟩)

/-- Embed a zero-row index `k` into `Idx15 = ZMod 3 × Fin 5`. -/
def zeroEmbed (k : ZMod 3) : Idx15 := (k, 4)

theorem signEmbed_injective : Function.Injective signEmbed := by
  rintro ⟨k₁, ⟨c₁, h₁⟩⟩ ⟨k₂, ⟨c₂, h₂⟩⟩ h
  simp only [signEmbed, Prod.mk.injEq, Fin.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

theorem signEmbed_snd_ne_four (p : SignIdx) : (signEmbed p).2 ≠ 4 := by
  intro h
  have := congrArg Fin.val h
  change p.2.1 = 4 at this
  omega

/-- Extract a `SignIdx` from an `Idx15` whose second coordinate is not `4`. -/
def toSignIdx (p : Idx15) (hp : p.2 ≠ 4) : SignIdx :=
  (p.1, ⟨p.2.1, by
    have hlt := p.2.2
    have hne : p.2.1 ≠ 4 := fun h => hp (Fin.ext h)
    omega⟩)

theorem signEmbed_toSignIdx (p : Idx15) (hp : p.2 ≠ 4) : signEmbed (toSignIdx p hp) = p := by
  rcases p with ⟨k, ⟨c, hc⟩⟩
  rfl

theorem toSignIdx_signEmbed (p : SignIdx) : toSignIdx (signEmbed p) (signEmbed_snd_ne_four p) = p := by
  rcases p with ⟨k, ⟨c, hc⟩⟩
  rfl

/-- Constant-triple integer character value `V(p, z)^2 * V(p, u_a)`. -/
def constSumInt (V : Idx15 → Q8 → ℤ) (p : Idx15) (a : Fin 3) : ℤ :=
  V p qz * V p qz * V p (witnessCoord a)

/-- Nonconstant-triple integer base-trace sum at `(z, z, u_a)`. -/
def tripleSumInt (V : Idx15 → Q8 → ℤ) (t : ZMod 3 → Idx15) (a : Fin 3) : ℤ :=
  V (t 0) qz * V (t 1) qz * V (t 2) (witnessCoord a) +
  V (t 0) (witnessCoord a) * V (t 1) qz * V (t 2) qz +
  V (t 0) qz * V (t 1) (witnessCoord a) * V (t 2) qz

/-- Sign ratio `V(p, z) * V(p, u_a) ∈ {-1, 1}` on a sign-row `p : SignIdx`. -/
def signRatio (V : Idx15 → Q8 → ℤ) (p : SignIdx) (a : Fin 3) : ℤ :=
  V (signEmbed p) qz * V (signEmbed p) (witnessCoord a)

/-- Structural specification satisfied by both `valHInt` and `valGInt`. -/
structure ValidTable (V : Idx15 → Q8 → ℤ) : Prop where
  zero_qz : ∀ k : ZMod 3, V (zeroEmbed k) qz ≠ 0
  zero_u : ∀ (k : ZMod 3) (a : Fin 3), V (zeroEmbed k) (witnessCoord a) = 0
  sign_qz : ∀ p : SignIdx, V (signEmbed p) qz = 1 ∨ V (signEmbed p) qz = -1
  sign_u : ∀ (p : SignIdx) (a : Fin 3),
    V (signEmbed p) (witnessCoord a) = 1 ∨ V (signEmbed p) (witnessCoord a) = -1

private theorem ValidTable.sign_qz_ne_zero {V : Idx15 → Q8 → ℤ} (hV : ValidTable V) (p : SignIdx) :
    V (signEmbed p) qz ≠ 0 := by
  rcases hV.sign_qz p with h | h <;> omega

private theorem ValidTable.sign_u_ne_zero {V : Idx15 → Q8 → ℤ} (hV : ValidTable V)
    (p : SignIdx) (a : Fin 3) : V (signEmbed p) (witnessCoord a) ≠ 0 := by
  rcases hV.sign_u p a with h | h <;> omega

private theorem ValidTable.sign_u_eq_qz_mul_ratio {V : Idx15 → Q8 → ℤ} (hV : ValidTable V)
    (p : SignIdx) (a : Fin 3) :
    V (signEmbed p) (witnessCoord a) = V (signEmbed p) qz * signRatio V p a := by
  unfold signRatio
  rcases hV.sign_qz p with h | h <;> rw [h] <;> ring

private theorem ValidTable.signRatio_pm_one {V : Idx15 → Q8 → ℤ} (hV : ValidTable V)
    (p : SignIdx) (a : Fin 3) : signRatio V p a = 1 ∨ signRatio V p a = -1 := by
  unfold signRatio
  rcases hV.sign_qz p with h1 | h1 <;> rcases hV.sign_u p a with h2 | h2 <;>
    rw [h1, h2] <;> simp

private theorem ValidTable.tripleSum_all_sign_ne_zero {V : Idx15 → Q8 → ℤ} (hV : ValidTable V)
    (s : ZMod 3 → SignIdx) (a : Fin 3) :
    tripleSumInt V (fun r => signEmbed (s r)) a ≠ 0 := by
  simp only [tripleSumInt]
  rw [hV.sign_u_eq_qz_mul_ratio (s 0) a, hV.sign_u_eq_qz_mul_ratio (s 1) a,
    hV.sign_u_eq_qz_mul_ratio (s 2) a]
  have hfac :
      V (signEmbed (s 0)) qz * V (signEmbed (s 1)) qz * (V (signEmbed (s 2)) qz * signRatio V (s 2) a) +
      V (signEmbed (s 0)) qz * signRatio V (s 0) a * V (signEmbed (s 1)) qz * V (signEmbed (s 2)) qz +
      V (signEmbed (s 0)) qz * (V (signEmbed (s 1)) qz * signRatio V (s 1) a) * V (signEmbed (s 2)) qz =
      (V (signEmbed (s 0)) qz * V (signEmbed (s 1)) qz * V (signEmbed (s 2)) qz) *
        (signRatio V (s 0) a + signRatio V (s 1) a + signRatio V (s 2) a) := by ring
  rw [hfac]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (hV.sign_qz_ne_zero (s 0)) (hV.sign_qz_ne_zero (s 1)))
    (hV.sign_qz_ne_zero (s 2))) ?_
  rcases hV.signRatio_pm_one (s 0) a with h0 | h0 <;>
    rcases hV.signRatio_pm_one (s 1) a with h1 | h1 <;>
    rcases hV.signRatio_pm_one (s 2) a with h2 | h2 <;>
    omega

private theorem ValidTable.tripleSum_one_zero_ne_zero_iff {V : Idx15 → Q8 → ℤ} (hV : ValidTable V)
    (k : ZMod 3) (p q : SignIdx) (a : Fin 3) :
    V (zeroEmbed k) qz * V (signEmbed p) qz * V (signEmbed q) (witnessCoord a) +
    V (zeroEmbed k) qz * V (signEmbed p) (witnessCoord a) * V (signEmbed q) qz ≠ 0 ↔
      signRatio V p a = signRatio V q a := by
  rw [hV.sign_u_eq_qz_mul_ratio p a, hV.sign_u_eq_qz_mul_ratio q a]
  have hfac :
      V (zeroEmbed k) qz * V (signEmbed p) qz * (V (signEmbed q) qz * signRatio V q a) +
      V (zeroEmbed k) qz * (V (signEmbed p) qz * signRatio V p a) * V (signEmbed q) qz =
      (V (zeroEmbed k) qz * V (signEmbed p) qz * V (signEmbed q) qz) *
        (signRatio V p a + signRatio V q a) := by ring
  rw [hfac, mul_ne_zero_iff]
  have hnz : V (zeroEmbed k) qz * V (signEmbed p) qz * V (signEmbed q) qz ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hV.zero_qz k) (hV.sign_qz_ne_zero p)) (hV.sign_qz_ne_zero q)
  rw [and_iff_right hnz]
  rcases hV.signRatio_pm_one p a with hp | hp <;> rcases hV.signRatio_pm_one q a with hq | hq <;>
    omega

/-- Helper to build a `ZMod 3 → α` tuple from three explicit entries. -/
def mkTriple {α : Type*} (x₀ x₁ x₂ : α) : ZMod 3 → α :=
  fun r => if r = 0 then x₀ else if r = 1 then x₁ else x₂

@[simp] theorem mkTriple_zero {α : Type*} (x₀ x₁ x₂ : α) : mkTriple x₀ x₁ x₂ 0 = x₀ := rfl

@[simp] theorem mkTriple_one {α : Type*} (x₀ x₁ x₂ : α) : mkTriple x₀ x₁ x₂ 1 = x₁ := by
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  dsimp only [mkTriple]
  rw [ite_eq_right h10, ite_eq_left rfl]

@[simp] theorem mkTriple_two {α : Type*} (x₀ x₁ x₂ : α) : mkTriple x₀ x₁ x₂ 2 = x₂ := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  dsimp only [mkTriple]
  rw [ite_eq_right h20, ite_eq_right h21]

theorem mkTriple_eta {α : Type*} (t : ZMod 3 → α) : mkTriple (t 0) (t 1) (t 2) = t := by
  funext r
  rcases zmod3_cases r with rfl | rfl | rfl
  · exact mkTriple_zero ..
  · exact mkTriple_one ..
  · exact mkTriple_two ..

/-- Cardinality of `NonConstTriple SignIdx` is `12^3 - 12 = 1716`. -/
theorem card_nonConstTriple_signIdx : Nat.card (NonConstTriple SignIdx) = 1716 := by
  have hcard : Nat.card (NonConstTriple SignIdx) + 12 = 12 ^ 3 := by
    let P : (ZMod 3 → SignIdx) → Prop := fun t => t 0 = t 1 ∧ t 1 = t 2
    have hsplit : Fintype.card {t : ZMod 3 → SignIdx // P t} +
        Fintype.card {t : ZMod 3 → SignIdx // ¬ P t} = Fintype.card (ZMod 3 → SignIdx) := by
      have h := Fintype.card_subtype_compl P
      have hle : Fintype.card {t : ZMod 3 → SignIdx // P t} ≤ Fintype.card (ZMod 3 → SignIdx) :=
        Fintype.card_subtype_le P
      omega
    have hconst : Fintype.card {t : ZMod 3 → SignIdx // P t} = 12 := by
      let e : SignIdx ≃ {t : ZMod 3 → SignIdx // P t} :=
        { toFun := fun p => ⟨fun _ => p, ⟨rfl, rfl⟩⟩
          invFun := fun t => t.1 0
          left_inv := fun _ => rfl
          right_inv := fun ⟨t, ht⟩ => by
            apply Subtype.ext; funext r
            rcases zmod3_cases r with rfl | rfl | rfl
            · rfl
            · exact ht.1
            · exact ht.1.trans ht.2 }
      rw [← Fintype.card_congr e, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    have htot : Fintype.card (ZMod 3 → SignIdx) = 12 ^ 3 := by
      rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {t : ZMod 3 → SignIdx // ¬ P t} + 12 = 12 ^ 3
    omega
  omega

/-- Constant active count is `12` for any nonempty `Y`. -/
theorem card_constActive_of_valid {V : Idx15 → Q8 → ℤ} (hV : ValidTable V)
    {Y : Finset (Fin 3)} (hY : Y.Nonempty) :
    Nat.card {p : Idx15 // ∃ a ∈ Y, constSumInt V p a ≠ 0} = 12 := by
  rcases hY with ⟨a₀, ha₀⟩
  let e : SignIdx ≃ {p : Idx15 // ∃ a ∈ Y, constSumInt V p a ≠ 0} :=
    { toFun := fun p => ⟨signEmbed p, a₀, ha₀,
        mul_ne_zero (mul_ne_zero (hV.sign_qz_ne_zero p) (hV.sign_qz_ne_zero p))
          (hV.sign_u_ne_zero p a₀)⟩
      invFun := fun ⟨p, hp⟩ => toSignIdx p (by
        intro h4
        rcases hp with ⟨a, _, hne⟩
        apply hne
        have hpz : p = zeroEmbed p.1 := Prod.ext rfl h4
        rw [hpz, constSumInt, hV.zero_u, mul_zero])
      left_inv := fun p => toSignIdx_signEmbed p
      right_inv := fun ⟨p, hp⟩ => Subtype.ext (signEmbed_toSignIdx p _) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]

/-- Exact active-triple decomposition for any valid 15-element character table and nonempty `Y`:
`{t : NonConstTriple Idx15 // active t}` has cardinality `1716 + 324 + 9 * activePairs V Y`. -/
theorem card_nonConstActive_of_valid {V : Idx15 → Q8 → ℤ} (hV : ValidTable V)
    {Y : Finset (Fin 3)} (hY : Y.Nonempty) :
    Nat.card {t : NonConstTriple Idx15 // ∃ a ∈ Y, tripleSumInt V t.1 a ≠ 0} =
      2040 + 9 * Nat.card {pq : SignIdx × SignIdx // ∃ a ∈ Y, signRatio V pq.1 a = signRatio V pq.2 a} := by
  rcases hY with ⟨a₀, ha₀⟩
  let PairAct := {pq : SignIdx × SignIdx // ∃ a ∈ Y, signRatio V pq.1 a = signRatio V pq.2 a}
  let Target :=
    NonConstTriple SignIdx ⊕
    (Fin 3 × ZMod 3 × ZMod 3 × SignIdx) ⊕
    (Fin 3 × ZMod 3 × PairAct)
  -- Helper: check `tripleSumInt` on 1-zero and 2-zero patterns.
  have h2z_0 : ∀ (k₁ k₂ : ZMod 3) (p : SignIdx),
      tripleSumInt V (mkTriple (zeroEmbed k₁) (zeroEmbed k₂) (signEmbed p)) a₀ ≠ 0 := by
    intro k₁ k₂ p
    simp only [tripleSumInt, mkTriple_zero, mkTriple_one, mkTriple_two, hV.zero_u, zero_mul,
      mul_zero, add_zero]
    exact mul_ne_zero (mul_ne_zero (hV.zero_qz k₁) (hV.zero_qz k₂)) (hV.sign_u_ne_zero p a₀)
  have h2z_1 : ∀ (k₁ k₂ : ZMod 3) (p : SignIdx),
      tripleSumInt V (mkTriple (zeroEmbed k₁) (signEmbed p) (zeroEmbed k₂)) a₀ ≠ 0 := by
    intro k₁ k₂ p
    simp only [tripleSumInt, mkTriple_zero, mkTriple_one, mkTriple_two, hV.zero_u, zero_mul,
      mul_zero, zero_add]
    exact mul_ne_zero (mul_ne_zero (hV.zero_qz k₁) (hV.sign_u_ne_zero p a₀)) (hV.zero_qz k₂)
  have h2z_2 : ∀ (k₁ k₂ : ZMod 3) (p : SignIdx),
      tripleSumInt V (mkTriple (signEmbed p) (zeroEmbed k₁) (zeroEmbed k₂)) a₀ ≠ 0 := by
    intro k₁ k₂ p
    simp only [tripleSumInt, mkTriple_zero, mkTriple_one, mkTriple_two, hV.zero_u, zero_mul,
      mul_zero, zero_add, add_zero]
    exact mul_ne_zero (mul_ne_zero (hV.sign_u_ne_zero p a₀) (hV.zero_qz k₁)) (hV.zero_qz k₂)
  have h1z_0 : ∀ (k : ZMod 3) (p q : SignIdx) (a : Fin 3),
      tripleSumInt V (mkTriple (zeroEmbed k) (signEmbed p) (signEmbed q)) a ≠ 0 ↔
        signRatio V p a = signRatio V q a := by
    intro k p q a
    simp only [tripleSumInt, mkTriple_zero, mkTriple_one, mkTriple_two, hV.zero_u, zero_mul,
      add_zero]
    exact hV.tripleSum_one_zero_ne_zero_iff k p q a
  have h1z_1 : ∀ (k : ZMod 3) (p q : SignIdx) (a : Fin 3),
      tripleSumInt V (mkTriple (signEmbed p) (zeroEmbed k) (signEmbed q)) a ≠ 0 ↔
        signRatio V p a = signRatio V q a := by
    intro k p q a
    simp only [tripleSumInt, mkTriple_zero, mkTriple_one, mkTriple_two, hV.zero_u, mul_zero,
      zero_mul, add_zero]
    have hcomm :
        V (signEmbed p) qz * V (zeroEmbed k) qz * V (signEmbed q) (witnessCoord a) +
        V (signEmbed p) (witnessCoord a) * V (zeroEmbed k) qz * V (signEmbed q) qz =
        V (zeroEmbed k) qz * V (signEmbed p) qz * V (signEmbed q) (witnessCoord a) +
        V (zeroEmbed k) qz * V (signEmbed p) (witnessCoord a) * V (signEmbed q) qz := by ring
    rw [hcomm]
    exact hV.tripleSum_one_zero_ne_zero_iff k p q a
  have h1z_2 : ∀ (k : ZMod 3) (p q : SignIdx) (a : Fin 3),
      tripleSumInt V (mkTriple (signEmbed p) (signEmbed q) (zeroEmbed k)) a ≠ 0 ↔
        signRatio V p a = signRatio V q a := by
    intro k p q a
    simp only [tripleSumInt, mkTriple_zero, mkTriple_one, mkTriple_two, hV.zero_u, mul_zero,
      zero_add]
    have hcomm :
        V (signEmbed p) (witnessCoord a) * V (signEmbed q) qz * V (zeroEmbed k) qz +
        V (signEmbed p) qz * V (signEmbed q) (witnessCoord a) * V (zeroEmbed k) qz =
        V (zeroEmbed k) qz * V (signEmbed p) qz * V (signEmbed q) (witnessCoord a) +
        V (zeroEmbed k) qz * V (signEmbed p) (witnessCoord a) * V (signEmbed q) qz := by ring
    rw [hcomm]
    exact hV.tripleSum_one_zero_ne_zero_iff k p q a
  -- Explicit bijection from `Target` to `{t : NonConstTriple Idx15 // active t}`!
  let fwd : Target → {t : NonConstTriple Idx15 // ∃ a ∈ Y, tripleSumInt V t.1 a ≠ 0}
    | Sum.inl s =>
        ⟨⟨fun r => signEmbed (s.1 r), fun ⟨h01, h12⟩ =>
            s.2 ⟨signEmbed_injective h01, signEmbed_injective h12⟩⟩,
          a₀, ha₀, hV.tripleSum_all_sign_ne_zero s.1 a₀⟩
    | Sum.inr (Sum.inl (slot, k₁, k₂, p)) =>
        match slot with
        | ⟨0, _⟩ =>
            ⟨⟨mkTriple (zeroEmbed k₁) (zeroEmbed k₂) (signEmbed p), fun ⟨_, h12⟩ =>
                signEmbed_snd_ne_four p (congrArg Prod.snd h12).symm⟩,
              a₀, ha₀, h2z_0 k₁ k₂ p⟩
        | ⟨1, _⟩ =>
            ⟨⟨mkTriple (zeroEmbed k₁) (signEmbed p) (zeroEmbed k₂), fun ⟨h01, _⟩ =>
                signEmbed_snd_ne_four p (congrArg Prod.snd h01).symm⟩,
              a₀, ha₀, h2z_1 k₁ k₂ p⟩
        | ⟨2, _⟩ =>
            ⟨⟨mkTriple (signEmbed p) (zeroEmbed k₁) (zeroEmbed k₂), fun ⟨h01, _⟩ =>
                signEmbed_snd_ne_four p (congrArg Prod.snd h01)⟩,
              a₀, ha₀, h2z_2 k₁ k₂ p⟩
    | Sum.inr (Sum.inr (slot, k, ⟨(p, q), hpq⟩)) =>
        match slot with
        | ⟨0, _⟩ =>
            ⟨⟨mkTriple (zeroEmbed k) (signEmbed p) (signEmbed q), fun ⟨h01, _⟩ =>
                signEmbed_snd_ne_four p (congrArg Prod.snd h01).symm⟩,
              let ⟨a, ha, hrat⟩ := hpq
              ⟨a, ha, (h1z_0 k p q a).mpr hrat⟩⟩
        | ⟨1, _⟩ =>
            ⟨⟨mkTriple (signEmbed p) (zeroEmbed k) (signEmbed q), fun ⟨h01, _⟩ =>
                signEmbed_snd_ne_four p (congrArg Prod.snd h01)⟩,
              let ⟨a, ha, hrat⟩ := hpq
              ⟨a, ha, (h1z_1 k p q a).mpr hrat⟩⟩
        | ⟨2, _⟩ =>
            ⟨⟨mkTriple (signEmbed p) (signEmbed q) (zeroEmbed k), fun ⟨_, h12⟩ =>
                signEmbed_snd_ne_four q (congrArg Prod.snd h12)⟩,
              let ⟨a, ha, hrat⟩ := hpq
              ⟨a, ha, (h1z_2 k p q a).mpr hrat⟩⟩
  let bwd : {t : NonConstTriple Idx15 // ∃ a ∈ Y, tripleSumInt V t.1 a ≠ 0} → Target :=
    fun ⟨t, ht⟩ =>
      if h0 : (t.1 0).2 = 4 then
        if h1 : (t.1 1).2 = 4 then
          if h2 : (t.1 2).2 = 4 then
            False.elim (by
              rcases ht with ⟨a, _, hne⟩
              apply hne
              have ht0 : t.1 0 = zeroEmbed (t.1 0).1 := Prod.ext rfl h0
              have ht1 : t.1 1 = zeroEmbed (t.1 1).1 := Prod.ext rfl h1
              have ht2 : t.1 2 = zeroEmbed (t.1 2).1 := Prod.ext rfl h2
              rw [tripleSumInt, ht0, ht1, ht2, hV.zero_u, hV.zero_u, hV.zero_u]
              ring)
          else
            Sum.inr (Sum.inl (0, (t.1 0).1, (t.1 1).1, toSignIdx (t.1 2) h2))
        else
          if h2 : (t.1 2).2 = 4 then
            Sum.inr (Sum.inl (1, (t.1 0).1, (t.1 2).1, toSignIdx (t.1 1) h1))
          else
            Sum.inr (Sum.inr (0, (t.1 0).1, ⟨(toSignIdx (t.1 1) h1, toSignIdx (t.1 2) h2), by
              rcases ht with ⟨a, ha, hne⟩
              refine ⟨a, ha, (h1z_0 (t.1 0).1 (toSignIdx (t.1 1) h1) (toSignIdx (t.1 2) h2) a).mp ?_⟩
              have ht0 : zeroEmbed (t.1 0).1 = t.1 0 := Prod.ext rfl h0.symm
              simpa only [tripleSumInt, mkTriple_zero, mkTriple_one, mkTriple_two,
                ht0, signEmbed_toSignIdx] using hne⟩))
      else
        if h1 : (t.1 1).2 = 4 then
          if h2 : (t.1 2).2 = 4 then
            Sum.inr (Sum.inl (2, (t.1 1).1, (t.1 2).1, toSignIdx (t.1 0) h0))
          else
            Sum.inr (Sum.inr (1, (t.1 1).1, ⟨(toSignIdx (t.1 0) h0, toSignIdx (t.1 2) h2), by
              rcases ht with ⟨a, ha, hne⟩
              refine ⟨a, ha, (h1z_1 (t.1 1).1 (toSignIdx (t.1 0) h0) (toSignIdx (t.1 2) h2) a).mp ?_⟩
              have ht1 : zeroEmbed (t.1 1).1 = t.1 1 := Prod.ext rfl h1.symm
              simpa only [tripleSumInt, mkTriple_zero, mkTriple_one, mkTriple_two,
                ht1, signEmbed_toSignIdx] using hne⟩))
        else
          if h2 : (t.1 2).2 = 4 then
            Sum.inr (Sum.inr (2, (t.1 2).1, ⟨(toSignIdx (t.1 0) h0, toSignIdx (t.1 1) h1), by
              rcases ht with ⟨a, ha, hne⟩
              refine ⟨a, ha, (h1z_2 (t.1 2).1 (toSignIdx (t.1 0) h0) (toSignIdx (t.1 1) h1) a).mp ?_⟩
              have ht2 : zeroEmbed (t.1 2).1 = t.1 2 := Prod.ext rfl h2.symm
              simpa only [tripleSumInt, mkTriple_zero, mkTriple_one, mkTriple_two,
                ht2, signEmbed_toSignIdx] using hne⟩))
          else
            Sum.inl ⟨fun r => toSignIdx (t.1 r) (by
                rcases zmod3_cases r with rfl | rfl | rfl <;> assumption),
              fun ⟨h01, h12⟩ => t.2 ⟨by
                have := congrArg signEmbed h01
                simpa only [signEmbed_toSignIdx] using this, by
                have := congrArg signEmbed h12
                simpa only [signEmbed_toSignIdx] using this⟩⟩
  let e : Target ≃ {t : NonConstTriple Idx15 // ∃ a ∈ Y, tripleSumInt V t.1 a ≠ 0} :=
    { toFun := fwd
      invFun := bwd
      left_inv := by
        intro x
        rcases x with s | (⟨slot, k₁, k₂, p⟩ | ⟨slot, k, ⟨⟨p, q⟩, hpq⟩⟩)
        · dsimp only [fwd, bwd]
          simp only [signEmbed_snd_ne_four, ↓reduceDIte]
          apply congrArg Sum.inl
          apply Subtype.ext; funext r
          exact toSignIdx_signEmbed (s.1 r)
        · match slot with
          | ⟨0, _⟩ =>
            dsimp only [fwd, bwd]
            simp only [mkTriple_zero, mkTriple_one, mkTriple_two, zeroEmbed, signEmbed_snd_ne_four,
              ↓reduceDIte, toSignIdx_signEmbed]; rfl
          | ⟨1, _⟩ =>
            dsimp only [fwd, bwd]
            simp only [mkTriple_zero, mkTriple_one, mkTriple_two, zeroEmbed, signEmbed_snd_ne_four,
              ↓reduceDIte, toSignIdx_signEmbed]; rfl
          | ⟨2, _⟩ =>
            dsimp only [fwd, bwd]
            simp only [mkTriple_zero, mkTriple_one, mkTriple_two, zeroEmbed, signEmbed_snd_ne_four,
              ↓reduceDIte, toSignIdx_signEmbed]; rfl
        · match slot with
          | ⟨0, _⟩ =>
            dsimp only [fwd, bwd]
            simp only [mkTriple_zero, mkTriple_one, mkTriple_two, zeroEmbed, signEmbed_snd_ne_four,
              ↓reduceDIte, toSignIdx_signEmbed]; rfl
          | ⟨1, _⟩ =>
            dsimp only [fwd, bwd]
            simp only [mkTriple_zero, mkTriple_one, mkTriple_two, zeroEmbed, signEmbed_snd_ne_four,
              ↓reduceDIte, toSignIdx_signEmbed]; rfl
          | ⟨2, _⟩ =>
            dsimp only [fwd, bwd]
            simp only [mkTriple_zero, mkTriple_one, mkTriple_two, zeroEmbed, signEmbed_snd_ne_four,
              ↓reduceDIte, toSignIdx_signEmbed]; rfl
      right_inv := by
        rintro ⟨t, ht⟩
        apply Subtype.ext; apply Subtype.ext; funext r
        dsimp only [bwd]
        by_cases h0 : (t.1 0).2 = 4 <;> by_cases h1 : (t.1 1).2 = 4 <;> by_cases h2 : (t.1 2).2 = 4
        · exfalso
          rcases ht with ⟨a, _, hne⟩
          apply hne
          have ht0 : t.1 0 = zeroEmbed (t.1 0).1 := Prod.ext rfl h0
          have ht1 : t.1 1 = zeroEmbed (t.1 1).1 := Prod.ext rfl h1
          have ht2 : t.1 2 = zeroEmbed (t.1 2).1 := Prod.ext rfl h2
          rw [tripleSumInt, ht0, ht1, ht2, hV.zero_u, hV.zero_u, hV.zero_u]
          ring
        · simp only [h0, h1, h2, ↓reduceDIte, fwd]
          rcases zmod3_cases r with rfl | rfl | rfl
          · exact Prod.ext rfl h0.symm
          · exact Prod.ext rfl h1.symm
          · exact signEmbed_toSignIdx (t.1 2) h2
        · simp only [h0, h1, h2, ↓reduceDIte, fwd]
          rcases zmod3_cases r with rfl | rfl | rfl
          · exact Prod.ext rfl h0.symm
          · exact signEmbed_toSignIdx (t.1 1) h1
          · exact Prod.ext rfl h2.symm
        · simp only [h0, h1, h2, ↓reduceDIte, fwd]
          rcases zmod3_cases r with rfl | rfl | rfl
          · exact Prod.ext rfl h0.symm
          · exact signEmbed_toSignIdx (t.1 1) h1
          · exact signEmbed_toSignIdx (t.1 2) h2
        · simp only [h0, h1, h2, ↓reduceDIte, fwd]
          rcases zmod3_cases r with rfl | rfl | rfl
          · exact signEmbed_toSignIdx (t.1 0) h0
          · exact Prod.ext rfl h1.symm
          · exact Prod.ext rfl h2.symm
        · simp only [h0, h1, h2, ↓reduceDIte, fwd]
          rcases zmod3_cases r with rfl | rfl | rfl
          · exact signEmbed_toSignIdx (t.1 0) h0
          · exact Prod.ext rfl h1.symm
          · exact signEmbed_toSignIdx (t.1 2) h2
        · simp only [h0, h1, h2, ↓reduceDIte, fwd]
          rcases zmod3_cases r with rfl | rfl | rfl
          · exact signEmbed_toSignIdx (t.1 0) h0
          · exact signEmbed_toSignIdx (t.1 1) h1
          · exact Prod.ext rfl h2.symm
        · simp only [h0, h1, h2, ↓reduceDIte, fwd]
          exact signEmbed_toSignIdx (t.1 r) _ }
  rw [← Nat.card_congr e]
  simp only [Target, Nat.card_sum, Nat.card_prod, card_nonConstTriple_signIdx]
  have hc3 : Nat.card (Fin 3) = 3 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  have hcZ : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hc4 : Nat.card (Fin 4) = 4 := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [hc3, hcZ, hc4]
  ring

/-! ### 2. Exact `Fin 4 × Fin 4` Pair Counts for `valHInt` and `valGInt` -/

theorem validTable_valHInt : ValidTable valHInt :=
  ⟨by intro k; revert k; decide,
   by intro k a; revert k a; decide,
   by intro p; revert p; decide,
   by intro p a; revert p a; decide⟩

theorem validTable_valGInt : ValidTable valGInt :=
  ⟨by intro k; revert k; decide,
   by intro k a; revert k a; decide,
   by intro p; revert p; decide,
   by intro p a; revert p a; decide⟩

/-- Boolean sign-ratio tables on `Fin 4 × Fin 3` (`q8RatioBool` for `k = 0`, `twistRatioBool` for `k = 1, 2`). -/
def q8RatioBool (c : Fin 4) (a : Fin 3) : Bool :=
  decide (q8LinInt c (witnessCoord a) = 1)

def twistRatioBool (c : Fin 4) (a : Fin 3) : Bool :=
  if a = 2 then !q8RatioBool c a else q8RatioBool c a

theorem signRatio_valHInt_eq_iff (p₁ p₂ : SignIdx) (a : Fin 3) :
    signRatio valHInt p₁ a = signRatio valHInt p₂ a ↔
      q8RatioBool p₁.2 a = q8RatioBool p₂.2 a := by
  revert p₁ p₂ a; decide

theorem signRatio_valGInt_eq_iff (p₁ p₂ : SignIdx) (a : Fin 3) :
    signRatio valGInt p₁ a = signRatio valGInt p₂ a ↔
      (if p₁.1 = 0 then q8RatioBool p₁.2 a else twistRatioBool p₁.2 a) =
      (if p₂.1 = 0 then q8RatioBool p₂.2 a else twistRatioBool p₂.2 a) := by
  revert p₁ p₂ a; decide

/-- Pure `Bool` pair-count function over `Fin 4 × Fin 4` (16 pairs). -/
def pairCount4 (f g : Fin 4 → Fin 3 → Bool) (b₀ b₁ b₂ : Bool) : ℕ :=
  (Finset.univ.filter fun pq : Fin 4 × Fin 4 =>
    (b₀ && (f pq.1 0 == g pq.2 0)) ||
    (b₁ && (f pq.1 1 == g pq.2 1)) ||
    (b₂ && (f pq.1 2 == g pq.2 2))).card

def popcount3 (b₀ b₁ b₂ : Bool) : ℕ :=
  (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)

theorem pairCount4_q8_q8 (b₀ b₁ b₂ : Bool) :
    pairCount4 q8RatioBool q8RatioBool b₀ b₁ b₂ =
      match popcount3 b₀ b₁ b₂ with
      | 0 => 0
      | 1 => 8
      | 2 => 12
      | _ => 16 := by
  revert b₀ b₁ b₂; decide

theorem pairCount4_twist_twist (b₀ b₁ b₂ : Bool) :
    pairCount4 twistRatioBool twistRatioBool b₀ b₁ b₂ =
      match popcount3 b₀ b₁ b₂ with
      | 0 => 0
      | 1 => 8
      | 2 => 12
      | _ => 16 := by
  revert b₀ b₁ b₂; decide

theorem pairCount4_q8_twist (b₀ b₁ b₂ : Bool) :
    pairCount4 q8RatioBool twistRatioBool b₀ b₁ b₂ =
      match popcount3 b₀ b₁ b₂ with
      | 0 => 0
      | 1 => 8
      | 2 => 12
      | _ => 12 := by
  revert b₀ b₁ b₂; decide

theorem pairCount4_twist_q8 (b₀ b₁ b₂ : Bool) :
    pairCount4 twistRatioBool q8RatioBool b₀ b₁ b₂ =
      match popcount3 b₀ b₁ b₂ with
      | 0 => 0
      | 1 => 8
      | 2 => 12
      | _ => 12 := by
  revert b₀ b₁ b₂; decide

private theorem sum_zmod3 {α : Type*} [AddCommMonoid α] (f : ZMod 3 → α) :
    ∑ s : ZMod 3, f s = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

private theorem popcount3_eq_card (Y : Finset (Fin 3)) :
    popcount3 (decide (0 ∈ Y)) (decide (1 ∈ Y)) (decide (2 ∈ Y)) = Y.card := by
  have h : Y.card = ∑ a : Fin 3, if a ∈ Y then 1 else 0 := by
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp
  rw [h, Fin.sum_univ_three, popcount3]
  simp

private theorem exists_mem_iff_bool (Y : Finset (Fin 3)) (P : Fin 3 → Bool) :
    (∃ a ∈ Y, P a = true) ↔
      ((decide (0 ∈ Y) && P 0) || (decide (1 ∈ Y) && P 1) || (decide (2 ∈ Y) && P 2)) = true := by
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨a, haY, hPa⟩
    fin_cases a
    · exact Or.inl (Or.inl ⟨haY, hPa⟩)
    · exact Or.inl (Or.inr ⟨haY, hPa⟩)
    · exact Or.inr ⟨haY, hPa⟩
  · rintro ((⟨h, hp⟩ | ⟨h, hp⟩) | ⟨h, hp⟩)
    · exact ⟨0, h, hp⟩
    · exact ⟨1, h, hp⟩
    · exact ⟨2, h, hp⟩

private theorem card_pair4_eq (f g : Fin 4 → Fin 3 → Bool) (Y : Finset (Fin 3)) :
    Nat.card {pq : Fin 4 × Fin 4 // ∃ a ∈ Y, f pq.1 a = g pq.2 a} =
      pairCount4 f g (decide (0 ∈ Y)) (decide (1 ∈ Y)) (decide (2 ∈ Y)) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, pairCount4]
  apply congrArg Finset.card
  ext pq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h := exists_mem_iff_bool Y (fun a => f pq.1 a == g pq.2 a)
  simpa only [beq_iff_eq] using h

/-- Active sign-row pairs for `valHInt` (`H = (C_3 × Q_8)^3 ⋊ C_3`). -/
theorem activePairs_valHInt (Y : Finset (Fin 3)) :
    Nat.card {pq : SignIdx × SignIdx // ∃ a ∈ Y, signRatio valHInt pq.1 a = signRatio valHInt pq.2 a} =
      match Y.card with
      | 0 => 0
      | 1 => 72
      | 2 => 108
      | _ => 144 := by
  let e : {pq : SignIdx × SignIdx // ∃ a ∈ Y, signRatio valHInt pq.1 a = signRatio valHInt pq.2 a} ≃
      (ZMod 3 × ZMod 3) × {pq : Fin 4 × Fin 4 // ∃ a ∈ Y, q8RatioBool pq.1 a = q8RatioBool pq.2 a} :=
    { toFun := fun ⟨⟨⟨k₁, c₁⟩, ⟨k₂, c₂⟩⟩, h⟩ =>
        ((k₁, k₂), ⟨(c₁, c₂), by
          rcases h with ⟨a, ha, heq⟩
          exact ⟨a, ha, (signRatio_valHInt_eq_iff (k₁, c₁) (k₂, c₂) a).mp heq⟩⟩)
      invFun := fun ⟨⟨k₁, k₂⟩, ⟨⟨c₁, c₂⟩, h⟩⟩ =>
        ⟨((k₁, c₁), (k₂, c₂)), by
          rcases h with ⟨a, ha, heq⟩
          exact ⟨a, ha, (signRatio_valHInt_eq_iff (k₁, c₁) (k₂, c₂) a).mpr heq⟩⟩
      left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod 3),
    ZMod.card, card_pair4_eq, pairCount4_q8_q8, popcount3_eq_card]
  rcases hY : Y.card with _ | _ | _ | _ <;> simp

/-- Active sign-row pairs for `valGInt` (`G_m = (E_m ⋊ Q_8)^3 ⋊ C_3`, odd `m`). -/
theorem activePairs_valGInt (Y : Finset (Fin 3)) :
    Nat.card {pq : SignIdx × SignIdx // ∃ a ∈ Y, signRatio valGInt pq.1 a = signRatio valGInt pq.2 a} =
      match Y.card with
      | 0 => 0
      | 1 => 72
      | 2 => 108
      | _ => 128 := by
  -- Split `ZMod 3 × ZMod 3` into the 4 blocks `(k₁ = 0 / k₁ ≠ 0) × (k₂ = 0 / k₂ ≠ 0)`.
  let P (k₁ k₂ : ZMod 3) : ℕ :=
    Nat.card {pq : Fin 4 × Fin 4 // ∃ a ∈ Y,
      (if k₁ = 0 then q8RatioBool pq.1 a else twistRatioBool pq.1 a) =
      (if k₂ = 0 then q8RatioBool pq.2 a else twistRatioBool pq.2 a)}
  have hsum :
      Nat.card {pq : SignIdx × SignIdx // ∃ a ∈ Y, signRatio valGInt pq.1 a = signRatio valGInt pq.2 a} =
      ∑ k₁ : ZMod 3, ∑ k₂ : ZMod 3, P k₁ k₂ := by
    let e1 : {pq : SignIdx × SignIdx // ∃ a ∈ Y, signRatio valGInt pq.1 a = signRatio valGInt pq.2 a} ≃
        Σ p : ZMod 3 × ZMod 3, {pq : Fin 4 × Fin 4 // ∃ a ∈ Y,
          (if p.1 = 0 then q8RatioBool pq.1 a else twistRatioBool pq.1 a) =
          (if p.2 = 0 then q8RatioBool pq.2 a else twistRatioBool pq.2 a)} :=
      { toFun := fun ⟨⟨⟨k₁, c₁⟩, ⟨k₂, c₂⟩⟩, h⟩ =>
          ⟨(k₁, k₂), ⟨(c₁, c₂), by
            rcases h with ⟨a, ha, heq⟩
            exact ⟨a, ha, (signRatio_valGInt_eq_iff (k₁, c₁) (k₂, c₂) a).mp heq⟩⟩⟩
        invFun := fun ⟨⟨k₁, k₂⟩, ⟨⟨c₁, c₂⟩, h⟩⟩ =>
          ⟨((k₁, c₁), (k₂, c₂)), by
            rcases h with ⟨a, ha, heq⟩
            exact ⟨a, ha, (signRatio_valGInt_eq_iff (k₁, c₁) (k₂, c₂) a).mpr heq⟩⟩
        left_inv := fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ => rfl }
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    dsimp only [P]
    rw [Nat.card_eq_fintype_card]
  have hP00 : P 0 0 = pairCount4 q8RatioBool q8RatioBool (decide (0 ∈ Y)) (decide (1 ∈ Y)) (decide (2 ∈ Y)) := by
    simpa only [P, ↓reduceIte] using card_pair4_eq q8RatioBool q8RatioBool Y
  have hP01 : ∀ k : ZMod 3, k ≠ 0 →
      P 0 k = pairCount4 q8RatioBool twistRatioBool (decide (0 ∈ Y)) (decide (1 ∈ Y)) (decide (2 ∈ Y)) := by
    intro k hk
    simpa only [P, hk, ↓reduceIte] using card_pair4_eq q8RatioBool twistRatioBool Y
  have hP10 : ∀ k : ZMod 3, k ≠ 0 →
      P k 0 = pairCount4 twistRatioBool q8RatioBool (decide (0 ∈ Y)) (decide (1 ∈ Y)) (decide (2 ∈ Y)) := by
    intro k hk
    simpa only [P, hk, ↓reduceIte] using card_pair4_eq twistRatioBool q8RatioBool Y
  have hP11 : ∀ k₁ k₂ : ZMod 3, k₁ ≠ 0 → k₂ ≠ 0 →
      P k₁ k₂ = pairCount4 twistRatioBool twistRatioBool (decide (0 ∈ Y)) (decide (1 ∈ Y)) (decide (2 ∈ Y)) := by
    intro k₁ k₂ hk₁ hk₂
    simpa only [P, hk₁, hk₂, ↓reduceIte] using card_pair4_eq twistRatioBool twistRatioBool Y
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  rw [hsum, sum_zmod3]
  simp_rw [sum_zmod3]
  rw [hP00, hP01 1 h10, hP01 2 h20, hP10 1 h10, hP10 2 h20,
    hP11 1 1 h10 h10, hP11 1 2 h10 h20, hP11 2 1 h20 h10, hP11 2 2 h20 h20,
    pairCount4_q8_q8, pairCount4_q8_twist, pairCount4_twist_q8, pairCount4_twist_twist,
    popcount3_eq_card]
  rcases hY : Y.card with _ | _ | _ | _ <;> simp

end TableCounting

/-! ### 3. Exact `|Irr_Y(H)|`, `|Irr_Y(N_{G_m}(P_m))|`, and `|Irr_Y(G_m)|` -/

section ExactCounts

private theorem witnessCoord_mem_four (a : Fin 3) :
    witnessCoord a = qz ∨ witnessCoord a = qi ∨ witnessCoord a = qj ∨ witnessCoord a = qk := by
  fin_cases a
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Exact character count `|Irr_Y(H)|` for EVERY subset `Y ⊆ X` (`Y : Finset (Fin 3)`). -/
theorem card_IrrX_groupH (Y : Finset (Fin 3)) :
    Nat.card (IrrX GroupH (witnessSubH Y)) =
      match Y.card with
      | 0 => 0
      | 1 => 932
      | 2 => 1040
      | _ => 1148 := by
  let S_H : Set (ZMod 3 → FactorB) :=
    {f | ∃ a ∈ Y, f = fun r => (1, if r = 2 then witnessCoord a else qz)}
  have hXeq : witnessSubH Y = {g : GroupH | g.right = 1 ∧ g.left ∈ S_H} := by
    ext g
    constructor
    · rintro ⟨a, haY, rfl⟩
      exact ⟨rfl, a, haY, rfl⟩
    · rintro ⟨hg1, a, haY, hfl⟩
      refine ⟨a, haY, ?_⟩
      apply SemidirectProduct.ext
      · exact hfl
      · exact hg1
  have h3 := three_mul_card_IrrX_wreath3_base factorBMatHom factorBMatHom_orthonormal
    sum_sq_card_factorBBasis S_H
  rw [← hXeq] at h3
  change 3 * Nat.card (IrrX GroupH (witnessSubH Y)) = _ at h3
  have hC : Nat.card {p : Idx15 // ∃ f ∈ S_H,
        Matrix.trace (factorBMatHom p (f 0)) * Matrix.trace (factorBMatHom p (f 1)) *
          Matrix.trace (factorBMatHom p (f 2)) ≠ 0} =
      Nat.card {p : Idx15 // ∃ a ∈ Y, constSumInt valHInt p a ≠ 0} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun p => ?_)
    have h02 : (0 : ZMod 3) ≠ 2 := by decide
    have h12 : (1 : ZMod 3) ≠ 2 := by decide
    constructor
    · rintro ⟨f, ⟨a, haY, rfl⟩, hne⟩
      refine ⟨a, haY, ?_⟩
      simp only [h02, h12, ↓reduceIte, trace_factorBMatHom_one] at hne
      exact_mod_cast hne
    · rintro ⟨a, haY, hne⟩
      refine ⟨fun r => (1, if r = 2 then witnessCoord a else qz), ⟨a, haY, rfl⟩, ?_⟩
      simp only [h02, h12, ↓reduceIte, trace_factorBMatHom_one]
      exact_mod_cast hne
  have hNC : Nat.card {t : NonConstTriple Idx15 // ∃ f ∈ S_H,
        ∑ s : ZMod 3,
          Matrix.trace (factorBMatHom (t.1 0) (f (0 - s))) *
          Matrix.trace (factorBMatHom (t.1 1) (f (1 - s))) *
          Matrix.trace (factorBMatHom (t.1 2) (f (2 - s))) ≠ 0} =
      Nat.card {t : NonConstTriple Idx15 // ∃ a ∈ Y, tripleSumInt valHInt t.1 a ≠ 0} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun t => ?_)
    have hsum_eval : ∀ a : Fin 3,
        (∑ s : ZMod 3,
          Matrix.trace (factorBMatHom (t.1 0) (1, if 0 - s = 2 then witnessCoord a else qz)) *
          Matrix.trace (factorBMatHom (t.1 1) (1, if 1 - s = 2 then witnessCoord a else qz)) *
          Matrix.trace (factorBMatHom (t.1 2) (1, if 2 - s = 2 then witnessCoord a else qz))) =
        (tripleSumInt valHInt t.1 a : ℂ) := by
      intro a
      rw [sum_zmod3]
      rw [show (0 : ZMod 3) - 0 = 0 by decide, show (1 : ZMod 3) - 0 = 1 by decide,
          show (2 : ZMod 3) - 0 = 2 by decide,
          show (0 : ZMod 3) - 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
          show (2 : ZMod 3) - 1 = 1 by decide,
          show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
          show (2 : ZMod 3) - 2 = 0 by decide]
      have h02 : (0 : ZMod 3) ≠ 2 := by decide
      have h12 : (1 : ZMod 3) ≠ 2 := by decide
      simp only [h02, h12, ↓reduceIte, trace_factorBMatHom_one, tripleSumInt]
      push_cast; rfl
    constructor
    · rintro ⟨f, ⟨a, haY, rfl⟩, hne⟩
      refine ⟨a, haY, ?_⟩
      rw [hsum_eval a] at hne
      exact Int.cast_ne_zero.mp hne
    · rintro ⟨a, haY, hne⟩
      refine ⟨fun r => (1, if r = 2 then witnessCoord a else qz), ⟨a, haY, rfl⟩, ?_⟩
      rw [hsum_eval a]
      exact Int.cast_ne_zero.mpr hne
  rw [hC, hNC] at h3
  by_cases hY : Y.Nonempty
  · rw [card_constActive_of_valid validTable_valHInt hY,
        card_nonConstActive_of_valid validTable_valHInt hY,
        activePairs_valHInt Y] at h3
    have hcard_ne : Y.card ≠ 0 := Finset.card_ne_zero.mpr hY
    rcases hYc : Y.card with _ | n
    · exact (hcard_ne hYc).elim
    · rcases n with _ | _ | _ <;> simp only [hYc] at h3 ⊢ <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hY
    subst hY
    have hc0 : Nat.card {p : Idx15 // ∃ a ∈ (∅ : Finset (Fin 3)), constSumInt valHInt p a ≠ 0} = 0 := by
      have : IsEmpty {p : Idx15 // ∃ a ∈ (∅ : Finset (Fin 3)), constSumInt valHInt p a ≠ 0} :=
        ⟨fun ⟨_, _, ha, _⟩ => Finset.notMem_empty _ ha⟩
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    have hnc0 : Nat.card {t : NonConstTriple Idx15 // ∃ a ∈ (∅ : Finset (Fin 3)),
        tripleSumInt valHInt t.1 a ≠ 0} = 0 := by
      have : IsEmpty {t : NonConstTriple Idx15 // ∃ a ∈ (∅ : Finset (Fin 3)),
          tripleSumInt valHInt t.1 a ≠ 0} :=
        ⟨fun ⟨_, _, ha, _⟩ => Finset.notMem_empty _ ha⟩
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    rw [hc0, hnc0] at h3
    simp only [Finset.card_empty]
    omega

/-- Exact character count `|Irr_Y(N_{G_m}(P_m))|` for EVERY `m : ℕ` and EVERY `Y ⊆ X_m`. -/
theorem card_IrrX_normalizer (m : ℕ) (Y : Finset (Fin 3)) :
    Nat.card (IrrX (sylowNormalizer (sylowP m)) (liftToNormalizer (sylowP m) (witnessSubG m Y))) =
      match Y.card with
      | 0 => 0
      | 1 => 932
      | 2 => 1040
      | _ => 1148 := by
  rw [card_IrrX_congr (normalizerPEquiv m), image_normalizerPEquiv_witnessSubG, card_IrrX_groupH]

/-- Exact character count `|Irr_Y(G_m)|` for EVERY odd `m` and EVERY `Y ⊆ X_m`. -/
theorem card_IrrX_groupG (m : ℕ) (hm : Odd m) (Y : Finset (Fin 3)) :
    Nat.card (IrrX (GroupG m) (witnessSubG m Y)) =
      match Y.card with
      | 0 => 0
      | 1 => 932
      | 2 => 1040
      | _ => 1100 := by
  let S_G : Set (ZMod 3 → FactorT m) :=
    {f | ∃ a ∈ Y, f = fun r => SemidirectProduct.inr (if r = 2 then witnessCoord a else qz)}
  have hXeq : witnessSubG m Y = {g : GroupG m | g.right = 1 ∧ g.left ∈ S_G} := by
    ext g
    constructor
    · rintro ⟨a, haY, rfl⟩
      exact ⟨rfl, a, haY, rfl⟩
    · rintro ⟨hg1, a, haY, hfl⟩
      refine ⟨a, haY, ?_⟩
      apply SemidirectProduct.ext
      · exact hfl
      · exact hg1
  have h3 := three_mul_card_IrrX_wreath3_base (factorTMatHom m) (factorTMatHom_orthonormal m)
    (sum_sq_card_factorTBasis m) S_G
  rw [← hXeq] at h3
  change 3 * Nat.card (IrrX (GroupG m) (witnessSubG m Y)) = _ at h3
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have hcoord_ne_one : ∀ (a : Fin 3) (r : ZMod 3),
      (if r = 2 then witnessCoord a else qz) ≠ 1 := by
    intro a r
    split_ifs
    · exact witnessCoord_ne_one a
    · exact qz_ne_one
  -- Reduction of constant active indices from `FactorTIdx m` to `Idx15 = ZMod 3 × Fin 5`.
  have hC : Nat.card {idx : FactorTIdx m // ∃ f ∈ S_G,
        Matrix.trace (factorTMatHom m idx (f 0)) * Matrix.trace (factorTMatHom m idx (f 1)) *
          Matrix.trace (factorTMatHom m idx (f 2)) ≠ 0} =
      Nat.card {p : Idx15 // ∃ a ∈ Y, constSumInt valGInt p a ≠ 0} := by
    let eC : {p : Idx15 // ∃ a ∈ Y, constSumInt valGInt p a ≠ 0} ≃
        {idx : FactorTIdx m // ∃ f ∈ S_G,
          Matrix.trace (factorTMatHom m idx (f 0)) * Matrix.trace (factorTMatHom m idx (f 1)) *
            Matrix.trace (factorTMatHom m idx (f 2)) ≠ 0} :=
      { toFun := fun ⟨p, hp⟩ =>
          ⟨Sum.inl p, by
            rcases hp with ⟨a, haY, hne⟩
            refine ⟨fun r => SemidirectProduct.inr (if r = 2 then witnessCoord a else qz),
              ⟨a, haY, rfl⟩, ?_⟩
            simp only [h02, h12, ↓reduceIte]
            rw [trace_factorTMatHom_inl_witness hm p (Or.inl rfl),
              trace_factorTMatHom_inl_witness hm p (witnessCoord_mem_four a)]
            exact_mod_cast hne⟩
        invFun := fun ⟨idx, hidx⟩ =>
          match idx, hidx with
          | Sum.inl p, hidx =>
              ⟨p, by
                rcases hidx with ⟨f, ⟨a, haY, rfl⟩, hne⟩
                refine ⟨a, haY, ?_⟩
                simp only [h02, h12, ↓reduceIte] at hne
                rw [trace_factorTMatHom_inl_witness hm p (Or.inl rfl),
                  trace_factorTMatHom_inl_witness hm p (witnessCoord_mem_four a)] at hne
                exact_mod_cast hne⟩
          | Sum.inr o, hidx =>
              False.elim (by
                rcases hidx with ⟨f, ⟨a, _, rfl⟩, hne⟩
                have h0 := trace_factorTMatHom_inr_witness m o (hcoord_ne_one a 0)
                simp [h0] at hne)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨idx, hidx⟩ => by
          cases idx with
          | inl p => rfl
          | inr o =>
            rcases hidx with ⟨f, ⟨a, _, rfl⟩, hne⟩
            have h0 := trace_factorTMatHom_inr_witness m o (hcoord_ne_one a 0)
            simp [h0] at hne }
    exact (Nat.card_congr eC).symm
  -- Reduction of nonconstant active triples from `FactorTIdx m` to `Idx15 = ZMod 3 × Fin 5`.
  have hsum_eval : ∀ (t : ZMod 3 → Idx15) (a : Fin 3),
      (∑ s : ZMod 3,
        Matrix.trace (factorTMatHom m (Sum.inl (t 0))
          (SemidirectProduct.inr (if 0 - s = 2 then witnessCoord a else qz))) *
        Matrix.trace (factorTMatHom m (Sum.inl (t 1))
          (SemidirectProduct.inr (if 1 - s = 2 then witnessCoord a else qz))) *
        Matrix.trace (factorTMatHom m (Sum.inl (t 2))
          (SemidirectProduct.inr (if 2 - s = 2 then witnessCoord a else qz)))) =
      (tripleSumInt valGInt t a : ℂ) := by
    intro t a
    rw [sum_zmod3]
    rw [show (0 : ZMod 3) - 0 = 0 by decide, show (1 : ZMod 3) - 0 = 1 by decide,
        show (2 : ZMod 3) - 0 = 2 by decide,
        show (0 : ZMod 3) - 1 = 2 by decide, show (1 : ZMod 3) - 1 = 0 by decide,
        show (2 : ZMod 3) - 1 = 1 by decide,
        show (0 : ZMod 3) - 2 = 1 by decide, show (1 : ZMod 3) - 2 = 2 by decide,
        show (2 : ZMod 3) - 2 = 0 by decide]
    simp only [h02, h12, ↓reduceIte,
      trace_factorTMatHom_inl_witness hm _ (Or.inl rfl),
      trace_factorTMatHom_inl_witness hm _ (witnessCoord_mem_four a), tripleSumInt]
    push_cast; rfl
  have hall_inl : ∀ (t : NonConstTriple (FactorTIdx m)),
      (∃ f ∈ S_G,
        ∑ s : ZMod 3,
          Matrix.trace (factorTMatHom m (t.1 0) (f (0 - s))) *
          Matrix.trace (factorTMatHom m (t.1 1) (f (1 - s))) *
          Matrix.trace (factorTMatHom m (t.1 2) (f (2 - s))) ≠ 0) →
      ∀ r : ZMod 3, ∃ p : Idx15, t.1 r = Sum.inl p := by
    intro t ht r
    cases hr : t.1 r with
    | inl p => exact ⟨p, rfl⟩
    | inr o =>
      exfalso
      rcases ht with ⟨f, ⟨a, _, rfl⟩, hne⟩
      apply hne
      refine Finset.sum_eq_zero fun s _ => ?_
      rcases zmod3_cases r with rfl | rfl | rfl
      · rw [hr, trace_factorTMatHom_inr_witness m o (hcoord_ne_one a _), zero_mul, zero_mul]
      · rw [hr, trace_factorTMatHom_inr_witness m o (hcoord_ne_one a _), mul_zero, zero_mul]
      · rw [hr, trace_factorTMatHom_inr_witness m o (hcoord_ne_one a _), mul_zero]
  have hNC : Nat.card {t : NonConstTriple (FactorTIdx m) // ∃ f ∈ S_G,
        ∑ s : ZMod 3,
          Matrix.trace (factorTMatHom m (t.1 0) (f (0 - s))) *
          Matrix.trace (factorTMatHom m (t.1 1) (f (1 - s))) *
          Matrix.trace (factorTMatHom m (t.1 2) (f (2 - s))) ≠ 0} =
      Nat.card {t : NonConstTriple Idx15 // ∃ a ∈ Y, tripleSumInt valGInt t.1 a ≠ 0} := by
    let eNC : {t : NonConstTriple Idx15 // ∃ a ∈ Y, tripleSumInt valGInt t.1 a ≠ 0} ≃
        {t : NonConstTriple (FactorTIdx m) // ∃ f ∈ S_G,
          ∑ s : ZMod 3,
            Matrix.trace (factorTMatHom m (t.1 0) (f (0 - s))) *
            Matrix.trace (factorTMatHom m (t.1 1) (f (1 - s))) *
            Matrix.trace (factorTMatHom m (t.1 2) (f (2 - s))) ≠ 0} :=
      { toFun := fun ⟨t, ht⟩ =>
          ⟨⟨fun r => Sum.inl (t.1 r), fun ⟨h01, h12⟩ =>
              t.2 ⟨Sum.inl.inj h01, Sum.inl.inj h12⟩⟩, by
            rcases ht with ⟨a, haY, hne⟩
            refine ⟨fun r => SemidirectProduct.inr (if r = 2 then witnessCoord a else qz),
              ⟨a, haY, rfl⟩, ?_⟩
            rw [hsum_eval t.1 a]
            exact Int.cast_ne_zero.mpr hne⟩
        invFun := fun ⟨t, ht⟩ =>
          let p : ZMod 3 → Idx15 := fun r => (hall_inl t ht r).choose
          have hp : ∀ r : ZMod 3, t.1 r = Sum.inl (p r) := fun r => (hall_inl t ht r).choose_spec
          ⟨⟨p, fun ⟨h01, h12⟩ => t.2 ⟨by rw [hp 0, hp 1, h01], by rw [hp 1, hp 2, h12]⟩⟩, by
            rcases ht with ⟨f, ⟨a, haY, rfl⟩, hne⟩
            refine ⟨a, haY, ?_⟩
            rw [hp 0, hp 1, hp 2, hsum_eval p a] at hne
            exact Int.cast_ne_zero.mp hne⟩
        left_inv := fun ⟨t, ht⟩ => by
          apply Subtype.ext; apply Subtype.ext; funext r
          dsimp only
          have ht' : ∃ f ∈ S_G,
              ∑ s : ZMod 3,
                Matrix.trace (factorTMatHom m (Sum.inl (t.1 0)) (f (0 - s))) *
                Matrix.trace (factorTMatHom m (Sum.inl (t.1 1)) (f (1 - s))) *
                Matrix.trace (factorTMatHom m (Sum.inl (t.1 2)) (f (2 - s))) ≠ 0 := by
            rcases ht with ⟨a, haY, hne⟩
            refine ⟨fun r => SemidirectProduct.inr (if r = 2 then witnessCoord a else qz),
              ⟨a, haY, rfl⟩, ?_⟩
            rw [hsum_eval t.1 a]
            exact Int.cast_ne_zero.mpr hne
          exact Sum.inl.inj
            (hall_inl ⟨fun r => Sum.inl (t.1 r), fun ⟨h01, h12⟩ =>
              t.2 ⟨Sum.inl.inj h01, Sum.inl.inj h12⟩⟩ ht' r).choose_spec.symm
        right_inv := fun ⟨t, ht⟩ => by
          apply Subtype.ext; apply Subtype.ext; funext r
          exact (hall_inl t ht r).choose_spec.symm }
    exact (Nat.card_congr eNC).symm
  rw [hC, hNC] at h3
  by_cases hY : Y.Nonempty
  · rw [card_constActive_of_valid validTable_valGInt hY,
        card_nonConstActive_of_valid validTable_valGInt hY,
        activePairs_valGInt Y] at h3
    have hcard_ne : Y.card ≠ 0 := Finset.card_ne_zero.mpr hY
    rcases hYc : Y.card with _ | n
    · exact (hcard_ne hYc).elim
    · rcases n with _ | _ | _ <;> simp only [hYc] at h3 ⊢ <;> omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hY
    subst hY
    have hc0 : Nat.card {p : Idx15 // ∃ a ∈ (∅ : Finset (Fin 3)), constSumInt valGInt p a ≠ 0} = 0 := by
      have : IsEmpty {p : Idx15 // ∃ a ∈ (∅ : Finset (Fin 3)), constSumInt valGInt p a ≠ 0} :=
        ⟨fun ⟨_, _, ha, _⟩ => Finset.notMem_empty _ ha⟩
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    have hnc0 : Nat.card {t : NonConstTriple Idx15 // ∃ a ∈ (∅ : Finset (Fin 3)),
        tripleSumInt valGInt t.1 a ≠ 0} = 0 := by
      have : IsEmpty {t : NonConstTriple Idx15 // ∃ a ∈ (∅ : Finset (Fin 3)),
          tripleSumInt valGInt t.1 a ≠ 0} :=
        ⟨fun ⟨_, _, ha, _⟩ => Finset.notMem_empty _ ha⟩
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
    rw [hc0, hnc0] at h3
    simp only [Finset.card_empty]
    omega

/-- Full 3-element witness count in `G_m`: `|Irr_X(G_m)| = 1100` for every odd `m`. -/
theorem card_IrrX_groupG_full (m : ℕ) (hm : Odd m) :
    Nat.card (IrrX (GroupG m) (witnessSetG m)) = 1100 := by
  have h := card_IrrX_groupG m hm Finset.univ
  simpa [witnessSetG] using h

/-- Full 3-element witness count in `N_{G_m}(P_m)`: `|Irr_X(N_{G_m}(P_m))| = 1148` for every `m`. -/
theorem card_IrrX_normalizer_full (m : ℕ) :
    Nat.card (IrrX (sylowNormalizer (sylowP m)) (liftToNormalizer (sylowP m) (witnessSetG m))) = 1148 := by
  have h := card_IrrX_normalizer m Finset.univ
  simpa [witnessSetG] using h

end ExactCounts

/-! ### 4. Headline Theorems: Infinite Solvable Counterexample and Disproof of Conjectures 2.4 & 2.5 -/

/-- **Theorem 1 (Infinite Solvable Counterexample to Moretó Conjectures 2.4 & 2.5)**:
For every odd integer `m ≥ 1`, `G_m = (E_m ⋊ Q_8)^3 ⋊ C_3` is a finite solvable group of order
`3 * (8 * 3^(2m+1))^3` with a non-normal Sylow 2-subgroup `P_m ≅ Q_8^3` and a 3-element set
`X_m = {(z,z,i), (z,z,j), (z,z,k)} ⊆ P_m` of picky 2-elements such that:
- For every proper subset `Y ⊂ X_m`, `|Irr_Y(G_m)| = |Irr_Y(N_{G_m}(P_m))|` (`0, 932, 1040`).
- For the full set `X_m`, `|Irr_{X_m}(G_m)| = 1100 ≠ 1148 = |Irr_{X_m}(N_{G_m}(P_m))|`. -/
theorem theorem1_moreto_counterexample (m : ℕ) (hm : Odd m) :
    Group.IsSolvable (GroupG m) ∧
    Fintype.card (GroupG m) = 3 * (8 * 3 ^ (2 * m + 1)) ^ 3 ∧
    ¬ (sylowP m : Subgroup (GroupG m)).Normal ∧
    Nat.card (witnessSetG m) = 3 ∧
    (∀ x ∈ witnessSetG m, IsPicky 2 (sylowP m) x) ∧
    (∀ Y : Finset (Fin 3), Y.card < 3 →
      Nat.card (IrrX (GroupG m) (witnessSubG m Y)) =
        Nat.card (IrrX (sylowNormalizer (sylowP m)) (liftToNormalizer (sylowP m) (witnessSubG m Y)))) ∧
    Nat.card (IrrX (GroupG m) (witnessSetG m)) = 1100 ∧
    Nat.card (IrrX (sylowNormalizer (sylowP m)) (liftToNormalizer (sylowP m) (witnessSetG m))) = 1148 := by
  have hm_pos : 0 < m := by
    rcases hm with ⟨k, rfl⟩; omega
  refine ⟨inferInstance, card_groupG m, sylowP_not_normal m hm_pos, card_witnessSetG m,
    witnessSubG_isPicky m Finset.univ, ?_, card_IrrX_groupG_full m hm, card_IrrX_normalizer_full m⟩
  intro Y hY
  rw [card_IrrX_groupG m hm Y, card_IrrX_normalizer m Y]
  rcases hYc : Y.card with _ | _ | _ | _
  · rfl
  · rfl
  · rfl
  · omega

/-- Infinitely many pairwise non-isomorphic finite solvable counterexamples `G_{2k+1}` (`k : ℕ`). -/
theorem infinite_solvable_counterexamples :
    (∀ k : ℕ, Group.IsSolvable (GroupG (2 * k + 1))) ∧
    (∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → IsEmpty (GroupG (2 * k₁ + 1) ≃* GroupG (2 * k₂ + 1))) ∧
    (∀ k : ℕ,
      (∀ x ∈ witnessSetG (2 * k + 1), IsPicky 2 (sylowP (2 * k + 1)) x) ∧
      Nat.card (IrrX (GroupG (2 * k + 1)) (witnessSetG (2 * k + 1))) ≠
        Nat.card (IrrX (sylowNormalizer (sylowP (2 * k + 1)))
          (liftToNormalizer (sylowP (2 * k + 1)) (witnessSetG (2 * k + 1))))) := by
  refine ⟨fun _ => inferInstance, ?_, ?_⟩
  · intro k₁ k₂ hne
    exact groupG_non_isomorphic (by omega)
  · intro k
    have hodd : Odd (2 * k + 1) := ⟨k, rfl⟩
    refine ⟨witnessSubG_isPicky (2 * k + 1) Finset.univ, ?_⟩
    rw [card_IrrX_groupG_full (2 * k + 1) hodd, card_IrrX_normalizer_full (2 * k + 1)]
    norm_num

/-- **Disproof of Moretó's Conjecture 2.4 for Solvable Groups** (`arXiv:2605.11988v3`, p. 7). -/
theorem not_moretoConjecture24_solvable : ¬ MoretoConjecture24_solvable := by
  intro hconj
  have hodd : Odd 1 := ⟨0, rfl⟩
  have heq := hconj (GroupG 1) 2 (sylowP 1) (witnessSetG 1)
    (witnessSubG_isPicky 1 Finset.univ)
  rw [card_IrrX_groupG_full 1 hodd, card_IrrX_normalizer_full 1] at heq
  omega

/-- **Disproof of Moretó's Conjecture 2.4** (`arXiv:2605.11988v3`, p. 7). -/
theorem not_moretoConjecture24 : ¬ MoretoConjecture24 :=
  fun h => not_moretoConjecture24_solvable (moretoConjecture24_imp_solvable h)

/-- **Disproof of Moretó's Conjecture 2.5** (`arXiv:2605.11988v3`, p. 7). -/
theorem not_moretoConjecture25 : ¬ MoretoConjecture25 :=
  fun h => not_moretoConjecture24 (moretoConjecture25_imp_24 h)

end MoretoPicky
