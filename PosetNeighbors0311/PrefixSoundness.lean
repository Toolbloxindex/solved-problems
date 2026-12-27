module

public import PosetNeighbors0311.PrefixEngine

@[expose] public section

namespace PosetNeighbors0311

open scoped BigOperators

/-!
# Combinatorial Exterior-Fiber Soundness and Real-Valued Prefix Theorems

Connects `checkRowCert_applySteps_pos` from `PrefixEngine.lean` to actual finite posets `P`:
1. `bitmaskOf` bitmask constructor and properties.
2. `PrefixMatches`, `predMask`, `isBonusExt` (and `rank f x_2 ≤ 3`), `extScore`, and
   exterior linear extension restriction `restrictExt : LinExt P → LinExt (Exterior σ a)`.
3. Exact DP state `ValidPartial p t R j` and `dpVec spec t R`, proving the unified
   one-element peeling identity `vecPlace_dpVec`, `dpVec_init`, `dpVec_KOp_iterate`,
   and `dpVec_vecFilter`.
4. Deadline ordering `steps` for any nonempty exterior linear extension `e_ext`, proving
   `ValidDeadlinePath p r 0 steps` under `hrestr` and the exact fiber bijection
   `{f : LinExt P // restrictExt σ a f = e_ext} ≃ ValidPartial ... (fullMask a)`.
5. Real-valued expectation theorems `prefix_cert_x`, `prefix_cert_m`, `prefix_cert_h4`,
   `prefix_cert_h6`, `prefix_cert_b`, `prefix_cert_d` used in `TheoremMain.lean`.
-/

section BitmaskOf

/-- Bitmask encoding a decidable predicate `Q` on `Fin a`. -/
def bitmaskOf (a : ℕ) (Q : Fin a → Prop) [DecidablePred Q] : ℕ :=
  ∑ i : Fin a, if Q i then 2 ^ i.val else 0

lemma bitmaskOf_lt (a : ℕ) (Q : Fin a → Prop) [DecidablePred Q] : bitmaskOf a Q < 2 ^ a := by
  induction a with
  | zero => simp [bitmaskOf]
  | succ n ih =>
    unfold bitmaskOf
    rw [Fin.sum_univ_castSucc]
    have hprev : (∑ i : Fin n, if Q i.castSucc then 2 ^ i.castSucc.val else 0) < 2 ^ n :=
      ih (fun i => Q i.castSucc)
    have hlast : (if Q (Fin.last n) then 2 ^ (Fin.last n).val else 0) ≤ 2 ^ n := by
      split_ifs <;> simp
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

lemma hasBit_of_lt_two_pow {m k : ℕ} (h : m < 2 ^ k) : hasBit m k = false := by
  change Nat.beq (m / 2 ^ k % 2) 1 = false
  rw [Nat.div_eq_of_lt h]
  rfl

lemma hasBit_bitmaskOf (a : ℕ) (Q : Fin a → Prop) [DecidablePred Q] (k : ℕ) :
    hasBit (bitmaskOf a Q) k = true ↔ ∃ hk : k < a, Q ⟨k, hk⟩ := by
  induction a with
  | zero => simp [bitmaskOf, hasBit_zero]
  | succ n ih =>
    unfold bitmaskOf
    rw [Fin.sum_univ_castSucc]
    set s := ∑ i : Fin n, if Q i.castSucc then 2 ^ i.castSucc.val else 0
    have hs_lt : s < 2 ^ n := bitmaskOf_lt n (fun i => Q i.castSucc)
    have hs_bit : hasBit s k = true ↔ ∃ hk : k < n, Q ⟨k, by omega⟩ := by
      change hasBit (bitmaskOf n fun i => Q i.castSucc) k = true ↔ _
      simpa [Fin.castSucc] using ih (fun i => Q i.castSucc)
    have hs_n : hasBit s n = false := hasBit_of_lt_two_pow hs_lt
    by_cases hlast : Q (Fin.last n)
    · simp only [hlast, ↓reduceIte, Fin.val_last]
      rw [hasBit_add_two_pow hs_n, Bool.or_eq_true, decide_eq_true_eq, hs_bit]
      constructor
      · rintro (⟨hk, hq⟩ | rfl)
        · exact ⟨by omega, hq⟩
        · exact ⟨by omega, hlast⟩
      · rintro ⟨hk, hq⟩
        by_cases hkn : k = n
        · right; exact hkn
        · left; exact ⟨by omega, hq⟩
    · simp only [hlast, ↓reduceIte, add_zero, hs_bit]
      constructor
      · rintro ⟨hk, hq⟩; exact ⟨by omega, hq⟩
      · rintro ⟨hk, hq⟩
        by_cases hkn : k = n
        · subst hkn; exact (hlast hq).elim
        · exact ⟨by omega, hq⟩

lemma bitmaskOf_congr {a : ℕ} {Q R : Fin a → Prop} [DecidablePred Q] [DecidablePred R]
    (h : ∀ i, Q i ↔ R i) : bitmaskOf a Q = bitmaskOf a R := by
  unfold bitmaskOf
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hq : Q i
  · simp [hq, (h i).mp hq]
  · have hnr : ¬ R i := fun hr => hq ((h i).mpr hr)
    simp [hq, hnr]

lemma bitmaskOf_eq_of_hasBit {a m : ℕ} {Q : Fin a → Prop} [DecidablePred Q]
    (hbound : ∀ k, hasBit m k = true → k < a)
    (hiff : ∀ i : Fin a, Q i ↔ hasBit m i.val = true) :
    bitmaskOf a Q = m := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← hasBit_eq_testBit, ← hasBit_eq_testBit]
  apply Bool.eq_iff_iff.mpr
  rw [hasBit_bitmaskOf]
  constructor
  · rintro ⟨hk, hq⟩; exact (hiff ⟨k, hk⟩).mp hq
  · intro hm; exact ⟨hbound k hm, (hiff ⟨k, hbound k hm⟩).mpr hm⟩

lemma bitmaskOf_add_singleton {a : ℕ} {Q Q' : Fin a → Prop} [DecidablePred Q] [DecidablePred Q']
    {i₀ : Fin a} (hnot : ¬ Q i₀) (hiff : ∀ i, Q' i ↔ Q i ∨ i = i₀) :
    bitmaskOf a Q' = bitmaskOf a Q + 2 ^ i₀.val := by
  have hbnot : hasBit (bitmaskOf a Q) i₀.val = false := by
    cases h : hasBit (bitmaskOf a Q) i₀.val
    · rfl
    · exfalso; obtain ⟨_, hq⟩ := (hasBit_bitmaskOf a Q i₀.val).mp h; exact hnot hq
  apply Nat.eq_of_testBit_eq
  intro k
  rw [← hasBit_eq_testBit, ← hasBit_eq_testBit, hasBit_add_two_pow hbnot]
  apply Bool.eq_iff_iff.mpr
  rw [hasBit_bitmaskOf, Bool.or_eq_true, hasBit_bitmaskOf, decide_eq_true_eq]
  constructor
  · rintro ⟨hk, hq'⟩
    rcases (hiff ⟨k, hk⟩).mp hq' with hq | heq
    · left; exact ⟨hk, hq⟩
    · right; exact congrArg Fin.val heq
  · rintro (⟨hk, hq⟩ | rfl)
    · exact ⟨hk, (hiff ⟨k, hk⟩).mpr (Or.inl hq)⟩
    · exact ⟨i₀.isLt, (hiff i₀).mpr (Or.inr rfl)⟩

lemma popcount_bitmaskOf (a : ℕ) (Q : Fin a → Prop) [DecidablePred Q] :
    popcount a (bitmaskOf a Q) = (Finset.univ.filter Q).card := by
  rw [popcount_eq_card]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hasBit_bitmaskOf]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩

end BitmaskOf

section DPModel

/-! ## 1. Abstract Partial-Placement DP State `ValidPartial` and `dpVec` -/

/-- Partial placement of the named elements in ideal mask `j` across exterior slots `0, ..., t`,
    satisfying the slot-deadline requirements `R : ℕ → ℕ`. -/
structure ValidPartial (p : List ℕ) (t : ℕ) (R : ℕ → ℕ) (j : ℕ) where
  ord : {i : Fin p.length // hasBit j i.val = true} ≃ Fin (popcount p.length j)
  ord_resp : ∀ u v : {i : Fin p.length // hasBit j i.val = true},
    hasBit (getNat p v.1.val) u.1.val = true → ord u < ord v
  slot : {i : Fin p.length // hasBit j i.val = true} → Fin (t + 1)
  slot_mono : ∀ u v : {i : Fin p.length // hasBit j i.val = true},
    ord u ≤ ord v → slot u ≤ slot v
  req_sat : ∀ s ≤ t, ∀ i : Fin p.length, hasBit (R s) i.val = true →
    ∃ hi : hasBit j i.val = true, (slot ⟨i, hi⟩).val ≤ s

lemma ValidPartial.ext {p : List ℕ} {t : ℕ} {R : ℕ → ℕ} {j : ℕ}
    {x y : ValidPartial p t R j} (h1 : x.ord = y.ord) (h2 : x.slot = y.slot) : x = y := by
  cases x; cases y; congr

noncomputable instance instFintypeValidPartial (p : List ℕ) (t : ℕ) (R : ℕ → ℕ) (j : ℕ) :
    Fintype (ValidPartial p t R j) := by
  classical
  refine Fintype.ofInjective
    (fun x : ValidPartial p t R j => (x.ord, x.slot))
    (fun x y h => ValidPartial.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)

/-- Exact integer score of a partial placement `x : ValidPartial spec.p t R j`. -/
noncomputable def partScore (spec : ScoreSpec) (t j : ℕ) {R : ℕ → ℕ}
    (x : ValidPartial spec.p t R j) : ℤ := by
  classical
  let a := spec.p.length
  exact spec.base
    + (∑ u : {i : Fin a // hasBit j i.val = true},
        getInt spec.ranks u.1.val * ((x.ord u).val + 1 + (x.slot u).val : ℤ))
    + (∑ u : {i : Fin a // hasBit j i.val = true},
        if h : 0 < u.1.val then
          if ∀ hu' : hasBit j (u.1.val - 1) = true,
              x.ord u < x.ord ⟨⟨u.1.val - 1, by omega⟩, hu'⟩ then
            getInt spec.votes (u.1.val - 1)
          else 0
        else 0)
    + (if ∃ h1 : 1 < a, ∃ hj1 : hasBit j 1 = true,
          (x.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
          (let bm := bitmaskOf a fun k =>
              ∃ hjk : hasBit j k.val = true, x.ord ⟨k, hjk⟩ < x.ord ⟨⟨1, h1⟩, hj1⟩
           bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)
       then spec.bonus else 0)
    + (t : ℤ) * remainingRank spec j

/-- Exact DP state vector `(count, scoreSum)` at exterior slot `t` and requirements `R`. -/
noncomputable def dpVec (spec : ScoreSpec) (t : ℕ) (R : ℕ → ℕ) : Vec := by
  classical
  exact fun j =>
    if IsMaskIdeal spec.p j then
      ((Fintype.card (ValidPartial spec.p t R j) : ℤ),
       ∑ x : ValidPartial spec.p t R j, partScore spec t j x)
    else (0, 0)

/-- Partial placements at slot `t` with NO element placed in slot `t` itself (`∀ u, slot u < t`). -/
abbrev ValidOld (p : List ℕ) (t : ℕ) (R : ℕ → ℕ) (j : ℕ) :=
  { x : ValidPartial p t R j // ∀ u, (x.slot u).val < t }

noncomputable def dpVecOld (spec : ScoreSpec) (t : ℕ) (R : ℕ → ℕ) : Vec := by
  classical
  exact fun j =>
    if IsMaskIdeal spec.p j then
      ((Fintype.card (ValidOld spec.p t R j) : ℤ),
       ∑ x : ValidOld spec.p t R j, partScore spec t j x.1)
    else (0, 0)

lemma remainingRank_eq_sum (spec : ScoreSpec) (j : ℕ) :
    remainingRank spec j =
      ∑ i : Fin spec.p.length, if hasBit j i.val = true then 0 else getInt spec.ranks i.val := by
  have haux : ∀ k : ℕ, ∀ acc : ℤ,
      (List.range k).foldl
        (fun acc i => match hasBit j i with | true => acc | false => Int.add acc (getInt spec.ranks i)) acc =
      acc + ∑ i ∈ Finset.range k, if hasBit j i = true then 0 else getInt spec.ranks i := by
    intro k
    induction k with
    | zero => intro acc; simp
    | succ k ih =>
      intro acc
      rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]
      simp only [List.foldl_cons, List.foldl_nil]
      cases hb : hasBit j k
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_def]; ring
      · simp
  have hrem : remainingRank spec j =
      ∑ i ∈ Finset.range spec.p.length, if hasBit j i = true then 0 else getInt spec.ranks i := by
    change (List.range spec.p.length).foldl
      (fun acc i => match hasBit j i with | true => acc | false => Int.add acc (getInt spec.ranks i)) 0 = _
    rw [haux spec.p.length 0, zero_add]
  rw [hrem]
  refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun i _ => ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩)
    (fun _ _ => rfl)

lemma remainingRank_add_two_pow (spec : ScoreSpec) {j i : ℕ}
    (hia : i < spec.p.length) (hnot : hasBit j i = false) :
    remainingRank spec (j + 2 ^ i) = remainingRank spec j - getInt spec.ranks i := by
  rw [remainingRank_eq_sum, remainingRank_eq_sum]
  let i0 : Fin spec.p.length := ⟨i, hia⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have hrest : ∑ x ∈ Finset.univ.erase i0,
        (if hasBit (j + 2 ^ i) x.val = true then (0 : ℤ) else getInt spec.ranks x.val) =
      ∑ x ∈ Finset.univ.erase i0,
        (if hasBit j x.val = true then (0 : ℤ) else getInt spec.ranks x.val) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hne : x.val ≠ i := fun h => (Finset.mem_erase.mp hx).1 (Fin.ext h)
    simp [hasBit_add_two_pow hnot, hne]
  rw [hrest]
  have hi_in : hasBit (j + 2 ^ i) i = true := by simp [hasBit_add_two_pow hnot]
  simp only [i0, hi_in, ↓reduceIte, hnot, Bool.false_eq_true]
  ring

lemma remainingRank_fullMask (spec : ScoreSpec) :
    remainingRank spec (fullMask spec.p.length) = 0 := by
  rw [remainingRank_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [hasBit_fullMask, i.isLt]

/-- Extend a partial placement `y` on ideal `j` by appending valid move `i ∈ validMoves p j`
    at the very end of `ord` and in slot `t`. -/
def extendPartial {p : List ℕ} {t : ℕ} {R : ℕ → ℕ} {j i : ℕ}
    (hj : IsMaskIdeal p j) (hi : i ∈ validMoves p j) (y : ValidPartial p t R j) :
    ValidPartial p t R (j + 2 ^ i) := by
  have hi_parts : i < p.length ∧ hasBit j i = false ∧ submask p.length (getNat p i) j = true := by
    unfold validMoves at hi
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hi
    exact ⟨hi.1, hi.2.1, hi.2.2⟩
  rcases hi_parts with ⟨hia, hnot, hsub⟩
  let a := p.length
  have hpop : popcount a (j + 2 ^ i) = popcount a j + 1 :=
    popcount_add_two_pow hia hnot
  let S := {u : Fin a // hasBit j u.val = true}
  let S' := {u : Fin a // hasBit (j + 2 ^ i) u.val = true}
  let eS : S' ≃ Option S :=
    { toFun := fun u =>
        if h : u.1.val = i then none
        else some ⟨u.1, by
          have hu := u.2; rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hu
          exact hu.resolve_right h⟩
      invFun := fun o =>
        match o with
        | none => ⟨⟨i, hia⟩, by simp [hasBit_add_two_pow hnot]⟩
        | some u => ⟨u.1, by rw [hasBit_add_two_pow hnot, u.2]; rfl⟩
      left_inv := fun u => by
        by_cases h : u.1.val = i
        · simp only [h, ↓reduceDIte]; ext; exact h.symm
        · simp [h]
      right_inv := fun o => by
        cases o with
        | none => simp
        | some u =>
          have hne : u.1.val ≠ i := fun h => by
            have hu2 := u.2; rw [h, hnot] at hu2; exact Bool.false_ne_true hu2
          simp [hne] }
  let eF : Option (Fin (popcount a j)) ≃ Fin (popcount a (j + 2 ^ i)) :=
    { toFun := fun o =>
        match o with
        | none => ⟨popcount a j, by omega⟩
        | some k => ⟨k.val, by omega⟩
      invFun := fun k =>
        if h : k.val < popcount a j then some ⟨k.val, h⟩ else none
      left_inv := fun o => by
        cases o with
        | none => simp
        | some k => simp [k.isLt]
      right_inv := fun k => by
        by_cases h : k.val < popcount a j
        · simp [h]
        · have heq : k.val = popcount a j := by have := k.isLt; omega
          simp only [h, ↓reduceDIte]; exact Fin.ext heq.symm }
  let ord' : S' ≃ Fin (popcount a (j + 2 ^ i)) :=
    (eS.trans (Equiv.optionCongr y.ord)).trans eF
  let slot' : S' → Fin (t + 1) := fun u =>
    if h : u.1.val = i then ⟨t, Nat.lt_succ_self t⟩
    else y.slot ⟨u.1, by
      have hu := u.2; rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hu
      exact hu.resolve_right h⟩
  have hord'_val : ∀ u : S',
      (ord' u).val =
        if h : u.1.val = i then popcount a j
        else (y.ord ⟨u.1, by
          have hu := u.2; rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hu
          exact hu.resolve_right h⟩).val := fun u => by
    by_cases h : u.1.val = i <;> simp [ord', eS, eF, h]
  refine
    { ord := ord'
      ord_resp := fun u v huv => by
        rw [Fin.lt_def, hord'_val u, hord'_val v]
        by_cases hv : v.1.val = i
        · simp only [hv, ↓reduceDIte]
          by_cases hu : u.1.val = i
          · exfalso
            rw [hv] at huv
            have := (submask_iff a (getNat p i) j).mp hsub u.1.val u.1.isLt huv
            rw [hu, hnot] at this; simp at this
          · simp only [hu, ↓reduceDIte]
            exact (y.ord _).isLt
        · simp only [hv, ↓reduceDIte]
          have hvj : hasBit j v.1.val = true := by
            have := v.2; rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at this
            exact this.resolve_right hv
          have huj : hasBit j u.1.val = true :=
            (submask_iff a (getNat p v.1.val) j).mp (hj.2 v.1.val v.1.isLt hvj) u.1.val u.1.isLt huv
          have hu : u.1.val ≠ i := fun h => by rw [h, hnot] at huj; simp at huj
          simp only [hu, ↓reduceDIte]
          exact Fin.lt_def.mp (y.ord_resp ⟨u.1, huj⟩ ⟨v.1, hvj⟩ huv)
      slot := slot'
      slot_mono := fun u v huv => by
        rw [Fin.le_def] at huv ⊢
        rw [hord'_val u, hord'_val v] at huv
        by_cases hv : v.1.val = i
        · simp only [slot', hv, ↓reduceDIte]; exact Nat.lt_succ_iff.mp (slot' u).isLt
        · by_cases hu : u.1.val = i
          · simp only [hu, hv, ↓reduceDIte] at huv
            have hv_j : hasBit j v.1.val = true := by
              have h' := v.2; rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at h'
              exact h'.resolve_right hv
            exact absurd (lt_of_le_of_lt huv (y.ord ⟨v.1, hv_j⟩).isLt) (lt_irrefl _)
          · simp only [hu, hv, ↓reduceDIte] at huv
            simp only [slot', hu, hv, ↓reduceDIte]
            have hu_j : hasBit j u.1.val = true := by
              have h' := u.2; rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at h'
              exact h'.resolve_right hu
            have hv_j : hasBit j v.1.val = true := by
              have h' := v.2; rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at h'
              exact h'.resolve_right hv
            exact Fin.le_def.mp (y.slot_mono ⟨u.1, hu_j⟩ ⟨v.1, hv_j⟩ (Fin.le_def.mpr huv))
      req_sat := fun s hst r hr => by
        obtain ⟨hrj, hrs⟩ := y.req_sat s hst r hr
        have hne : r.val ≠ i := fun h => by rw [h, hnot] at hrj; simp at hrj
        refine ⟨by rw [hasBit_add_two_pow hnot, hrj]; rfl, ?_⟩
        simp only [slot', hne, ↓reduceDIte]
        exact hrs }

/-- Exact score increment of `extendPartial` equals `moveWeight spec (t == 0) j i`! -/
lemma partScore_extendPartial (spec : ScoreSpec) {t : ℕ} {R : ℕ → ℕ} {j i : ℕ}
    (hj : IsMaskIdeal spec.p j) (hi : i ∈ validMoves spec.p j)
    (y : ValidPartial spec.p t R j) :
    partScore spec t (j + 2 ^ i) (extendPartial hj hi y) =
      partScore spec t j y + moveWeight spec (t == 0) j i := by
  classical
  have hi_parts : i < spec.p.length ∧ hasBit j i = false := by
    unfold validMoves at hi
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hi
    exact ⟨hi.1, hi.2.1⟩
  rcases hi_parts with ⟨hia, hnot⟩
  let a := spec.p.length
  let x := extendPartial hj hi y
  have hord_eq : ∀ (u : {k : Fin a // hasBit (j + 2 ^ i) k.val = true}),
      (x.ord u).val =
        if h : u.1.val = i then popcount a j
        else (y.ord ⟨u.1, (Bool.or_eq_true _ _ |>.mp (by rw [← hasBit_add_two_pow hnot]; exact u.2)).resolve_right (by simpa using h)⟩).val := fun u => by
    dsimp only [x, extendPartial]
    by_cases h : u.1.val = i
    · simp only [h, ↓reduceDIte, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.optionCongr_apply, Option.map_none]; rfl
    · simp only [h, ↓reduceDIte, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.optionCongr_apply, Option.map_some]
  have hslot_eq : ∀ (u : {k : Fin a // hasBit (j + 2 ^ i) k.val = true}),
      (x.slot u).val =
        if h : u.1.val = i then t
        else (y.slot ⟨u.1, (Bool.or_eq_true _ _ |>.mp (by rw [← hasBit_add_two_pow hnot]; exact u.2)).resolve_right (by simpa using h)⟩).val := fun u => by
    dsimp only [x, extendPartial]
    by_cases h : u.1.val = i <;> simp [h]
  let iSub : {k : Fin a // hasBit (j + 2 ^ i) k.val = true} := ⟨⟨i, hia⟩, by simp [hasBit_add_two_pow hnot]⟩
  -- 1. Rank sum split:
  have hrank_sum :
      (∑ u : {k : Fin a // hasBit (j + 2 ^ i) k.val = true},
        getInt spec.ranks u.1.val * ((x.ord u).val + 1 + (x.slot u).val : ℤ)) =
      (∑ u : {k : Fin a // hasBit j k.val = true},
        getInt spec.ranks u.1.val * ((y.ord u).val + 1 + (y.slot u).val : ℤ)) +
        getInt spec.ranks i * ((popcount a j : ℤ) + 1 + (t : ℤ)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iSub), add_comm]
    congr 1
    · refine Finset.sum_bij (fun u hu => ⟨u.1, by
          have hne : u.1.val ≠ i := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext (Fin.ext h))
          have hu2 := u.2; rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hu2
          exact hu2.resolve_right hne⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun u1 _ u2 _ h => Subtype.ext (congrArg (Subtype.val : {k : Fin a // hasBit j k.val = true} → Fin a) h))
        (fun u _ => ⟨⟨u.1, by rw [hasBit_add_two_pow hnot, u.2]; rfl⟩,
          Finset.mem_erase.mpr ⟨fun h => by
            have heq : u.1.val = i := congrArg (fun z => z.1.val) h
            have hu2 := u.2; rw [heq, hnot] at hu2; exact Bool.false_ne_true hu2, Finset.mem_univ _⟩, rfl⟩)
        (fun u hu => by
          have hne : u.1.val ≠ i := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext (Fin.ext h))
          simp [hord_eq u, hslot_eq u, hne])
    · simp [iSub, hord_eq, hslot_eq]
  -- 2. Vote sum split:
  have hvote_sum :
      (∑ u : {k : Fin a // hasBit (j + 2 ^ i) k.val = true},
        if h : 0 < u.1.val then
          if ∀ hu' : hasBit (j + 2 ^ i) (u.1.val - 1) = true,
              x.ord u < x.ord ⟨⟨u.1.val - 1, by omega⟩, hu'⟩ then
            getInt spec.votes (u.1.val - 1)
          else 0
        else 0) =
      (∑ u : {k : Fin a // hasBit j k.val = true},
        if h : 0 < u.1.val then
          if ∀ hu' : hasBit j (u.1.val - 1) = true,
              y.ord u < y.ord ⟨⟨u.1.val - 1, by omega⟩, hu'⟩ then
            getInt spec.votes (u.1.val - 1)
          else 0
        else 0) +
      (if Nat.ble 1 i && !hasBit j (i - 1) then getInt spec.votes (i - 1) else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iSub), add_comm]
    congr 1
    · refine Finset.sum_bij (fun u hu => ⟨u.1, by
          have hne : u.1.val ≠ i := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext (Fin.ext h))
          have hu2 := u.2; rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hu2
          exact hu2.resolve_right hne⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun u1 _ u2 _ h => Subtype.ext (congrArg (Subtype.val : {k : Fin a // hasBit j k.val = true} → Fin a) h))
        (fun u _ => ⟨⟨u.1, by rw [hasBit_add_two_pow hnot, u.2]; rfl⟩,
          Finset.mem_erase.mpr ⟨fun h => by
            have heq : u.1.val = i := congrArg (fun z => z.1.val) h
            have hu2 := u.2; rw [heq, hnot] at hu2; exact Bool.false_ne_true hu2, Finset.mem_univ _⟩, rfl⟩)
        (fun u hu => by
          have hne : u.1.val ≠ i := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext (Fin.ext h))
          by_cases hpos : 0 < u.1.val
          · simp only [hpos, ↓reduceDIte]
            congr 1
            apply propext
            by_cases hprev_i : u.1.val - 1 = i
            · constructor
              · intro _ hu'
                rw [hprev_i, hnot] at hu'; simp at hu'
              · intro _ hu'
                rw [Fin.lt_def, hord_eq u, hord_eq]
                simp only [hne, hprev_i, ↓reduceDIte]
                exact (y.ord _).isLt
            · constructor
              · intro h hu'
                have hu'' : hasBit (j + 2 ^ i) (u.1.val - 1) = true := by
                  rw [hasBit_add_two_pow hnot, hu']; rfl
                have hlt := Fin.lt_def.mp (h hu'')
                rw [hord_eq u, hord_eq] at hlt
                simp only [hne, hprev_i, ↓reduceDIte] at hlt
                exact Fin.lt_def.mpr hlt
              · intro h hu'
                have hu'' : hasBit j (u.1.val - 1) = true := by
                  rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hu'
                  exact hu'.resolve_right hprev_i
                rw [Fin.lt_def, hord_eq u, hord_eq]
                simp only [hne, hprev_i, ↓reduceDIte]
                exact Fin.lt_def.mp (h hu'')
          · simp [hpos])
    · by_cases hi_pos : 0 < i
      · have hble : Nat.ble 1 i = true := Nat.ble_eq.mpr hi_pos
        simp only [iSub, hi_pos, ↓reduceDIte, hble, Bool.true_and]
        have hprev_ne : i - 1 ≠ i := by omega
        by_cases hb : hasBit j (i - 1) = true
        · have hb' : hasBit (j + 2 ^ i) (i - 1) = true := by rw [hasBit_add_two_pow hnot, hb]; rfl
          have hnot_all : ¬ (∀ hu' : hasBit (j + 2 ^ i) (i - 1) = true,
              x.ord ⟨⟨i, hia⟩, iSub.2⟩ < x.ord ⟨⟨i - 1, by omega⟩, hu'⟩) := by
            intro hall
            have hlt := Fin.lt_def.mp (hall hb')
            rw [hord_eq, hord_eq] at hlt
            simp only [↓reduceDIte, hprev_ne] at hlt
            exact absurd hlt (not_lt.mpr (Nat.le_of_lt (y.ord ⟨⟨i - 1, by omega⟩, hb⟩).isLt))
          simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hnot_all]
        · have hbf : hasBit j (i - 1) = false := Bool.eq_false_iff.mpr hb
          have hbf' : hasBit (j + 2 ^ i) (i - 1) = false := by
            rw [hasBit_add_two_pow hnot, hbf]; simp [hprev_ne]
          have hall : ∀ hu' : hasBit (j + 2 ^ i) (i - 1) = true,
              x.ord ⟨⟨i, hia⟩, iSub.2⟩ < x.ord ⟨⟨i - 1, by omega⟩, hu'⟩ := fun hu' => by rw [hbf'] at hu'; simp at hu'
          simp [hbf, hall]
      · have hble : Nat.ble 1 i = false := natBle_eq_false_iff.mpr (by omega)
        simp [iSub, hi_pos, hble]
  -- 3. Bonus term split:
  have hbonus_eq :
      (if ∃ h1 : 1 < a, ∃ hj1 : hasBit (j + 2 ^ i) 1 = true,
            (x.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
            (let bm := bitmaskOf a fun k =>
                ∃ hjk : hasBit (j + 2 ^ i) k.val = true, x.ord ⟨k, hjk⟩ < x.ord ⟨⟨1, h1⟩, hj1⟩
             bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)
       then spec.bonus else 0) =
      (if ∃ h1 : 1 < a, ∃ hj1 : hasBit j 1 = true,
            (y.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
            (let bm := bitmaskOf a fun k =>
                ∃ hjk : hasBit j k.val = true, y.ord ⟨k, hjk⟩ < y.ord ⟨⟨1, h1⟩, hj1⟩
             bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)
       then spec.bonus else 0) +
      (if ((t == 0) && isBonusMove i j) = true then spec.bonus else 0) := by
    by_cases hi1 : i = 1
    · subst hi1
      -- `1 ∉ j`, so old bonus is `0`; new bonus triggers iff `t = 0 ∧ j ∈ {0, 1, 5, 9}`!
      have hold0 : ¬ ∃ h1 : 1 < a, ∃ hj1 : hasBit j 1 = true,
          (y.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
          (let bm := bitmaskOf a fun k =>
              ∃ hjk : hasBit j k.val = true, y.ord ⟨k, hjk⟩ < y.ord ⟨⟨1, h1⟩, hj1⟩
           bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9) := by
        rintro ⟨_, hj1, _⟩; rw [hnot] at hj1; simp at hj1
      simp only [hold0, ↓reduceIte, zero_add]
      have hbm_eq : ∀ hj1 : hasBit (j + 2 ^ 1) 1 = true,
          (bitmaskOf a fun k =>
            ∃ hjk : hasBit (j + 2 ^ 1) k.val = true, x.ord ⟨k, hjk⟩ < x.ord ⟨⟨1, hia⟩, hj1⟩) = j := by
        intro hj1
        refine bitmaskOf_eq_of_hasBit hj.1 fun k => ?_
        constructor
        · rintro ⟨hjk, hlt⟩
          have hlt' := Fin.lt_def.mp hlt
          rw [hord_eq, hord_eq] at hlt'
          simp only [↓reduceDIte] at hlt'
          by_cases hk1 : k.val = 1
          · simp only [hk1, ↓reduceDIte] at hlt'; omega
          · rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hjk
            exact hjk.resolve_right hk1
        · intro hkj
          have hk1 : k.val ≠ 1 := fun h => by rw [h, hnot] at hkj; simp at hkj
          refine ⟨by rw [hasBit_add_two_pow hnot, hkj]; rfl, ?_⟩
          rw [Fin.lt_def, hord_eq, hord_eq]
          simp only [hk1, ↓reduceDIte]
          exact (y.ord _).isLt
      have hiff : (∃ h1 : 1 < a, ∃ hj1 : hasBit (j + 2 ^ 1) 1 = true,
            (x.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
            (let bm := bitmaskOf a fun k =>
                ∃ hjk : hasBit (j + 2 ^ 1) k.val = true, x.ord ⟨k, hjk⟩ < x.ord ⟨⟨1, h1⟩, hj1⟩
             bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)) ↔
          ((t == 0) && isBonusMove 1 j) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, isBonusMove, Nat.beq_eq, Bool.or_eq_true]
        constructor
        · rintro ⟨h1, hj1, hsl, hbm⟩
          rw [hslot_eq] at hsl; simp only [↓reduceDIte] at hsl
          rw [hbm_eq hj1] at hbm
          exact ⟨hsl, by tauto⟩
        · rintro ⟨ht0, hjm⟩
          have hj1 : hasBit (j + 2 ^ 1) 1 = true := by rw [hasBit_add_two_pow hnot]; simp
          refine ⟨hia, hj1, ?_, ?_⟩
          · rw [hslot_eq]; simp [ht0]
          · rw [hbm_eq hj1]; tauto
      simp only [hiff]
    · -- `i ≠ 1`: `isBonusMove i j = false`, and `x` agrees with `y` on element `1` and all predecessors of `1`!
      have hbnf : isBonusMove i j = false := by
        unfold isBonusMove; rw [natBeq_eq_false_iff.mpr hi1]; rfl
      simp only [hbnf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hiff : (∃ h1 : 1 < a, ∃ hj1 : hasBit (j + 2 ^ i) 1 = true,
            (x.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
            (let bm := bitmaskOf a fun k =>
                ∃ hjk : hasBit (j + 2 ^ i) k.val = true, x.ord ⟨k, hjk⟩ < x.ord ⟨⟨1, h1⟩, hj1⟩
             bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)) ↔
          (∃ h1 : 1 < a, ∃ hj1 : hasBit j 1 = true,
            (y.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
            (let bm := bitmaskOf a fun k =>
                ∃ hjk : hasBit j k.val = true, y.ord ⟨k, hjk⟩ < y.ord ⟨⟨1, h1⟩, hj1⟩
             bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)) := by
        have h1_iff : hasBit (j + 2 ^ i) 1 = true ↔ hasBit j 1 = true := by
          rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq]
          exact ⟨fun h => h.resolve_right (Ne.symm hi1), Or.inl⟩
        constructor
        · rintro ⟨h1, hj1', hsl, hbm⟩
          have hj1 : hasBit j 1 = true := h1_iff.mp hj1'
          have hne1i : (1 : ℕ) ≠ i := Ne.symm hi1
          rw [hslot_eq] at hsl; simp only [hne1i, ↓reduceDIte] at hsl
          have hbm_eq : (bitmaskOf a fun k =>
              ∃ hjk : hasBit (j + 2 ^ i) k.val = true, x.ord ⟨k, hjk⟩ < x.ord ⟨⟨1, h1⟩, hj1'⟩) =
            (bitmaskOf a fun k =>
              ∃ hjk : hasBit j k.val = true, y.ord ⟨k, hjk⟩ < y.ord ⟨⟨1, h1⟩, hj1⟩) := by
            refine bitmaskOf_congr fun k => ?_
            constructor
            · rintro ⟨hjk, hlt⟩
              have hlt' := Fin.lt_def.mp hlt
              rw [hord_eq, hord_eq] at hlt'
              simp only [hne1i, ↓reduceDIte] at hlt'
              by_cases hki : k.val = i
              · simp only [hki, ↓reduceDIte] at hlt'
                exact absurd hlt' (not_lt.mpr (Nat.le_of_lt (y.ord ⟨⟨1, h1⟩, hj1⟩).isLt))
              · simp only [hki, ↓reduceDIte] at hlt'
                have hjk0 : hasBit j k.val = true := by
                  rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hjk
                  exact hjk.resolve_right hki
                exact ⟨hjk0, Fin.lt_def.mpr hlt'⟩
            · rintro ⟨hjk0, hlt⟩
              have hki : k.val ≠ i := fun h => by rw [h, hnot] at hjk0; simp at hjk0
              refine ⟨by rw [hasBit_add_two_pow hnot, hjk0]; rfl, ?_⟩
              rw [Fin.lt_def, hord_eq, hord_eq]
              simp only [hki, hne1i, ↓reduceDIte]
              exact Fin.lt_def.mp hlt
          rw [hbm_eq] at hbm
          exact ⟨h1, hj1, hsl, hbm⟩
        · rintro ⟨h1, hj1, hsl, hbm⟩
          have hj1' : hasBit (j + 2 ^ i) 1 = true := h1_iff.mpr hj1
          have hne1i : (1 : ℕ) ≠ i := Ne.symm hi1
          have hbm_eq : (bitmaskOf a fun k =>
              ∃ hjk : hasBit (j + 2 ^ i) k.val = true, x.ord ⟨k, hjk⟩ < x.ord ⟨⟨1, h1⟩, hj1'⟩) =
            (bitmaskOf a fun k =>
              ∃ hjk : hasBit j k.val = true, y.ord ⟨k, hjk⟩ < y.ord ⟨⟨1, h1⟩, hj1⟩) := by
            refine bitmaskOf_congr fun k => ?_
            constructor
            · rintro ⟨hjk, hlt⟩
              have hlt' := Fin.lt_def.mp hlt
              rw [hord_eq, hord_eq] at hlt'
              simp only [hne1i, ↓reduceDIte] at hlt'
              by_cases hki : k.val = i
              · simp only [hki, ↓reduceDIte] at hlt'
                exact absurd hlt' (not_lt.mpr (Nat.le_of_lt (y.ord ⟨⟨1, h1⟩, hj1⟩).isLt))
              · simp only [hki, ↓reduceDIte] at hlt'
                have hjk0 : hasBit j k.val = true := by
                  rw [hasBit_add_two_pow hnot, Bool.or_eq_true, decide_eq_true_eq] at hjk
                  exact hjk.resolve_right hki
                exact ⟨hjk0, Fin.lt_def.mpr hlt'⟩
            · rintro ⟨hjk0, hlt⟩
              have hki : k.val ≠ i := fun h => by rw [h, hnot] at hjk0; simp at hjk0
              refine ⟨by rw [hasBit_add_two_pow hnot, hjk0]; rfl, ?_⟩
              rw [Fin.lt_def, hord_eq, hord_eq]
              simp only [hki, hne1i, ↓reduceDIte]
              exact Fin.lt_def.mp hlt
          refine ⟨h1, hj1', ?_, ?_⟩
          · rw [hslot_eq]; simp [hne1i, hsl]
          · rw [hbm_eq]; exact hbm
      by_cases hcond : ∃ h1 : 1 < a, ∃ hj1 : hasBit j 1 = true,
            (y.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
            (let bm := bitmaskOf a fun k =>
                ∃ hjk : hasBit j k.val = true, y.ord ⟨k, hjk⟩ < y.ord ⟨⟨1, h1⟩, hj1⟩
             bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)
      · simp only [hcond, hiff.mpr hcond, ↓reduceIte]
      · have hnot' := mt hiff.mp hcond
        simp only [hcond, hnot', ↓reduceIte]
  -- Combine all 4 terms + `remainingRank_add_two_pow`:
  change partScore spec t (j + 2 ^ i) x = partScore spec t j y + moveWeight spec (t == 0) j i
  unfold partScore moveWeight
  dsimp only
  have hr_eq : (∑ u : {i_1 : Fin spec.p.length // hasBit (j + 2 ^ i) i_1.val = true},
        getInt spec.ranks u.1.val * ((x.ord u).val + 1 + (x.slot u).val : ℤ)) =
      (∑ u : {i_1 : Fin spec.p.length // hasBit j i_1.val = true},
        getInt spec.ranks u.1.val * ((y.ord u).val + 1 + (y.slot u).val : ℤ)) +
        getInt spec.ranks i * ((popcount spec.p.length j : ℤ) + 1 + (t : ℤ)) := hrank_sum
  have hv_eq : (∑ u : {i_1 : Fin spec.p.length // hasBit (j + 2 ^ i) i_1.val = true},
        if h : 0 < u.1.val then
          if ∀ hu' : hasBit (j + 2 ^ i) (u.1.val - 1) = true,
              x.ord u < x.ord ⟨⟨u.1.val - 1, by omega⟩, hu'⟩ then
            getInt spec.votes (u.1.val - 1)
          else 0
        else 0) =
      (∑ u : {i_1 : Fin spec.p.length // hasBit j i_1.val = true},
        if h : 0 < u.1.val then
          if ∀ hu' : hasBit j (u.1.val - 1) = true,
              y.ord u < y.ord ⟨⟨u.1.val - 1, by omega⟩, hu'⟩ then
            getInt spec.votes (u.1.val - 1)
          else 0
        else 0) +
      (if Nat.ble 1 i && !hasBit j (i - 1) then getInt spec.votes (i - 1) else 0) := hvote_sum
  have hb_eq : (if ∃ h1 : 1 < spec.p.length, ∃ hj1 : hasBit (j + 2 ^ i) 1 = true,
        (x.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
        (let bm := bitmaskOf spec.p.length fun k =>
            ∃ hjk : hasBit (j + 2 ^ i) k.val = true, x.ord ⟨k, hjk⟩ < x.ord ⟨⟨1, h1⟩, hj1⟩
         bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)
      then spec.bonus else 0) =
      (if ∃ h1 : 1 < spec.p.length, ∃ hj1 : hasBit j 1 = true,
        (y.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
        (let bm := bitmaskOf spec.p.length fun k =>
            ∃ hjk : hasBit j k.val = true, y.ord ⟨k, hjk⟩ < y.ord ⟨⟨1, h1⟩, hj1⟩
         bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)
      then spec.bonus else 0) +
      (if ((t == 0) && isBonusMove i j) = true then spec.bonus else 0) := hbonus_eq
  rw [hr_eq, hv_eq, hb_eq, remainingRank_add_two_pow spec hia hnot]
  cases hb1 : Nat.ble 1 i <;> cases hb2 : hasBit j (i - 1) <;>
    cases ht0 : (t == 0) <;> cases hbm : isBonusMove i j <;>
    (simp only [int_add_eq, int_mul_eq, Nat.cast_add, Nat.cast_one,
      Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte]; ring)

/-- **One-element peeling bijection** for any ideal `k` of `p` when `R` imposes no new requirement
    at slot `t` (i.e., `R t = 0` when `t = 0`, or `submask a (R t) (R (t - 1)) = true` when `t > 0`):
    every `x : ValidPartial p t R k` either has all slots `< t` (`ValidOld`), or peels off its
    unique `ord`-maximal element `i` (with `slot i = t`) to a unique `ValidPartial p t R j`
    with `j + 2^i = k` and `i ∈ validMoves p j`! -/
lemma validPartial_peel_bijective {p : List ℕ} {t : ℕ} {R : ℕ → ℕ} {k : ℕ}
    (hvalid : ∀ i : ℕ, i < p.length → ∀ r : ℕ, hasBit (getNat p i) r = true → r < i)
    (hRt : (t = 0 → ∀ i < p.length, hasBit (R 0) i = false) ∧
           (0 < t → ∀ i < p.length, hasBit (R t) i = true → hasBit (R (t - 1)) i = true))
    (hk : IsMaskIdeal p k) :
    Function.Bijective (fun s :
      ValidOld p t R k ⊕
      Σ (ji : {ji : ℕ × ℕ // IsMaskIdeal p ji.1 ∧ ji.2 ∈ validMoves p ji.1 ∧ ji.1 + 2 ^ ji.2 = k}),
        ValidPartial p t R ji.1.1 =>
      match s with
      | .inl x => x.1
      | .inr ⟨ji, y⟩ => ji.2.2.2 ▸ extendPartial ji.2.1 ji.2.2.1 y) := by
  classical
  let a := p.length
  let Pred := {ji : ℕ × ℕ // IsMaskIdeal p ji.1 ∧ ji.2 ∈ validMoves p ji.1 ∧ ji.1 + 2 ^ ji.2 = k}
  -- Helper: given `x : ValidPartial p t R k` with some element in slot `t`, peel its `ord`-maximum!
  have hpeel : ∀ (x : ValidPartial p t R k), (¬ ∀ u, (x.slot u).val < t) →
      ∃ (ji : Pred) (y : ValidPartial p t R ji.1.1),
        (ji.2.2.2 ▸ extendPartial ji.2.1 ji.2.2.1 y : ValidPartial p t R k) = x := by
    intro x hnotold
    push Not at hnotold
    obtain ⟨u0, hu0⟩ := hnotold
    have hpop_pos : 0 < popcount p.length k := by
      rw [popcount_eq_card]
      exact Finset.card_pos.mpr ⟨u0.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u0.2⟩⟩
    let lastIdx : Fin (popcount p.length k) := ⟨popcount p.length k - 1, by omega⟩
    let umax := x.ord.symm lastIdx
    have hmax_slot : (x.slot umax).val = t := by
      have hle : x.ord u0 ≤ x.ord umax := by
        rw [Equiv.apply_symm_apply, Fin.le_def]; dsimp [lastIdx]
        have := (x.ord u0).isLt; omega
      have hsl := Fin.le_def.mp (x.slot_mono u0 umax hle)
      have hlt := (x.slot umax).isLt
      omega
    let i := umax.1.val
    let j := k - 2 ^ i
    have hki : hasBit k i = true := umax.2
    have hjk : j + 2 ^ i = k := by
      have hle : 2 ^ i ≤ k := by
        have hdiv : 0 < k / 2 ^ i := by
          change Nat.beq (k / 2 ^ i % 2) 1 = true at hki
          by_contra h0; push Not at h0
          have hz : k / 2 ^ i = 0 := Nat.eq_zero_of_le_zero h0
          rw [hz] at hki; simp at hki
        exact (Nat.div_pos_iff.mp hdiv).2
      omega
    have hnot_ji : hasBit j i = false := by
      have hmod : (k / 2 ^ i) % 2 = 1 := by
        change Nat.beq (k / 2 ^ i % 2) 1 = true at hki
        exact Nat.beq_eq.mp hki
      have hpos_div : 0 < k / 2 ^ i := by
        rcases Nat.eq_zero_or_pos (k / 2 ^ i) with h0 | hp
        · rw [h0] at hmod; simp at hmod
        · exact hp
      have hj_div : j / 2 ^ i = k / 2 ^ i - 1 := by
        have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
        rw [← hjk, Nat.add_div_right j hpos, Nat.add_sub_cancel]
      change Nat.beq (j / 2 ^ i % 2) 1 = false
      rw [hj_div]
      have hsub_mod : (k / 2 ^ i - 1) % 2 = 0 := by
        have hk2 : k / 2 ^ i = (k / 2 ^ i - 1) + 1 := (Nat.sub_add_cancel hpos_div).symm
        omega
      rw [hsub_mod]; rfl
    have hkj_bits : ∀ r, hasBit k r = (hasBit j r || decide (r = i)) := fun r => by
      rw [← hjk, hasBit_add_two_pow hnot_ji]
    -- `j` is a valid mask ideal of `p`!
    have hj_id : IsMaskIdeal p j := by
      refine ⟨fun r hr => hk.1 r (by rw [hkj_bits, hr]; rfl), fun r hra hbr => ?_⟩
      have hrk : hasBit k r = true := by rw [hkj_bits, hbr]; rfl
      have hsub := hk.2 r hra hrk
      rw [submask_iff] at hsub ⊢
      intro q hqa hbq
      have hqk : hasBit k q = true := hsub q hqa hbq
      by_cases hqi : q = i
      · exfalso
        have hlt := x.ord_resp ⟨⟨q, hqa⟩, hqk⟩ ⟨⟨r, hra⟩, hrk⟩ hbq
        have hqu : (⟨⟨q, hqa⟩, hqk⟩ : {u : Fin p.length // hasBit k u.val = true}) = umax :=
          Subtype.ext (Fin.ext hqi)
        rw [hqu, Equiv.apply_symm_apply] at hlt
        have hlt_ord := (x.ord ⟨⟨r, hra⟩, hrk⟩).isLt
        rw [Fin.lt_def] at hlt; dsimp [lastIdx] at hlt; omega
      · rw [hkj_bits, Bool.or_eq_true, decide_eq_true_eq] at hqk
        exact hqk.resolve_right hqi
    -- `i ∈ validMoves p j`:
    have hi_vm : i ∈ validMoves p j := by
      unfold validMoves
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨umax.1.isLt, hnot_ji, ?_⟩
      have hsub := hk.2 i umax.1.isLt hki
      rw [submask_iff] at hsub ⊢
      intro q hqa hbq
      have hqi : q ≠ i := ne_of_lt (hvalid i umax.1.isLt q hbq)
      have hqk := hsub q hqa hbq
      rw [hkj_bits, Bool.or_eq_true, decide_eq_true_eq] at hqk
      exact hqk.resolve_right hqi
    -- Restrict `x` to `j`!
    have hpop_j : popcount p.length k = popcount p.length j + 1 := by
      rw [← hjk, popcount_add_two_pow umax.1.isLt hnot_ji]
    let S := {u : Fin p.length // hasBit j u.val = true}
    let emb : S → {u : Fin p.length // hasBit k u.val = true} :=
      fun u => ⟨u.1, by rw [hkj_bits, u.2]; rfl⟩
    have hord_lt : ∀ u : S, (x.ord (emb u)).val < popcount p.length j := fun u => by
      have hne : emb u ≠ umax := fun h => by
        have heq : u.1.val = i := congrArg (fun z => z.1.val) h
        have := u.2; rw [heq, hnot_ji] at this; simp at this
      have hne_ord : x.ord (emb u) ≠ lastIdx := fun h =>
        hne (x.ord.injective (by rwa [Equiv.apply_symm_apply]))
      have := (x.ord (emb u)).isLt
      have hne_val : (x.ord (emb u)).val ≠ popcount p.length k - 1 := fun h =>
        hne_ord (Fin.ext h)
      omega
    let ord_y_fun : S → Fin (popcount p.length j) := fun u => ⟨(x.ord (emb u)).val, hord_lt u⟩
    have hord_y_inj : Function.Injective ord_y_fun := fun u1 u2 h => by
      have h1 : x.ord (emb u1) = x.ord (emb u2) :=
        Fin.ext (congrArg (Fin.val : Fin (popcount p.length j) → ℕ) h)
      have h2 : emb u1 = emb u2 := x.ord.injective h1
      exact Subtype.ext (congrArg (Subtype.val : {u : Fin p.length // hasBit k u.val = true} → Fin p.length) h2)
    have hcard_S : Fintype.card S = popcount p.length j := by
      rw [popcount_eq_card, Fintype.card_subtype]
    let ord_y : S ≃ Fin (popcount p.length j) :=
      Equiv.ofBijective ord_y_fun ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hord_y_inj, by rw [hcard_S, Fintype.card_fin]⟩)
    let y : ValidPartial p t R j :=
      { ord := ord_y
        ord_resp := fun u v huv => by
          rw [Fin.lt_def]
          exact Fin.lt_def.mp (x.ord_resp (emb u) (emb v) huv)
        slot := fun u => x.slot (emb u)
        slot_mono := fun u v huv => x.slot_mono (emb u) (emb v) (Fin.le_def.mpr (Fin.le_def.mp huv))
        req_sat := fun s hst r hr => by
          by_cases hst_eq : s = t
          · subst s
            by_cases ht0 : t = 0
            · subst ht0; exfalso; rw [hRt.1 rfl r.val r.isLt] at hr; simp at hr
            · have hr' := hRt.2 (by omega) r.val r.isLt hr
              obtain ⟨hrk, hrs⟩ := x.req_sat (t - 1) (by omega) r hr'
              have hne : r.val ≠ i := fun h => by
                have hreq : (⟨r, hrk⟩ : {u : Fin p.length // hasBit k u.val = true}) = umax :=
                  Subtype.ext (Fin.ext h)
                rw [hreq, hmax_slot] at hrs; omega
              have hrj : hasBit j r.val = true := by
                rw [hkj_bits, Bool.or_eq_true, decide_eq_true_eq] at hrk
                exact hrk.resolve_right hne
              exact ⟨hrj, by omega⟩
          · obtain ⟨hrk, hrs⟩ := x.req_sat s hst r hr
            have hne : r.val ≠ i := fun h => by
              have hreq : (⟨r, hrk⟩ : {u : Fin p.length // hasBit k u.val = true}) = umax :=
                Subtype.ext (Fin.ext h)
              rw [hreq, hmax_slot] at hrs; omega
            have hrj : hasBit j r.val = true := by
              rw [hkj_bits, Bool.or_eq_true, decide_eq_true_eq] at hrk
              exact hrk.resolve_right hne
            exact ⟨hrj, hrs⟩ }
    refine ⟨⟨(j, i), hj_id, hi_vm, hjk⟩, y, ?_⟩
    have hrec : ∀ (k' : ℕ) (heq : j + 2 ^ i = k') (x' : ValidPartial p t R k'),
        (∀ u : {u : Fin p.length // hasBit k' u.val = true},
          ((extendPartial hj_id hi_vm y).ord ⟨u.1, heq ▸ u.2⟩).val = (x'.ord u).val) →
        (∀ u : {u : Fin p.length // hasBit k' u.val = true},
          ((extendPartial hj_id hi_vm y).slot ⟨u.1, heq ▸ u.2⟩).val = (x'.slot u).val) →
        (heq ▸ extendPartial hj_id hi_vm y : ValidPartial p t R k') = x' := by
      intro k' heq
      cases heq
      intro x' h1 h2
      exact ValidPartial.ext (Equiv.ext fun u => Fin.ext (h1 u)) (funext fun u => Fin.ext (h2 u))
    refine hrec k hjk x (fun u => ?_) (fun u => ?_)
    · by_cases hui : u.1.val = i
      · have hu_eq : u = umax := Subtype.ext (Fin.ext hui)
        rw [hu_eq, Equiv.apply_symm_apply]
        dsimp only [extendPartial, lastIdx]
        have hiu : umax.1.val = i := rfl
        simp only [hiu, ↓reduceDIte, Equiv.trans_apply, Equiv.coe_fn_mk,
          Equiv.optionCongr_apply, Option.map_none]
        rw [hpop_j]; simp
      · dsimp only [extendPartial]
        simp only [hui, ↓reduceDIte, Equiv.trans_apply, Equiv.coe_fn_mk,
          Equiv.optionCongr_apply, Option.map_some]
        rfl
    · by_cases hui : u.1.val = i
      · have hu_eq : u = umax := Subtype.ext (Fin.ext hui)
        rw [hu_eq, hmax_slot]
        dsimp only [extendPartial]
        have hiu : umax.1.val = i := rfl
        simp only [hiu, ↓reduceDIte]
      · dsimp only [extendPartial]
        simp only [hui, ↓reduceDIte]
        rfl
  -- Define backward map `fromSum` and prove bijectivity!
  let fromSum : ValidOld p t R k ⊕ (Σ ji : Pred, ValidPartial p t R ji.1.1) → ValidPartial p t R k :=
    fun s => match s with
      | .inl x => x.1
      | .inr ⟨ji, y⟩ => ji.2.2.2 ▸ extendPartial ji.2.1 ji.2.2.1 y
  have hbi : Function.Bijective fromSum := by
    constructor
    · intro s1 s2 heq
      cases s1 with
      | inl x1 =>
        cases s2 with
        | inl x2 => congr 1; exact Subtype.ext heq
        | inr p2 =>
          exfalso
          rcases p2 with ⟨⟨⟨j2, i2⟩, hj2, hi2, hjk2⟩, y2⟩
          subst hjk2
          dsimp [fromSum] at heq
          have hi2_parts : i2 < a ∧ hasBit j2 i2 = false := by
            unfold validMoves at hi2
            simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hi2
            exact ⟨hi2.1, hi2.2.1⟩
          let u2 : {u : Fin a // hasBit (j2 + 2 ^ i2) u.val = true} :=
            ⟨⟨i2, hi2_parts.1⟩, by rw [hasBit_add_two_pow hi2_parts.2]; simp⟩
          have h1 := x1.2 u2
          rw [heq] at h1
          simp [extendPartial, u2] at h1
      | inr p1 =>
        cases s2 with
        | inl x2 =>
          exfalso
          rcases p1 with ⟨⟨⟨j1, i1⟩, hj1, hi1, hjk1⟩, y1⟩
          subst hjk1
          dsimp [fromSum] at heq
          have hi1_parts : i1 < a ∧ hasBit j1 i1 = false := by
            unfold validMoves at hi1
            simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hi1
            exact ⟨hi1.1, hi1.2.1⟩
          let u1 : {u : Fin a // hasBit (j1 + 2 ^ i1) u.val = true} :=
            ⟨⟨i1, hi1_parts.1⟩, by rw [hasBit_add_two_pow hi1_parts.2]; simp⟩
          have h2 := x2.2 u1
          rw [← heq] at h2
          simp [extendPartial, u1] at h2
        | inr p2 =>
          rcases p1 with ⟨⟨⟨j1, i1⟩, hj1, hi1, hjk1⟩, y1⟩
          rcases p2 with ⟨⟨⟨j2, i2⟩, hj2, hi2, hjk2⟩, y2⟩
          subst hjk1
          dsimp [fromSum] at heq
          have hi1_parts : i1 < p.length ∧ hasBit j1 i1 = false := by
            unfold validMoves at hi1
            simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hi1
            exact ⟨hi1.1, hi1.2.1⟩
          have hi2_parts : i2 < p.length ∧ hasBit j2 i2 = false := by
            unfold validMoves at hi2
            simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true'] at hi2
            exact ⟨hi2.1, hi2.2.1⟩
          have hpop1 : popcount p.length (j1 + 2 ^ i1) = popcount p.length j1 + 1 :=
            popcount_add_two_pow hi1_parts.1 hi1_parts.2
          have hpop2 : popcount p.length (j2 + 2 ^ i2) = popcount p.length j2 + 1 :=
            popcount_add_two_pow hi2_parts.1 hi2_parts.2
          have hi_eq : i1 = i2 := by
            let u1 : {u : Fin p.length // hasBit (j1 + 2 ^ i1) u.val = true} :=
              ⟨⟨i1, hi1_parts.1⟩, by rw [hasBit_add_two_pow hi1_parts.2]; simp⟩
            have h1 : ((extendPartial hj1 hi1 y1).ord u1).val = popcount p.length j1 := by
              simp [extendPartial, u1]
            have h2 : ((hjk2 ▸ extendPartial hj2 hi2 y2 : ValidPartial p t R (j1 + 2 ^ i1)).ord u1).val =
                popcount p.length j1 := by rw [← heq, h1]
            have hcast_ord : ∀ (k1 k2 : ℕ) (hk12 : k2 = k1) (z : ValidPartial p t R k2)
                (u : {u : Fin p.length // hasBit k1 u.val = true}),
                ((hk12 ▸ z : ValidPartial p t R k1).ord u).val =
                  (z.ord ⟨u.1, hk12.symm ▸ u.2⟩).val := by
              intro k1 k2 hk12; subst hk12; intro _ _; rfl
            have h2' : ((extendPartial hj2 hi2 y2).ord ⟨u1.1, hjk2.symm ▸ u1.2⟩).val = popcount p.length j2 := by
              have hpop_eq : popcount p.length j1 = popcount p.length j2 := by
                have h12 : popcount p.length (j2 + 2 ^ i2) = popcount p.length j1 + 1 := by rwa [hjk2]
                rw [hpop2] at h12; omega
              rw [← hpop_eq, ← h2, hcast_ord _ _ hjk2]
            by_contra hne
            have hlt : ((extendPartial hj2 hi2 y2).ord ⟨u1.1, hjk2.symm ▸ u1.2⟩).val < popcount p.length j2 := by
              dsimp only [extendPartial, u1]
              simp only [hne, ↓reduceDIte, Equiv.trans_apply, Equiv.coe_fn_mk,
                Equiv.optionCongr_apply, Option.map_some]
              exact (y2.ord _).isLt
            omega
          subst hi_eq
          have hj_eq : j1 = j2 := Nat.add_right_cancel hjk2.symm
          subst hj_eq
          have hy_eq : y1 = y2 := by
            refine ValidPartial.ext (Equiv.ext fun u => Fin.ext ?_) (funext fun u => Fin.ext ?_)
            · have hne : u.1.val ≠ i1 := fun h => by
                have hu2 := u.2; rw [h, hi1_parts.2] at hu2; exact Bool.false_ne_true hu2
              let u' : {v : Fin p.length // hasBit (j1 + 2 ^ i1) v.val = true} :=
                ⟨u.1, by rw [hasBit_add_two_pow hi1_parts.2, u.2]; rfl⟩
              have hord := congrArg (fun z : ValidPartial p t R (j1 + 2 ^ i1) => (z.ord u').val) heq
              simpa [extendPartial, u', hne] using hord
            · have hne : u.1.val ≠ i1 := fun h => by
                have hu2 := u.2; rw [h, hi1_parts.2] at hu2; exact Bool.false_ne_true hu2
              let u' : {v : Fin p.length // hasBit (j1 + 2 ^ i1) v.val = true} :=
                ⟨u.1, by rw [hasBit_add_two_pow hi1_parts.2, u.2]; rfl⟩
              have hsl := congrArg (fun z : ValidPartial p t R (j1 + 2 ^ i1) => (z.slot u').val) heq
              simpa [extendPartial, u', hne] using hsl
          subst hy_eq
          rfl
    · intro x
      by_cases hold : ∀ u, (x.slot u).val < t
      · exact ⟨.inl ⟨x, hold⟩, rfl⟩
      · obtain ⟨ji, y, hy⟩ := hpeel x hold
        exact ⟨.inr ⟨ji, y⟩, hy⟩
  exact hbi

/-- **Unified `vecPlace` DP theorem**: applying `vecPlace spec (t == 0) (ideals spec.p)` to
    `dpVecOld spec t R` yields `dpVec spec t R`! -/
theorem vecPlace_dpVec (spec : ScoreSpec) {t : ℕ} {R : ℕ → ℕ}
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ r : ℕ, hasBit (getNat spec.p i) r = true → r < i)
    (hRt : (t = 0 → ∀ i < spec.p.length, hasBit (R 0) i = false) ∧
           (0 < t → ∀ i < spec.p.length, hasBit (R t) i = true → hasBit (R (t - 1)) i = true)) :
    vecPlace spec (t == 0) (ideals spec.p) (dpVecOld spec t R) = dpVec spec t R := by
  classical
  have hids := ideals_pairwise_and_mem hvalid
  have hids_nd : (ideals spec.p).Nodup := hids.1.imp ne_of_lt
  -- Exact sum-by-peeling recurrence at every ideal `k ∈ ideals spec.p`:
  have hpeel_rec : ∀ k : ℕ, IsMaskIdeal spec.p k →
      dpVec spec t R k =
        ((dpVecOld spec t R k).1 +
          ∑ j ∈ (ideals spec.p).toFinset, ∑ i ∈ (validMoves spec.p j).toFinset,
            if j + 2 ^ i = k then (dpVec spec t R j).1 else 0,
         (dpVecOld spec t R k).2 +
          ∑ j ∈ (ideals spec.p).toFinset, ∑ i ∈ (validMoves spec.p j).toFinset,
            if j + 2 ^ i = k then (dpVec spec t R j).2 + (dpVec spec t R j).1 * moveWeight spec (t == 0) j i else 0) := by
    intro k hk
    let Pred := {ji : ℕ × ℕ // IsMaskIdeal spec.p ji.1 ∧ ji.2 ∈ validMoves spec.p ji.1 ∧ ji.1 + 2 ^ ji.2 = k}
    let predFinset : Finset (Σ _ : ℕ, ℕ) :=
      ((ideals spec.p).toFinset.sigma fun j => (validMoves spec.p j).toFinset).filter fun x => x.1 + 2 ^ x.2 = k
    let ePred : Pred ≃ {x // x ∈ predFinset} :=
      { toFun := fun ji => ⟨⟨ji.1.1, ji.1.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
          ⟨List.mem_toFinset.mpr ((hids.2 ji.1.1).mpr ji.2.1),
           List.mem_toFinset.mpr ji.2.2.1⟩, ji.2.2.2⟩⟩
        invFun := fun x =>
          let hx := Finset.mem_filter.mp x.2
          let hs := Finset.mem_sigma.mp hx.1
          ⟨(x.1.1, x.1.2), (hids.2 x.1.1).mp (List.mem_toFinset.mp hs.1),
            List.mem_toFinset.mp hs.2, hx.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    let _ : Fintype Pred := Fintype.ofEquiv _ ePred.symm
    have hbi := validPartial_peel_bijective (p := spec.p) (t := t) (R := R) hvalid hRt hk
    let e := Equiv.ofBijective _ hbi
    -- Reindex `Pred` to `(ideals spec.p).toFinset × validMoves`:
    have hsum_pred : ∀ (F : ℕ → ℕ → ℤ),
        (∑ ji : Pred, F ji.1.1 ji.1.2) =
          ∑ j ∈ (ideals spec.p).toFinset, ∑ i ∈ (validMoves spec.p j).toFinset,
            if j + 2 ^ i = k then F j i else 0 := by
      intro F
      rw [← Finset.sum_sigma (ideals spec.p).toFinset (fun j => (validMoves spec.p j).toFinset)
        (fun x => if x.1 + 2 ^ x.2 = k then F x.1 x.2 else 0)]
      have hfilt : (∑ x ∈ ((ideals spec.p).toFinset.sigma fun j => (validMoves spec.p j).toFinset),
            if x.1 + 2 ^ x.2 = k then F x.1 x.2 else 0) =
          ∑ x ∈ ((ideals spec.p).toFinset.sigma fun j => (validMoves spec.p j).toFinset).filter
              (fun x => x.1 + 2 ^ x.2 = k), F x.1 x.2 := by
        rw [Finset.sum_filter]
      rw [hfilt]
      refine Finset.sum_bij (fun ji _ => ⟨ji.1.1, ji.1.2⟩)
        (fun ji _ => Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr
          ⟨List.mem_toFinset.mpr ((hids.2 ji.1.1).mpr ji.2.1),
           List.mem_toFinset.mpr ji.2.2.1⟩, ji.2.2.2⟩)
        (fun ji1 _ ji2 _ h => Subtype.ext (Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)))
        (fun x hx => by
          rcases Finset.mem_filter.mp hx with ⟨hsig, heq⟩
          rcases Finset.mem_sigma.mp hsig with ⟨hj, hi⟩
          exact ⟨⟨(x.1, x.2), (hids.2 x.1).mp (List.mem_toFinset.mp hj),
            List.mem_toFinset.mp hi, heq⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    -- 1. Count component:
    have hcount : (dpVec spec t R k).1 =
        (dpVecOld spec t R k).1 +
          ∑ j ∈ (ideals spec.p).toFinset, ∑ i ∈ (validMoves spec.p j).toFinset,
            if j + 2 ^ i = k then (dpVec spec t R j).1 else 0 := by
      have hc := Fintype.card_congr e.symm
      rw [Fintype.card_sum, Fintype.card_sigma] at hc
      have hcz : (Fintype.card (ValidPartial spec.p t R k) : ℤ) =
          (Fintype.card (ValidOld spec.p t R k) : ℤ) +
          ∑ ji : Pred, (Fintype.card (ValidPartial spec.p t R ji.1.1) : ℤ) := by
        exact_mod_cast hc
      rw [← hsum_pred (fun j _ => (dpVec spec t R j).1)]
      simp only [dpVec, dpVecOld, hk, ↓reduceIte]
      rw [hcz]
      congr 1
      refine Finset.sum_congr rfl fun ji _ => ?_
      simp [ji.2.1]
    -- 2. Score component:
    have hscore : (dpVec spec t R k).2 =
        (dpVecOld spec t R k).2 +
          ∑ j ∈ (ideals spec.p).toFinset, ∑ i ∈ (validMoves spec.p j).toFinset,
            if j + 2 ^ i = k then (dpVec spec t R j).2 + (dpVec spec t R j).1 * moveWeight spec (t == 0) j i else 0 := by
      rw [← hsum_pred (fun j i => (dpVec spec t R j).2 + (dpVec spec t R j).1 * moveWeight spec (t == 0) j i)]
      simp only [dpVec, dpVecOld, hk, ↓reduceIte]
      have hre : (∑ x : ValidPartial spec.p t R k, partScore spec t k x) =
          ∑ s : ValidOld spec.p t R k ⊕ Σ ji : Pred, ValidPartial spec.p t R ji.1.1,
            partScore spec t k (e s) :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      rw [hre, Fintype.sum_sum_type, Fintype.sum_sigma]
      congr 1
      refine Finset.sum_congr rfl fun ji _ => ?_
      rcases ji with ⟨⟨j, i⟩, hj, hi, hjk⟩
      simp only [hj, ↓reduceIte]
      have hterm : ∀ y : ValidPartial spec.p t R j,
          partScore spec t k (e (.inr ⟨⟨(j, i), hj, hi, hjk⟩, y⟩)) =
            partScore spec t j y + moveWeight spec (t == 0) j i := by
        intro y
        dsimp only [e]
        rw [Equiv.ofBijective_apply]
        dsimp only
        subst hjk
        exact partScore_extendPartial spec hj hi y
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact Prod.ext hcount hscore
  -- Now prove the `vecPlace` prefix invariant over `ideals spec.p = l1 ++ l2`!
  -- For any prefix `l1` of `ideals spec.p`:
  -- `vecPlace spec (t == 0) l1 (dpVecOld spec t R) k` equals `dpVecOld k + ∑_{j ∈ l1, j + 2^i = k} push(dpVec j)`!
  have hprefix : ∀ (l1 l2 : List ℕ), l1 ++ l2 = ideals spec.p →
      ∀ k : ℕ,
        vecPlace spec (t == 0) l1 (dpVecOld spec t R) k =
          ((dpVecOld spec t R k).1 +
            ∑ j ∈ l1.toFinset, ∑ i ∈ (validMoves spec.p j).toFinset,
              if j + 2 ^ i = k then (dpVec spec t R j).1 else 0,
           (dpVecOld spec t R k).2 +
            ∑ j ∈ l1.toFinset, ∑ i ∈ (validMoves spec.p j).toFinset,
              if j + 2 ^ i = k then (dpVec spec t R j).2 + (dpVec spec t R j).1 * moveWeight spec (t == 0) j i else 0) := by
    intro l1
    induction l1 using List.reverseRecOn with
    | nil => intro _ _ k; simp [vecPlace]
    | append_singleton l1 m ih =>
      intro l2 hcat k
      have hcat' : l1 ++ (m :: l2) = ideals spec.p := by simpa [List.append_assoc] using hcat
      have hm_mem : m ∈ ideals spec.p := by rw [← hcat']; simp
      have hm_id : IsMaskIdeal spec.p m := (hids.2 m).mp hm_mem
      have hl1_pw : (l1 ++ (m :: l2)).Pairwise (· < ·) := by rw [hcat']; exact hids.1
      have hm_not_l1 : m ∉ l1 := by
        intro hmem
        have hnd : (l1 ++ (m :: l2)).Nodup := hl1_pw.imp ne_of_lt
        rw [List.nodup_append] at hnd
        exact hnd.2.2 m hmem m (by simp) rfl
      have hlt_m : ∀ j ∈ ideals spec.p, j < m → j ∈ l1 := by
        intro j hj hjm
        rw [← hcat', List.mem_append] at hj
        rcases hj with hj1 | hj2
        · exact hj1
        · rcases List.mem_cons.mp hj2 with rfl | hj2'
          · omega
          · have hpw_tail : (m :: l2).Pairwise (· < ·) := (List.pairwise_append.mp hl1_pw).2.1
            have := (List.pairwise_cons.mp hpw_tail).1 j hj2'
            omega
      -- First show `vecPlace l1 (dpVecOld) m = dpVec m` (all predecessors `j` of `m` have `j < m`, hence `j ∈ l1`!):
      have hval_m : vecPlace spec (t == 0) l1 (dpVecOld spec t R) m = dpVec spec t R m := by
        rw [ih (m :: l2) hcat' m, hpeel_rec m hm_id]
        have hsum_eq : ∀ (G : ℕ → ℕ → ℤ),
            (∑ j ∈ l1.toFinset, ∑ i ∈ (validMoves spec.p j).toFinset,
              if j + 2 ^ i = m then G j i else 0) =
            ∑ j ∈ (ideals spec.p).toFinset, ∑ i ∈ (validMoves spec.p j).toFinset,
              if j + 2 ^ i = m then G j i else 0 := by
          intro G
          refine Finset.sum_subset (fun j hj => by
              rw [List.mem_toFinset] at hj ⊢; rw [← hcat']; exact List.mem_append_left _ hj) ?_
          intro j hj hnot
          refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with heq
          · exfalso
            have hlt : j < m := by have := Nat.two_pow_pos i; omega
            exact hnot (List.mem_toFinset.mpr (hlt_m j (List.mem_toFinset.mp hj) hlt))
          · rfl
        ext <;> simp only [hsum_eq]
      -- Now apply `vecPlaceOne spec (t == 0) m` on top of `vecPlace l1`:
      have hstep : vecPlace spec (t == 0) (l1 ++ [m]) (dpVecOld spec t R) =
          vecPlaceOne spec (t == 0) m (vecPlace spec (t == 0) l1 (dpVecOld spec t R)) := by
        unfold vecPlace; rw [List.foldl_append]; rfl
      rw [hstep]
      unfold vecPlaceOne
      rw [hval_m]
      dsimp only
      have hvm_nd : (validMoves spec.p m).Nodup := (List.nodup_range).filter _
      have hfold_addAt : ∀ (ms : List ℕ) (acc : Vec), ms.Nodup →
          (ms.foldl (fun a i => vecAddAt (m + 2 ^ i) (dpVec spec t R m).1
            ((dpVec spec t R m).2 + (dpVec spec t R m).1 * moveWeight spec (t == 0) m i) a) acc) k =
          ((acc k).1 + ∑ i ∈ ms.toFinset, if m + 2 ^ i = k then (dpVec spec t R m).1 else 0,
           (acc k).2 + ∑ i ∈ ms.toFinset,
             if m + 2 ^ i = k then (dpVec spec t R m).2 + (dpVec spec t R m).1 * moveWeight spec (t == 0) m i else 0) := by
        intro ms
        induction ms with
        | nil => intro acc _; simp
        | cons i is ihi =>
          intro acc hnd
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.foldl_cons, List.toFinset_cons,
            Finset.sum_insert (show i ∉ is.toFinset by simpa using hnd'.1)]
          rw [ihi _ hnd'.2]
          unfold vecAddAt
          by_cases heq : m + 2 ^ i = k
          · simp only [heq, ↓reduceIte]; ext <;> ring
          · have hne : k ≠ m + 2 ^ i := Ne.symm heq
            simp only [heq, hne, ↓reduceIte]; ext <;> ring
      rw [hfold_addAt (validMoves spec.p m) _ hvm_nd, ih (m :: l2) hcat' k]
      have htoFin : (l1 ++ [m]).toFinset = insert m l1.toFinset := by
        ext x; simp
      rw [htoFin, Finset.sum_insert (show m ∉ l1.toFinset by simpa using hm_not_l1),
        Finset.sum_insert (show m ∉ l1.toFinset by simpa using hm_not_l1)]
      ext <;> ring
  ext k
  · rw [hprefix (ideals spec.p) [] (by simp) k]
    by_cases hk : IsMaskIdeal spec.p k
    · exact (congrArg Prod.fst (hpeel_rec k hk)).symm
    · have h0 : dpVecOld spec t R k = (0, 0) := by simp [dpVecOld, hk]
      have h1 : dpVec spec t R k = (0, 0) := by simp [dpVec, hk]
      rw [h0, h1]; simp only [zero_add]
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
      by_cases heq : j + 2 ^ i = k
      · exfalso
        have hj_id := (hids.2 j).mp (List.mem_toFinset.mp hj)
        have hi_vm := List.mem_toFinset.mp hi
        exact hk (heq ▸ isMaskIdeal_add_validMove hj_id hi_vm)
      · simp [heq]
  · rw [hprefix (ideals spec.p) [] (by simp) k]
    by_cases hk : IsMaskIdeal spec.p k
    · exact (congrArg Prod.snd (hpeel_rec k hk)).symm
    · have h0 : dpVecOld spec t R k = (0, 0) := by simp [dpVecOld, hk]
      have h1 : dpVec spec t R k = (0, 0) := by simp [dpVec, hk]
      rw [h0, h1]; simp only [zero_add]
      refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
      by_cases heq : j + 2 ^ i = k
      · exfalso
        have hj_id := (hids.2 j).mp (List.mem_toFinset.mp hj)
        have hi_vm := List.mem_toFinset.mp hi
        exact hk (heq ▸ isMaskIdeal_add_validMove hj_id hi_vm)
      · simp [heq]

set_option maxHeartbeats 800000 in
/-- **Base DP invariant**: `svecEval (svecInit spec (ideals spec.p)) = dpVec spec 0 (fun _ => 0)`! -/
theorem dpVec_init (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ r : ℕ, hasBit (getNat spec.p i) r = true → r < i) :
    svecEval (svecInit spec (ideals spec.p)) = dpVec spec 0 (fun _ => 0) := by
  classical
  have hids := ideals_pairwise_and_mem hvalid
  have h0_id : IsMaskIdeal spec.p 0 :=
    ⟨fun k hk => by simp [hasBit_zero] at hk, fun k _ hk => by simp [hasBit_zero] at hk⟩
  have h0_mem : 0 ∈ ideals spec.p := (hids.2 0).mpr h0_id
  have hinit := (svecPlaceInit_sound spec hvalid (ideals spec.p)
    (acc := .cons 0 1 spec.base .nil) (fun _ h => h)
    (by simp [SVecSorted, SVec.keys])
    (fun j hj => by simp [SVec.keys] at hj; subst hj; exact h0_mem)).2.2
  rw [show svecInit spec (ideals spec.p) = svecPlaceInit spec (ideals spec.p) (.cons 0 1 spec.base .nil) from rfl, hinit]
  have hold0 : svecEval (.cons 0 1 spec.base .nil) = dpVecOld spec 0 (fun _ => 0) := by
    have hempty : IsEmpty {i : Fin spec.p.length // hasBit 0 i.val = true} :=
      ⟨fun u => by have hu := u.2; simp [hasBit_zero] at hu⟩
    have hpop0 : popcount spec.p.length 0 = 0 := by
      rw [popcount_eq_card]; simp [hasBit_zero]
    have hfin0 : IsEmpty (Fin (popcount spec.p.length 0)) := by rw [hpop0]; infer_instance
    let x0 : ValidPartial spec.p 0 (fun _ => 0) 0 :=
      { ord := Equiv.equivOfIsEmpty _ _
        ord_resp := fun u => (hempty.false u).elim
        slot := fun u => (hempty.false u).elim
        slot_mono := fun u => (hempty.false u).elim
        req_sat := fun _ _ i hi => by simp [hasBit_zero] at hi }
    have hx0_uniq : ∀ y : ValidOld spec.p 0 (fun _ => 0) 0,
        y = ⟨x0, fun u => (hempty.false u).elim⟩ := fun y =>
      Subtype.ext (ValidPartial.ext
        (Equiv.ext fun u => (hempty.false u).elim)
        (funext fun u => (hempty.false u).elim))
    have hIsEmpty_nz : ∀ k : ℕ, k ≠ 0 → IsMaskIdeal spec.p k →
        IsEmpty (ValidOld spec.p 0 (fun _ => 0) k) := fun k hk0 hkid =>
      ⟨fun x => by
        have hex : ∃ i : Fin spec.p.length, hasBit k i.val = true := by
          by_contra hall; push Not at hall
          apply hk0
          apply Nat.eq_of_testBit_eq; intro r
          rw [← hasBit_eq_testBit, Nat.zero_testBit]
          cases hb : hasBit k r
          · rfl
          · exfalso; exact absurd hb (hall ⟨r, hkid.1 r hb⟩)
        obtain ⟨i, hi⟩ := hex
        exact Nat.not_lt_zero _ (x.2 ⟨i, hi⟩)⟩
    ext k
    · by_cases hk0 : k = 0
      · subst hk0
        have hcard1 : Fintype.card (ValidOld spec.p 0 (fun _ => 0) 0) = 1 :=
          Fintype.card_eq_one_iff.mpr ⟨⟨x0, fun u => (hempty.false u).elim⟩, hx0_uniq⟩
        simp only [svecEval, svecLookup, ↓reduceIte, dpVecOld, h0_id]
        exact_mod_cast hcard1.symm
      · have hne0 : Nat.beq 0 k = false := natBeq_eq_false_iff.mpr (Ne.symm hk0)
        have hble : Nat.ble (Nat.succ k) 0 = false := natBle_eq_false_iff.mpr (by omega)
        simp only [svecEval, svecLookup, hne0, hble, dpVecOld]
        split_ifs with hkid
        · have := hIsEmpty_nz k hk0 hkid
          simp [Fintype.card_eq_zero]
        · rfl
    · by_cases hk0 : k = 0
      · subst hk0
        simp only [svecEval, svecLookup, ↓reduceIte, dpVecOld, h0_id]
        rw [Finset.sum_eq_single ⟨x0, fun u => (hempty.false u).elim⟩
          (fun y _ hy => absurd (hx0_uniq y) hy)
          (fun h => absurd (Finset.mem_univ _) h)]
        have hbonus0 : ¬ ∃ h1 : 1 < spec.p.length, ∃ hj1 : hasBit 0 1 = true,
            (x0.slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
            (let bm := bitmaskOf spec.p.length fun k =>
                ∃ hjk : hasBit 0 k.val = true, x0.ord ⟨k, hjk⟩ < x0.ord ⟨⟨1, h1⟩, hj1⟩
             bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9) := by
          rintro ⟨_, hj1, _⟩; simp [hasBit_zero] at hj1
        change spec.base = partScore spec 0 0 x0
        unfold partScore
        simp only [hbonus0, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
        have hsum0 : ∀ f : {i : Fin spec.p.length // hasBit 0 i.val = true} → ℤ,
            (∑ u : {i : Fin spec.p.length // hasBit 0 i.val = true}, f u) = 0 := fun _ =>
          Fintype.sum_empty _
        rw [hsum0, hsum0]; ring
      · have hne0 : Nat.beq 0 k = false := natBeq_eq_false_iff.mpr (Ne.symm hk0)
        have hble : Nat.ble (Nat.succ k) 0 = false := natBle_eq_false_iff.mpr (by omega)
        simp only [svecEval, svecLookup, hne0, hble, dpVecOld]
        split_ifs with hkid
        · have := hIsEmpty_nz k hk0 hkid
          exact (Finset.sum_eq_zero fun x _ => (IsEmpty.false x).elim).symm
        · rfl
  rw [hold0]
  exact vecPlace_dpVec spec (t := 0) (R := fun _ => 0) hvalid ⟨fun _ i _ => hasBit_zero i, fun h => by omega⟩

/-- **Shift DP invariant**: `vecShift spec (dpVec spec t R) = dpVecOld spec (t + 1) R'`
    where `R' s = if s ≤ t then R s else R t`! -/
lemma dpVec_shift (spec : ScoreSpec) (t : ℕ) (R : ℕ → ℕ) :
    vecShift spec (dpVec spec t R) = dpVecOld spec (t + 1) (fun s => if s ≤ t then R s else R t) := by
  classical
  let R' : ℕ → ℕ := fun s => if s ≤ t then R s else R t
  ext j
  · by_cases hj : IsMaskIdeal spec.p j
    · simp only [vecShift, dpVec, dpVecOld, hj, ↓reduceIte]
      let e : ValidPartial spec.p t R j ≃ ValidOld spec.p (t + 1) R' j :=
        { toFun := fun x =>
            ⟨{ ord := x.ord
               ord_resp := x.ord_resp
               slot := fun u => ⟨(x.slot u).val, by have := (x.slot u).isLt; omega⟩
               slot_mono := fun u v huv => Fin.le_def.mpr (Fin.le_def.mp (x.slot_mono u v huv))
               req_sat := fun s hst i hi => by
                 by_cases hs : s ≤ t
                 · simp only [R', hs, ↓reduceIte] at hi
                   exact x.req_sat s hs i hi
                 · simp only [R', hs, ↓reduceIte] at hi
                   obtain ⟨hij, hsl⟩ := x.req_sat t le_rfl i hi
                   exact ⟨hij, by omega⟩ },
             fun u => (x.slot u).isLt⟩
          invFun := fun y =>
            { ord := y.1.ord
              ord_resp := y.1.ord_resp
              slot := fun u => ⟨(y.1.slot u).val, y.2 u⟩
              slot_mono := fun u v huv => Fin.le_def.mpr (Fin.le_def.mp (y.1.slot_mono u v huv))
              req_sat := fun s hst i hi => by
                have hi' : hasBit (R' s) i.val = true := by simp [R', hst, hi]
                exact y.1.req_sat s (by omega) i hi' }
          left_inv := fun x => ValidPartial.ext rfl (funext fun u => Fin.ext rfl)
          right_inv := fun y => Subtype.ext (ValidPartial.ext rfl (funext fun u => Fin.ext rfl)) }
      exact_mod_cast Fintype.card_congr e
    · simp [vecShift, dpVec, dpVecOld, hj]
  · by_cases hj : IsMaskIdeal spec.p j
    · simp only [vecShift, dpVec, dpVecOld, hj, ↓reduceIte]
      let e : ValidPartial spec.p t R j ≃ ValidOld spec.p (t + 1) R' j :=
        { toFun := fun x =>
            ⟨{ ord := x.ord
               ord_resp := x.ord_resp
               slot := fun u => ⟨(x.slot u).val, by have := (x.slot u).isLt; omega⟩
               slot_mono := fun u v huv => Fin.le_def.mpr (Fin.le_def.mp (x.slot_mono u v huv))
               req_sat := fun s hst i hi => by
                 by_cases hs : s ≤ t
                 · simp only [R', hs, ↓reduceIte] at hi
                   exact x.req_sat s hs i hi
                 · simp only [R', hs, ↓reduceIte] at hi
                   obtain ⟨hij, hsl⟩ := x.req_sat t le_rfl i hi
                   exact ⟨hij, by omega⟩ },
             fun u => (x.slot u).isLt⟩
          invFun := fun y =>
            { ord := y.1.ord
              ord_resp := y.1.ord_resp
              slot := fun u => ⟨(y.1.slot u).val, y.2 u⟩
              slot_mono := fun u v huv => Fin.le_def.mpr (Fin.le_def.mp (y.1.slot_mono u v huv))
              req_sat := fun s hst i hi => by
                have hi' : hasBit (R' s) i.val = true := by simp [R', hst, hi]
                exact y.1.req_sat s (by omega) i hi' }
          left_inv := fun x => ValidPartial.ext rfl (funext fun u => Fin.ext rfl)
          right_inv := fun y => Subtype.ext (ValidPartial.ext rfl (funext fun u => Fin.ext rfl)) }
      rw [← Fintype.sum_equiv e (fun x => partScore spec (t + 1) j (e x).1) _ (fun _ => rfl)]
      have hterm : ∀ x : ValidPartial spec.p t R j,
          partScore spec (t + 1) j (e x).1 = partScore spec t j x + remainingRank spec j := by
        intro x
        have hord : (e x).1.ord = x.ord := rfl
        have hslot : ∀ u, ((e x).1.slot u).val = (x.slot u).val := fun _ => rfl
        unfold partScore
        simp only [hord, hslot]
        push_cast
        ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ]
      ring
    · simp [vecShift, dpVec, dpVecOld, hj]

/-- **`KOp` DP invariant**: one application of `KOp` advances slot `t → t + 1`! -/
theorem dpVec_KOp (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ r : ℕ, hasBit (getNat spec.p i) r = true → r < i)
    (t : ℕ) (R : ℕ → ℕ) :
    KOp spec (ideals spec.p) (dpVec spec t R) =
      dpVec spec (t + 1) (fun s => if s ≤ t then R s else R t) := by
  unfold KOp
  rw [dpVec_shift spec t R]
  have hstep := vecPlace_dpVec spec (t := t + 1) (R := fun s => if s ≤ t then R s else R t) hvalid
    ⟨fun h => by omega, fun _ i _ hi => by simpa using hi⟩
  simpa using hstep

/-- **Iterated `KOp^[z]` DP invariant**: `z` applications of `KOp` advance slot `t → t + z`! -/
theorem dpVec_KOp_iterate (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ r : ℕ, hasBit (getNat spec.p i) r = true → r < i)
    (t : ℕ) (R : ℕ → ℕ) :
    ∀ z : ℕ, (KOp spec (ideals spec.p))^[z] (dpVec spec t R) =
      dpVec spec (t + z) (fun s => if s ≤ t then R s else R t) := by
  intro z
  induction z with
  | zero =>
    simp only [Function.iterate_zero_apply, Nat.add_zero]
    -- `R` and `fun s => if s ≤ t then R s else R t` agree on all `s ≤ t`!
    ext j
    · by_cases hj : IsMaskIdeal spec.p j
      · simp only [dpVec, hj, ↓reduceIte]
        let e : ValidPartial spec.p t R j ≃ ValidPartial spec.p t (fun s => if s ≤ t then R s else R t) j :=
          { toFun := fun x => ⟨x.ord, x.ord_resp, x.slot, x.slot_mono, fun s hs i hi => by
              simp only [hs, ↓reduceIte] at hi; exact x.req_sat s hs i hi⟩
            invFun := fun y => ⟨y.ord, y.ord_resp, y.slot, y.slot_mono, fun s hs i hi =>
              y.req_sat s hs i (by simp [hs, hi])⟩
            left_inv := fun _ => ValidPartial.ext rfl rfl
            right_inv := fun _ => ValidPartial.ext rfl rfl }
        exact_mod_cast Fintype.card_congr e
      · simp [dpVec, hj]
    · by_cases hj : IsMaskIdeal spec.p j
      · simp only [dpVec, hj, ↓reduceIte]
        let e : ValidPartial spec.p t R j ≃ ValidPartial spec.p t (fun s => if s ≤ t then R s else R t) j :=
          { toFun := fun x => ⟨x.ord, x.ord_resp, x.slot, x.slot_mono, fun s hs i hi => by
              simp only [hs, ↓reduceIte] at hi; exact x.req_sat s hs i hi⟩
            invFun := fun y => ⟨y.ord, y.ord_resp, y.slot, y.slot_mono, fun s hs i hi =>
              y.req_sat s hs i (by simp [hs, hi])⟩
            left_inv := fun _ => ValidPartial.ext rfl rfl
            right_inv := fun _ => ValidPartial.ext rfl rfl }
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      · simp [dpVec, hj]
  | succ z ih =>
    rw [Function.iterate_succ_apply', ih, dpVec_KOp spec hvalid (t + z)]
    have hfun : (fun s => if s ≤ t + z then (if s ≤ t then R s else R t) else (if t + z ≤ t then R (t + z) else R t)) =
        (fun s => if s ≤ t then R s else R t) := by
      funext s
      by_cases h1 : s ≤ t
      · have h2 : s ≤ t + z := by omega
        simp [h1, h2]
      · by_cases h2 : s ≤ t + z
        · simp [h1, h2]
        · by_cases hz : z = 0
          · subst hz; simp [h1]
          · have hnot : ¬ t + z ≤ t := by omega
            simp [h1, h2, hnot]
    rw [hfun, Nat.add_assoc]

/-- **Filter DP invariant**: `vecFilter a aMask (dpVec spec t R)` enforces `aMask` at slot `t`! -/
theorem dpVec_vecFilter (spec : ScoreSpec) {t : ℕ} {R : ℕ → ℕ} {aMask : ℕ}
    (hmono : ∀ i < spec.p.length, hasBit (R t) i = true → hasBit aMask i = true) :
    vecFilter spec.p.length aMask (dpVec spec t R) =
      dpVec spec t (fun s => if s < t then R s else aMask) := by
  classical
  let R' : ℕ → ℕ := fun s => if s < t then R s else aMask
  ext j
  · by_cases hj : IsMaskIdeal spec.p j
    · unfold vecFilter
      by_cases hsub : submask spec.p.length aMask j = true
      · simp only [hsub, ↓reduceIte, dpVec, hj]
        let e : ValidPartial spec.p t R j ≃ ValidPartial spec.p t R' j :=
          { toFun := fun x => ⟨x.ord, x.ord_resp, x.slot, x.slot_mono, fun s hs i hi => by
              by_cases hlt : s < t
              · simp only [R', hlt, ↓reduceIte] at hi
                exact x.req_sat s hs i hi
              · have hst : s = t := by omega
                subst hst
                simp only [R', lt_irrefl, ↓reduceIte] at hi
                have hij := (submask_iff spec.p.length aMask j).mp hsub i.val i.isLt hi
                exact ⟨hij, Nat.lt_succ_iff.mp (x.slot ⟨i, hij⟩).isLt⟩⟩
            invFun := fun y => ⟨y.ord, y.ord_resp, y.slot, y.slot_mono, fun s hs i hi => by
              by_cases hlt : s < t
              · exact y.req_sat s hs i (by simp [R', hlt, hi])
              · have hst : s = t := by omega
                subst hst
                exact y.req_sat s le_rfl i (by simp [R', hmono i.val i.isLt hi])⟩
            left_inv := fun _ => ValidPartial.ext rfl rfl
            right_inv := fun _ => ValidPartial.ext rfl rfl }
        exact_mod_cast Fintype.card_congr e
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte, dpVec, hj]
        have hemp : IsEmpty (ValidPartial spec.p t R' j) := by
          refine ⟨fun y => hsub ?_⟩
          rw [submask_iff]
          intro i hia hi
          exact (y.req_sat t le_rfl ⟨i, hia⟩ (by simp [R', hi])).1
        simp [Fintype.card_eq_zero]
    · simp [vecFilter, dpVec, hj]
  · by_cases hj : IsMaskIdeal spec.p j
    · unfold vecFilter
      by_cases hsub : submask spec.p.length aMask j = true
      · simp only [hsub, ↓reduceIte, dpVec, hj]
        let e : ValidPartial spec.p t R j ≃ ValidPartial spec.p t R' j :=
          { toFun := fun x => ⟨x.ord, x.ord_resp, x.slot, x.slot_mono, fun s hs i hi => by
              by_cases hlt : s < t
              · simp only [R', hlt, ↓reduceIte] at hi
                exact x.req_sat s hs i hi
              · have hst : s = t := by omega
                subst hst
                simp only [R', lt_irrefl, ↓reduceIte] at hi
                have hij := (submask_iff spec.p.length aMask j).mp hsub i.val i.isLt hi
                exact ⟨hij, Nat.lt_succ_iff.mp (x.slot ⟨i, hij⟩).isLt⟩⟩
            invFun := fun y => ⟨y.ord, y.ord_resp, y.slot, y.slot_mono, fun s hs i hi => by
              by_cases hlt : s < t
              · exact y.req_sat s hs i (by simp [R', hlt, hi])
              · have hst : s = t := by omega
                subst hst
                exact y.req_sat s le_rfl i (by simp [R', hmono i.val i.isLt hi])⟩
            left_inv := fun _ => ValidPartial.ext rfl rfl
            right_inv := fun _ => ValidPartial.ext rfl rfl }
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      · simp only [hsub, Bool.false_eq_true, ↓reduceIte, dpVec, hj]
        have hemp : IsEmpty (ValidPartial spec.p t R' j) := by
          refine ⟨fun y => hsub ?_⟩
          rw [submask_iff]
          intro i hia hi
          exact (y.req_sat t le_rfl ⟨i, hia⟩ (by simp [R', hi])).1
        simp
    · simp [vecFilter, dpVec, hj]

end DPModel

section PrefixSoundness

/-! ## 2. Named Prefix, Exterior Restriction, Deadline Steps, and Fiber Bijection -/

variable {P : Type*} [Fintype P] [PartialOrder P]

/-- Named prefix element `x_i = σ i` (`0 ≤ i < a`). -/
def namedElem (σ : Fin (Fintype.card P) ≃ P) {a : ℕ} (hpa : a ≤ Fintype.card P) (i : Fin a) : P :=
  σ ⟨i.val, by omega⟩

/-- Prefix word `p` matches the induced partial order on the first `a = p.length` elements of `σ`,
    and every strict predecessor bit in `p[i]` is strictly `< i`. -/
def PrefixMatches (σ : Fin (Fintype.card P) ≃ P) (p : List ℕ) (hpa : p.length ≤ Fintype.card P) : Prop :=
  (∀ i : ℕ, i < p.length → ∀ k : ℕ, hasBit (getNat p i) k = true → k < i) ∧
  (∀ i j : Fin p.length,
    namedElem σ hpa i < namedElem σ hpa j ↔ hasBit (getNat p j.val) i.val = true)

/-- Bitmask of named strict predecessors of `x` among `{σ 0, ..., σ (a - 1)}`. -/
noncomputable def predMask (σ : Fin (Fintype.card P) ≃ P) {a : ℕ} (hpa : a ≤ Fintype.card P) (x : P) : ℕ := by
  classical
  exact bitmaskOf a fun i => namedElem σ hpa i < x

lemma predMask_eq_of_eq (σ : Fin (Fintype.card P) ≃ P) {a b : ℕ} (hab : a = b)
    (ha : a ≤ Fintype.card P) (hb : b ≤ Fintype.card P) (x : P) :
    predMask σ ha x = predMask σ hb x := by
  subst hab; rfl

lemma hasBit_predMask (σ : Fin (Fintype.card P) ≃ P) {a : ℕ} (hpa : a ≤ Fintype.card P) (x : P) (k : ℕ) :
    hasBit (predMask σ hpa x) k = true ↔ ∃ hk : k < a, namedElem σ hpa ⟨k, hk⟩ < x := by
  classical
  unfold predMask
  exact hasBit_bitmaskOf a (fun i => namedElem σ hpa i < x) k

lemma predMask_lt (σ : Fin (Fintype.card P) ≃ P) {a : ℕ} (hpa : a ≤ Fintype.card P) (x : P) :
    predMask σ hpa x < 2 ^ a := by
  classical
  unfold predMask
  exact bitmaskOf_lt a _

/-- Exact bonus event `E_bonus` for mode `.b` (element `x_2 = namedElem 1` appears before every
    exterior element, and its preceding named elements have bitmask `∈ {0, 1, 5, 9}`). -/
def isBonusExt (σ : Fin (Fintype.card P) ≃ P) {a : ℕ} (hpa : a < Fintype.card P)
    (f : LinExt P) : Prop := by
  classical
  exact ∃ h1 : 1 < a,
    (∀ u : P, a ≤ (σ.symm u).val → f.1 (namedElem σ (le_of_lt hpa) ⟨1, h1⟩) < f.1 u) ∧
    (let m := bitmaskOf a fun i =>
        f.1 (namedElem σ (le_of_lt hpa) i) < f.1 (namedElem σ (le_of_lt hpa) ⟨1, h1⟩)
     m = 0 ∨ m = 1 ∨ m = 5 ∨ m = 9)

lemma rank_le_three_of_isBonusExt {σ : Fin (Fintype.card P) ≃ P} {a : ℕ}
    (hpa : a < Fintype.card P) {f : LinExt P} (h1 : 1 < a)
    (hb : isBonusExt σ hpa f) :
    rank f (σ ⟨1, by omega⟩) ≤ 3 := by
  classical
  rcases hb with ⟨_, hbefore_ext, hmask⟩
  set x1 := namedElem σ (le_of_lt hpa) ⟨1, h1⟩
  have hrank_card : (f.1 x1).val = (Finset.univ.filter fun u : P => f.1 u < f.1 x1).card := by
    have hbij : (Finset.univ.filter fun u : P => f.1 u < f.1 x1).card =
        (Finset.univ.filter fun k : Fin (Fintype.card P) => k < f.1 x1).card := by
      refine Finset.card_bij (fun u _ => f.1 u)
        (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => f.1.injective h)
        (fun k hk => ⟨f.1.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
    rw [hbij]
    have hfin : (Finset.univ.filter fun k : Fin (Fintype.card P) => k < f.1 x1).card = (f.1 x1).val := by
      refine (Finset.card_bij (fun k _ => k.val)
        (fun k hk => Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hk).2))
        (fun _ _ _ _ h => Fin.ext h)
        (fun r hr => ⟨⟨r, lt_trans (Finset.mem_range.mp hr) (f.1 x1).isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (Finset.mem_range.mp hr)⟩, rfl⟩)).trans
        (Finset.card_range _)
    exact hfin.symm
  have hle_named : (Finset.univ.filter fun u : P => f.1 u < f.1 x1).card ≤
      (Finset.univ.filter fun i : Fin a => f.1 (namedElem σ (le_of_lt hpa) i) < f.1 x1).card := by
    refine Finset.card_le_card_of_injOn (fun u =>
        if h : (σ.symm u).val < a then ⟨(σ.symm u).val, h⟩ else ⟨0, by omega⟩) ?_ ?_
    · intro u hu
      have hlt : f.1 u < f.1 x1 := (Finset.mem_filter.mp hu).2
      have hua : (σ.symm u).val < a := by
        by_contra hge; push Not at hge
        have := hbefore_ext u hge
        exact lt_asymm hlt this
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and, hua, ↓reduceDIte]
      have hnm : namedElem σ (le_of_lt hpa) ⟨(σ.symm u).val, hua⟩ = u := by
        unfold namedElem; exact σ.apply_symm_apply u
      rwa [hnm]
    · intro u1 hu1 u2 hu2 heq
      have h1lt : (σ.symm u1).val < a := by
        by_contra hge; push Not at hge
        exact lt_asymm (Finset.mem_filter.mp hu1).2 (hbefore_ext u1 hge)
      have h2lt : (σ.symm u2).val < a := by
        by_contra hge; push Not at hge
        exact lt_asymm (Finset.mem_filter.mp hu2).2 (hbefore_ext u2 hge)
      simp only [h1lt, h2lt, ↓reduceDIte, Fin.mk.injEq] at heq
      exact σ.symm.injective (Fin.ext heq)
  set m := bitmaskOf a fun i => f.1 (namedElem σ (le_of_lt hpa) i) < f.1 x1
  have hcard_pop : (Finset.univ.filter fun i : Fin a => f.1 (namedElem σ (le_of_lt hpa) i) < f.1 x1).card =
      popcount a m := (popcount_bitmaskOf a _).symm
  have hpop_le2 : popcount a m ≤ 2 := by
    have hbit_le : ∀ k : ℕ, (m = 0 ∨ m = 1 ∨ m = 5 ∨ m = 9) → popcount k m ≤ 2 := by
      intro k hm
      rw [popcount_eq_card]
      have hsub : (Finset.univ.filter fun i : Fin k => hasBit m i.val = true).card ≤
          (Finset.univ.filter fun i : Fin 4 => hasBit m i.val = true).card := by
        refine Finset.card_le_card_of_injOn
          (fun i => if h : i.val < 4 then ⟨i.val, h⟩ else ⟨0, by omega⟩) ?_ ?_
        · intro i hi
          have hbi : hasBit m i.val = true := (Finset.mem_filter.mp hi).2
          have hi4 : i.val < 4 := by
            by_contra hge; push Not at hge
            have hm16 : m < 2 ^ i.val := by
              have hpow : 16 ≤ 2 ^ i.val := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hge)
              rcases hm with hm | hm | hm | hm <;> (rw [hm]; omega)
            rw [hasBit_of_lt_two_pow hm16] at hbi; simp at hbi
          simp [hi4, hbi]
        · intro i1 hi1 i2 hi2 heq
          have h1i : i1.val < 4 := by
            by_contra hge; push Not at hge
            have hbi := (Finset.mem_filter.mp hi1).2
            have hm16 : m < 2 ^ i1.val := by
              have hpow : 16 ≤ 2 ^ i1.val := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hge)
              rcases hm with hm | hm | hm | hm <;> (rw [hm]; omega)
            rw [hasBit_of_lt_two_pow hm16] at hbi; simp at hbi
          have h2i : i2.val < 4 := by
            by_contra hge; push Not at hge
            have hbi := (Finset.mem_filter.mp hi2).2
            have hm16 : m < 2 ^ i2.val := by
              have hpow : 16 ≤ 2 ^ i2.val := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by omega) hge)
              rcases hm with hm | hm | hm | hm <;> (rw [hm]; omega)
            rw [hasBit_of_lt_two_pow hm16] at hbi; simp at hbi
          simp only [h1i, h2i, ↓reduceDIte, Fin.mk.injEq] at heq
          exact Fin.ext heq
      have h4 : (Finset.univ.filter fun i : Fin 4 => hasBit m i.val = true).card ≤ 2 := by
        rcases hm with hm | hm | hm | hm <;> (rw [hm]; decide)
      omega
    exact hbit_le a hmask
  unfold rank
  change (f.1 x1).val + 1 ≤ 3
  omega

/-- Exact integer score of a linear extension `f : LinExt P` under `spec`. -/
noncomputable def extScore (spec : ScoreSpec) (σ : Fin (Fintype.card P) ≃ P)
    (hpa : spec.p.length < Fintype.card P) (f : LinExt P) : ℤ := by
  classical
  let a := spec.p.length
  exact spec.base
    + (∑ i : Fin a, getInt spec.ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ))
    + (∑ i : Fin (a - 1),
        if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
            f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
          getInt spec.votes i.val
        else 0)
    + (if isBonusExt σ hpa f then spec.bonus else 0)

/-- The exterior subposet `B = { u : P // a ≤ (σ.symm u).val }`. -/
abbrev Exterior (σ : Fin (Fintype.card P) ≃ P) (a : ℕ) :=
  { u : P // a ≤ (σ.symm u).val }

omit [PartialOrder P] in
lemma card_exterior (σ : Fin (Fintype.card P) ≃ P) {a : ℕ} (hpa : a ≤ Fintype.card P) :
    Fintype.card (Exterior σ a) = Fintype.card P - a := by
  let e : Fin (Fintype.card P - a) ≃ Exterior σ a :=
    { toFun := fun k => ⟨σ ⟨a + k.val, by omega⟩, by simp⟩
      invFun := fun u => ⟨(σ.symm u.1).val - a, by have := (σ.symm u.1).isLt; have := u.2; omega⟩
      left_inv := fun k => Fin.ext (by simp)
      right_inv := fun u => Subtype.ext (by
        have hu := u.2
        have hidx : (⟨a + ((σ.symm u.1).val - a), by have := (σ.symm u.1).isLt; omega⟩ : Fin (Fintype.card P)) = σ.symm u.1 :=
          Fin.ext (by dsimp only; omega)
        dsimp only
        rw [hidx]; exact σ.apply_symm_apply u.1) }
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

/-- Restrict a linear extension `f : LinExt P` to the exterior subposet `Exterior σ a`. -/
noncomputable def restrictExt (σ : Fin (Fintype.card P) ≃ P) (a : ℕ) (f : LinExt P) :
    LinExt (Exterior σ a) := by
  classical
  let g : Exterior σ a → Fin (Fintype.card (Exterior σ a)) := fun b =>
    ⟨(Finset.univ.filter fun b' : Exterior σ a => f.1 b'.1 < f.1 b.1).card, by
      have hss : (Finset.univ.filter fun b' : Exterior σ a => f.1 b'.1 < f.1 b.1) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem : b ∈ Finset.univ.filter fun b' : Exterior σ a => f.1 b'.1 < f.1 b.1 := by
          rw [heq]; exact Finset.mem_univ b
        exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      simpa [Finset.card_univ] using Finset.card_lt_card hss⟩
  have hmono : ∀ b1 b2 : Exterior σ a, f.1 b1.1 < f.1 b2.1 → g b1 < g b2 := fun b1 b2 hlt => by
    rw [Fin.lt_def]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_trans hx hlt)]
    exact ⟨b1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
      fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  have hinj : Function.Injective g := fun b1 b2 h => by
    by_contra hne
    have hfne : f.1 b1.1 ≠ f.1 b2.1 := fun hf => hne (Subtype.ext (f.1.injective hf))
    rcases lt_or_gt_of_ne hfne with hlt | hgt
    · exact ne_of_lt (hmono b1 b2 hlt) h
    · exact ne_of_gt (hmono b2 b1 hgt) h
  let eqv := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hinj, by rw [Fintype.card_fin]⟩)
  exact ⟨eqv, fun b1 b2 hlt => hmono b1 b2 (f.2 hlt)⟩

lemma restrictExt_lt_iff (σ : Fin (Fintype.card P) ≃ P) (a : ℕ) (f : LinExt P)
    (b1 b2 : Exterior σ a) :
    (restrictExt σ a f).1 b1 < (restrictExt σ a f).1 b2 ↔ f.1 b1.1 < f.1 b2.1 := by
  classical
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    rcases lt_or_eq_of_le hnot with hgt | heq
    · have hrev : (restrictExt σ a f).1 b2 < (restrictExt σ a f).1 b1 := by
        unfold restrictExt
        rw [Fin.lt_def]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact lt_trans hx hgt)]
        exact ⟨b2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
          fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      exact lt_asymm hlt hrev
    · have hbeq : b1 = b2 := Subtype.ext (f.1.injective heq.symm)
      subst hbeq; exact lt_irrefl _ hlt
  · intro hlt
    unfold restrictExt
    rw [Fin.lt_def]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_trans hx hlt)]
    exact ⟨b1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
      fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩

/-- **Exact exterior-fiber DP theorem**: for ANY exterior linear extension `e_ext : LinExt (Exterior σ a)`
    whose first element satisfies `r < predMask (extElem 0)`, there exists a valid deadline-order
    step sequence `steps` with `ValidDeadlinePath spec.p r 0 steps` such that the sum of `extScore`
    over the fiber `{f | restrictExt σ a f = e_ext}` equals `(applySteps ... (fullMask a)).2`! -/
theorem fiber_sum_extScore (spec : ScoreSpec) {σ : Fin (Fintype.card P) ≃ P} {r : ℤ}
    (hpa : spec.p.length < Fintype.card P)
    (hpm : PrefixMatches σ spec.p (le_of_lt hpa))
    (hlin : IsLinExt σ.symm)
    (e_ext : LinExt (Exterior σ spec.p.length))
    (hrestr : r < (predMask σ (le_of_lt hpa)
      (e_ext.1.symm ⟨0, by rw [card_exterior σ (le_of_lt hpa)]; omega⟩).1 : ℤ)) :
    ∃ steps : List (ℕ × ℕ),
      ValidDeadlinePath spec.p r 0 steps ∧
      (steps.map Prod.snd).sum ≤ Fintype.card P - spec.p.length ∧
      (∑ f ∈ Finset.univ.filter (fun f : LinExt P => restrictExt σ spec.p.length f = e_ext),
        extScore spec σ hpa f) =
      (applySteps spec (ideals spec.p) steps
        (svecEval (svecInit spec (ideals spec.p))) (fullMask spec.p.length)).2 := by
  classical
  let a := spec.p.length
  let m := Fintype.card (Exterior σ a)
  have hm_eq : m = Fintype.card P - a := card_exterior σ (le_of_lt hpa)
  have hm_pos : 0 < m := by omega
  let extElem : Fin m → P := fun k => (e_ext.1.symm k).1
  have hext_mem : ∀ k : Fin m, a ≤ (σ.symm (extElem k)).val := fun k => (e_ext.1.symm k).2
  -- Deadlines `deadline i ∈ {0, ..., m}` for named elements `i : Fin a`:
  let deadline : Fin a → ℕ := fun i =>
    if h : ∃ k : Fin m, namedElem σ (le_of_lt hpa) i < extElem k then
      ((Finset.univ.filter fun k : Fin m => namedElem σ (le_of_lt hpa) i < extElem k).min'
        (by obtain ⟨k, hk⟩ := h; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)).val
    else m
  have hdl_le_m : ∀ i : Fin a, deadline i ≤ m := fun i => by
    dsimp only [deadline]; split_ifs with h
    · exact le_of_lt (Fin.isLt (Finset.min' _ _))
    · exact le_rfl
  have hdl_le_of_lt : ∀ (i : Fin a) (k : Fin m), namedElem σ (le_of_lt hpa) i < extElem k →
      deadline i ≤ k.val := fun i k hk => by
    dsimp only [deadline]
    have hex : ∃ k' : Fin m, namedElem σ (le_of_lt hpa) i < extElem k' := ⟨k, hk⟩
    simp only [hex, ↓reduceDIte]
    exact Fin.le_def.mp (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
  have hdl_lt_ext : ∀ (i : Fin a) (hd : deadline i < m),
      namedElem σ (le_of_lt hpa) i < extElem ⟨deadline i, hd⟩ := fun i hd => by
    dsimp only [deadline] at hd ⊢
    by_cases hex : ∃ k : Fin m, namedElem σ (le_of_lt hpa) i < extElem k
    · simp only [hex, ↓reduceDIte] at hd ⊢
      have hmem := Finset.min'_mem
        (Finset.univ.filter fun k : Fin m => namedElem σ (le_of_lt hpa) i < extElem k)
        (by obtain ⟨k, hk⟩ := hex; exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
      exact (Finset.mem_filter.mp hmem).2
    · simp [hex] at hd
  have hdl_mono : ∀ i j : Fin a, namedElem σ (le_of_lt hpa) i < namedElem σ (le_of_lt hpa) j →
      deadline i ≤ deadline j := fun i j hij => by
    by_cases hjm : deadline j < m
    · exact hdl_le_of_lt i ⟨deadline j, hjm⟩ (lt_trans hij (hdl_lt_ext j hjm))
    · have hjeq : deadline j = m := le_antisymm (hdl_le_m j) (not_lt.mp hjm)
      rw [hjeq]; exact hdl_le_m i
  -- Sort `Fin a` by injective `key i = a * deadline i + i.val`:
  let key : Fin a → ℕ := fun i => a * deadline i + i.val
  have hkey_inj : Function.Injective key := fun i j h => by
    dsimp only [key] at h
    have hi := i.isLt; have hj := j.isLt
    have hdiv : (a * deadline i + i.val) / a = (a * deadline j + j.val) / a := congrArg (· / a) h
    have ha_pos : 0 < a := by omega
    rw [Nat.mul_add_div ha_pos, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] at hdiv
    have hdl_eq : deadline i = deadline j := by omega
    rw [hdl_eq] at h
    exact Fin.ext (by omega)
  have hkey_lt_of_lt : ∀ i j : Fin a, namedElem σ (le_of_lt hpa) i < namedElem σ (le_of_lt hpa) j →
      key i < key j := fun i j hij => by
    have hdl := hdl_mono i j hij
    have hilt : i.val < j.val := hpm.1 j.val j.isLt i.val ((hpm.2 i j).mp hij)
    dsimp only [key]
    have hmul : a * deadline i ≤ a * deadline j := Nat.mul_le_mul_left a hdl
    omega
  -- Canonical ranking `dRank : Fin a ≃ Fin a` sorting `key`:
  let dRankFun : Fin a → Fin a := fun i =>
    ⟨(Finset.univ.filter fun j : Fin a => key j < key i).card, by
      have hss : (Finset.univ.filter fun j : Fin a => key j < key i) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have : i ∈ Finset.univ.filter fun j : Fin a => key j < key i := by rw [heq]; exact Finset.mem_univ i
        exact lt_irrefl _ (Finset.mem_filter.mp this).2
      simpa [Finset.card_univ] using Finset.card_lt_card hss⟩
  have hdRank_mono : ∀ i j : Fin a, key i < key j → dRankFun i < dRankFun j := fun i j hlt => by
    rw [Fin.lt_def]
    dsimp only [dRankFun]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset (fun x hx => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact lt_trans hx hlt)]
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  have hdRank_inj : Function.Injective dRankFun := fun i j h => by
    by_contra hne
    rcases lt_or_gt_of_ne (fun hk => hne (hkey_inj hk)) with hlt | hgt
    · exact ne_of_lt (hdRank_mono i j hlt) h
    · exact ne_of_gt (hdRank_mono j i hgt) h
  let dRank : Fin a ≃ Fin a := Equiv.ofBijective dRankFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hdRank_inj, rfl⟩)
  have hdRank_lt_iff : ∀ i j : Fin a, dRank i < dRank j ↔ key i < key j := fun i j => by
    constructor
    · intro hlt
      by_contra hnot; push Not at hnot
      rcases lt_or_eq_of_le hnot with hgt | heq
      · exact lt_asymm hlt (hdRank_mono j i hgt)
      · rw [hkey_inj heq] at hlt; exact lt_irrefl _ hlt
    · exact hdRank_mono i j
  let vSeq : Fin a → Fin a := dRank.symm
  have hvSeq_dl_mono : ∀ s1 s2 : Fin a, s1 ≤ s2 → deadline (vSeq s1) ≤ deadline (vSeq s2) := fun s1 s2 hle => by
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hk : key (vSeq s1) < key (vSeq s2) := by
        rw [← hdRank_lt_iff]; simpa [vSeq] using hlt
      dsimp only [key] at hk
      have h1 := (vSeq s1).isLt; have h2 := (vSeq s2).isLt
      by_contra hgt; push Not at hgt
      have hge : a * (deadline (vSeq s2) + 1) ≤ a * deadline (vSeq s1) :=
        Nat.mul_le_mul_left a (by omega)
      rw [Nat.mul_add, Nat.mul_one] at hge
      omega
    · exact le_rfl
  -- Prefix masks `maskAt s` (`0 ≤ s ≤ a`) and increments `zAt s`:
  let maskAt : ℕ → ℕ := fun s => bitmaskOf a fun i => (dRank i).val < s
  let dlAt : ℕ → ℕ := fun s => if h : 0 < s then if h2 : s - 1 < a then deadline (vSeq ⟨s - 1, h2⟩) else 0 else 0
  let zAt : Fin a → ℕ := fun s => deadline (vSeq s) - dlAt s.val
  have hdlAt_le : ∀ s : Fin a, dlAt s.val ≤ deadline (vSeq s) := fun s => by
    dsimp only [dlAt]
    by_cases hs : 0 < s.val
    · have hs' : s.val - 1 < a := by omega
      simp only [hs, hs', ↓reduceDIte]
      exact hvSeq_dl_mono ⟨s.val - 1, hs'⟩ s (Fin.le_def.mpr (by dsimp only; omega))
    · simp [hs]
  have hdlAt_succ : ∀ (s : ℕ) (hs : s < a), dlAt s + zAt ⟨s, hs⟩ = dlAt (s + 1) := fun s hs => by
    have hle := hdlAt_le ⟨s, hs⟩
    have h1 : dlAt (s + 1) = deadline (vSeq ⟨s, hs⟩) := by simp [dlAt, hs]
    rw [h1]; dsimp only [zAt]
    exact Nat.add_sub_of_le hle
  -- Check `maskAt 0 = 0`, `maskAt a = fullMask a`, `maskAt (s + 1) = maskAt s + 2 ^ (vSeq s).val`:
  have hmask0 : maskAt 0 = 0 := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [← hasBit_eq_testBit, Nat.zero_testBit]
    cases hb : hasBit (maskAt 0) k
    · rfl
    · exfalso; obtain ⟨_, hlt⟩ := (hasBit_bitmaskOf a _ k).mp hb; omega
  have hmask_full : maskAt a = fullMask a := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [← hasBit_eq_testBit, ← hasBit_eq_testBit, hasBit_fullMask]
    apply Bool.eq_iff_iff.mpr
    rw [hasBit_bitmaskOf, decide_eq_true_eq]
    exact ⟨fun ⟨hk, _⟩ => hk, fun hk => ⟨hk, (dRank ⟨k, hk⟩).isLt⟩⟩
  have hmask_step : ∀ (s : ℕ) (hs : s < a),
      maskAt (s + 1) = maskAt s + 2 ^ (vSeq ⟨s, hs⟩).val ∧
      maskAt (s + 1) ∈ nextMasks spec.p (maskAt s) := fun s hs => by
    have hnot : ¬ (dRank (vSeq ⟨s, hs⟩)).val < s := by simp [vSeq]
    have hiff : ∀ i : Fin a, (dRank i).val < s + 1 ↔ (dRank i).val < s ∨ i = vSeq ⟨s, hs⟩ := fun i => by
      constructor
      · intro hlt
        by_cases hlt' : (dRank i).val < s
        · exact Or.inl hlt'
        · right
          have heq : dRank i = ⟨s, hs⟩ := Fin.ext (by dsimp only; omega)
          exact dRank.injective (by simpa [vSeq] using heq)
      · rintro (hlt | rfl)
        · omega
        · simp [vSeq]
    have hadd : maskAt (s + 1) = maskAt s + 2 ^ (vSeq ⟨s, hs⟩).val :=
      bitmaskOf_add_singleton hnot hiff
    refine ⟨hadd, ?_⟩
    unfold nextMasks
    rw [hadd]
    refine List.mem_map.mpr ⟨(vSeq ⟨s, hs⟩).val, ?_, rfl⟩
    unfold validMoves
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨(vSeq ⟨s, hs⟩).isLt, ?_, ?_⟩
    · cases hb : hasBit (maskAt s) (vSeq ⟨s, hs⟩).val
      · rfl
      · exfalso; obtain ⟨_, hlt⟩ := (hasBit_bitmaskOf a _ _).mp hb; exact hnot hlt
    · rw [submask_iff]
      intro k hka hbk
      have hlt_nm : namedElem σ (le_of_lt hpa) ⟨k, hka⟩ < namedElem σ (le_of_lt hpa) (vSeq ⟨s, hs⟩) :=
        (hpm.2 ⟨k, hka⟩ (vSeq ⟨s, hs⟩)).mpr hbk
      have hlt_dr : dRank ⟨k, hka⟩ < dRank (vSeq ⟨s, hs⟩) :=
        (hdRank_lt_iff _ _).mpr (hkey_lt_of_lt _ _ hlt_nm)
      rw [hasBit_bitmaskOf]
      refine ⟨hka, ?_⟩
      have := Fin.lt_def.mp hlt_dr
      simpa [vSeq] using this
  -- Build step list `steps` and prove `ValidDeadlinePath spec.p r 0 steps`!
  let stepsFrom : (k : ℕ) → List (ℕ × ℕ) := fun k =>
    (List.finRange a).drop k |>.map fun s => (maskAt (s.val + 1), zAt s)
  have hsteps_cons : ∀ (k : ℕ) (hk : k < a),
      stepsFrom k = (maskAt (k + 1), zAt ⟨k, hk⟩) :: stepsFrom (k + 1) := fun k hk => by
    unfold stepsFrom
    have hdrop : (List.finRange a).drop k = ⟨k, hk⟩ :: (List.finRange a).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hk])]
      simp
    rw [hdrop, List.map_cons]
  have hsteps_end : stepsFrom a = [] := by simp [stepsFrom]
  have hvalid_path : ∀ k ≤ a, ValidDeadlinePath spec.p r (maskAt k) (stepsFrom k) := by
    intro k
    induction hrem : a - k generalizing k with
    | zero =>
      intro hk
      have hka : k = a := by omega
      subst hka
      rw [hsteps_end, ValidDeadlinePath, hmask_full]
    | succ d ih =>
      intro hk
      have hka : k < a := by omega
      rw [hsteps_cons k hka, ValidDeadlinePath]
      have hstep := hmask_step k hka
      have hne_full : maskAt k ≠ fullMask a := by
        intro heq
        have hb : hasBit (maskAt k) (vSeq ⟨k, hka⟩).val = true := by
          rw [heq, hasBit_fullMask]; simp [(vSeq ⟨k, hka⟩).isLt]
        obtain ⟨_, hlt⟩ := (hasBit_bitmaskOf a _ _).mp hb
        simp [vSeq] at hlt
      refine ⟨hne_full, hstep.2, ?_, ih (k + 1) (by omega) (by omega)⟩
      -- Restriction proof: if `(maskAt k : ℤ) ≤ r`, then `zAt ⟨k, hka⟩ = 0`!
      intro hle_r
      have hlt_mext : maskAt k < predMask σ (le_of_lt hpa) (extElem ⟨0, hm_pos⟩) := by
        have : (maskAt k : ℤ) < (predMask σ (le_of_lt hpa) (extElem ⟨0, hm_pos⟩) : ℤ) :=
          lt_of_le_of_lt hle_r hrestr
        exact_mod_cast this
      have hnotsub : submask a (predMask σ (le_of_lt hpa) (extElem ⟨0, hm_pos⟩)) (maskAt k) = false := by
        cases hs : submask a (predMask σ (le_of_lt hpa) (extElem ⟨0, hm_pos⟩)) (maskAt k)
        · rfl
        · exfalso
          have hbound : ∀ i, hasBit (predMask σ (le_of_lt hpa) (extElem ⟨0, hm_pos⟩)) i = true → i < a :=
            fun i hi => ((hasBit_predMask σ (le_of_lt hpa) _ i).mp hi).1
          have := le_of_submask hs hbound
          omega
      have hex_u : ∃ u : Fin a, namedElem σ (le_of_lt hpa) u < extElem ⟨0, hm_pos⟩ ∧
          hasBit (maskAt k) u.val = false := by
        by_contra hall; push Not at hall
        have hsub_t : submask a (predMask σ (le_of_lt hpa) (extElem ⟨0, hm_pos⟩)) (maskAt k) = true := by
          rw [submask_iff]
          intro i hia hbi
          have hlt := ((hasBit_predMask σ (le_of_lt hpa) _ i).mp hbi).2
          cases hb : hasBit (maskAt k) i
          · exact (hall ⟨i, hia⟩ hlt hb).elim
          · rfl
        rw [hsub_t] at hnotsub; simp at hnotsub
      obtain ⟨u, hu_lt, hu_not⟩ := hex_u
      have hu_dl0 : deadline u = 0 := Nat.eq_zero_of_le_zero (hdl_le_of_lt u ⟨0, hm_pos⟩ hu_lt)
      have hu_dr_ge : k ≤ (dRank u).val := by
        by_contra hlt; push Not at hlt
        have : hasBit (maskAt k) u.val = true := (hasBit_bitmaskOf a _ _).mpr ⟨u.isLt, hlt⟩
        rw [hu_not] at this; simp at this
      have hvk_le : deadline (vSeq ⟨k, hka⟩) ≤ deadline u := by
        have := hvSeq_dl_mono ⟨k, hka⟩ (dRank u) (Fin.le_def.mpr hu_dr_ge)
        simpa [vSeq] using this
      dsimp only [zAt]; omega
  -- Evaluate `applySteps` on `stepsFrom 0` via the DP invariants!
  let RAt : ℕ → ℕ → ℕ := fun k s =>
    bitmaskOf a fun i => (dRank i).val < k ∧ deadline i ≤ s
  have hdp_steps : ∀ k ≤ a,
      applySteps spec (ideals spec.p) (stepsFrom k) (dpVec spec (dlAt k) (RAt k)) =
        dpVec spec (dlAt a) (RAt a) := by
    intro k
    induction hrem : a - k generalizing k with
    | zero =>
      intro hk; have hka : k = a := by omega
      rw [hka, hsteps_end]; rfl
    | succ d ih =>
      intro hk
      have hka : k < a := by omega
      rw [hsteps_cons k hka, applySteps,
        dpVec_KOp_iterate spec hpm.1 (dlAt k) (RAt k) (zAt ⟨k, hka⟩),
        hdlAt_succ k hka]
      -- Verify monotonicity `RAt k (dlAt k) ⊆ maskAt (k + 1)`:
      have hmono_filt : ∀ i < spec.p.length,
          hasBit ((fun s => if s ≤ dlAt k then RAt k s else RAt k (dlAt k)) (dlAt (k + 1))) i = true →
          hasBit (maskAt (k + 1)) i = true := by
        intro i hia hi
        rw [hasBit_bitmaskOf]
        dsimp only at hi
        split_ifs at hi
        · obtain ⟨_, hlt, _⟩ := (hasBit_bitmaskOf a _ i).mp hi
          exact ⟨hia, by omega⟩
        · obtain ⟨_, hlt, _⟩ := (hasBit_bitmaskOf a _ i).mp hi
          exact ⟨hia, by omega⟩
      rw [dpVec_vecFilter spec (t := dlAt (k + 1)) (R := fun s => if s ≤ dlAt k then RAt k s else RAt k (dlAt k))
        (aMask := maskAt (k + 1)) hmono_filt]
      -- Show the updated requirement function equals `RAt (k + 1)` on all `s ≤ dlAt (k + 1)`!
      have hreq_eq :
          dpVec spec (dlAt (k + 1))
            (fun s => if s < dlAt (k + 1) then (if s ≤ dlAt k then RAt k s else RAt k (dlAt k)) else maskAt (k + 1)) =
          dpVec spec (dlAt (k + 1)) (RAt (k + 1)) := by
        have hagree : ∀ s ≤ dlAt (k + 1),
            (if s < dlAt (k + 1) then (if s ≤ dlAt k then RAt k s else RAt k (dlAt k)) else maskAt (k + 1)) =
            RAt (k + 1) s := fun s hs => by
          have hdk1 : dlAt (k + 1) = deadline (vSeq ⟨k, hka⟩) := by simp [dlAt, hka]
          by_cases hlt : s < dlAt (k + 1)
          · simp only [hlt, ↓reduceIte]
            by_cases hle : s ≤ dlAt k
            · simp only [hle, ↓reduceIte]
              refine bitmaskOf_congr fun i => ?_
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
              · rintro ⟨h1, h2⟩
                refine ⟨?_, h2⟩
                by_contra hge
                have heq : (dRank i).val = k := by omega
                have hiv : i = vSeq ⟨k, hka⟩ := dRank.injective (by simpa [vSeq] using Fin.ext heq)
                rw [hiv, ← hdk1] at h2; omega
            · simp only [hle, ↓reduceIte]
              refine bitmaskOf_congr fun i => ?_
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨by omega, by omega⟩
              · rintro ⟨h1, h2⟩
                have hi_lt : (dRank i).val < k := by
                  by_contra hge
                  have heq : (dRank i).val = k := by omega
                  have hiv : i = vSeq ⟨k, hka⟩ := dRank.injective (by simpa [vSeq] using Fin.ext heq)
                  rw [hiv, ← hdk1] at h2; omega
                have hi_dl : deadline i ≤ dlAt k := by
                  have hk_pos : 0 < k := by omega
                  have hkm : k - 1 < a := by omega
                  have hdk : dlAt k = deadline (vSeq ⟨k - 1, hkm⟩) := by
                    dsimp only [dlAt]; simp [hk_pos, hkm]
                  rw [hdk]
                  have := hvSeq_dl_mono (dRank i) ⟨k - 1, hkm⟩ (Fin.le_def.mpr (by dsimp only; omega))
                  simpa [vSeq] using this
                exact ⟨hi_lt, hi_dl⟩
          · have hseq : s = dlAt (k + 1) := by omega
            subst hseq
            simp only [lt_irrefl, ↓reduceIte]
            refine bitmaskOf_congr fun i => ?_
            constructor
            · intro hi_lt
              refine ⟨hi_lt, ?_⟩
              rw [hdk1]
              have := hvSeq_dl_mono (dRank i) ⟨k, hka⟩ (Fin.le_def.mpr (by dsimp only; omega))
              simpa [vSeq] using this
            · exact fun h => h.1
        let Rnew : ℕ → ℕ := fun s =>
          if s < dlAt (k + 1) then (if s ≤ dlAt k then RAt k s else RAt k (dlAt k)) else maskAt (k + 1)
        change dpVec spec (dlAt (k + 1)) Rnew = dpVec spec (dlAt (k + 1)) (RAt (k + 1))
        ext j
        · by_cases hj : IsMaskIdeal spec.p j
          · simp only [dpVec, hj, ↓reduceIte]
            let e : ValidPartial spec.p (dlAt (k + 1)) Rnew j ≃ ValidPartial spec.p (dlAt (k + 1)) (RAt (k + 1)) j :=
              { toFun := fun x => ⟨x.ord, x.ord_resp, x.slot, x.slot_mono, fun s hs i hi =>
                  x.req_sat s hs i (by dsimp only [Rnew]; rwa [hagree s hs])⟩
                invFun := fun y => ⟨y.ord, y.ord_resp, y.slot, y.slot_mono, fun s hs i hi =>
                  y.req_sat s hs i (by dsimp only [Rnew] at hi; rwa [← hagree s hs])⟩
                left_inv := fun _ => ValidPartial.ext rfl rfl
                right_inv := fun _ => ValidPartial.ext rfl rfl }
            exact_mod_cast Fintype.card_congr e
          · simp [dpVec, hj]
        · by_cases hj : IsMaskIdeal spec.p j
          · simp only [dpVec, hj, ↓reduceIte]
            let e : ValidPartial spec.p (dlAt (k + 1)) Rnew j ≃ ValidPartial spec.p (dlAt (k + 1)) (RAt (k + 1)) j :=
              { toFun := fun x => ⟨x.ord, x.ord_resp, x.slot, x.slot_mono, fun s hs i hi =>
                  x.req_sat s hs i (by dsimp only [Rnew]; rwa [hagree s hs])⟩
                invFun := fun y => ⟨y.ord, y.ord_resp, y.slot, y.slot_mono, fun s hs i hi =>
                  y.req_sat s hs i (by dsimp only [Rnew] at hi; rwa [← hagree s hs])⟩
                left_inv := fun _ => ValidPartial.ext rfl rfl
                right_inv := fun _ => ValidPartial.ext rfl rfl }
            exact Fintype.sum_equiv e _ _ (fun _ => rfl)
          · simp [dpVec, hj]
      rw [hreq_eq]
      exact ih (k + 1) (by omega) (by omega)
  -- Check `RAt 0 = fun _ => 0` and `dlAt 0 = 0`:
  have hR0 : RAt 0 = fun _ => 0 := by
    funext s; apply Nat.eq_of_testBit_eq; intro k
    rw [← hasBit_eq_testBit, Nat.zero_testBit]
    cases hb : hasBit (RAt 0 s) k
    · rfl
    · exfalso; obtain ⟨_, hlt, _⟩ := (hasBit_bitmaskOf a _ k).mp hb; omega
  have happly_eq : applySteps spec (ideals spec.p) (stepsFrom 0)
      (svecEval (svecInit spec (ideals spec.p))) = dpVec spec (dlAt a) (RAt a) := by
    rw [dpVec_init spec hpm.1]
    have h0 := hdp_steps 0 (Nat.zero_le a)
    simpa [dlAt, hR0] using h0
  -- Now exhibit the exact bijection between the exterior fiber and `ValidPartial spec.p (dlAt a) (RAt a) (fullMask a)`!
  have hfull_id : IsMaskIdeal spec.p (fullMask a) :=
    ⟨fun i hi => by rw [hasBit_fullMask, decide_eq_true_eq] at hi; exact hi,
     fun i hia _ => by
       rw [submask_iff]; intro k hka _; rw [hasBit_fullMask, decide_eq_true_eq]; exact hka⟩
  have hpop_full : popcount a (fullMask a) = a := by
    rw [popcount_eq_card]
    have : (Finset.univ.filter fun i : Fin a => hasBit (fullMask a) i.val = true) = Finset.univ := by
      ext i; simp [hasBit_fullMask]
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hdl_le_dlAt : ∀ i : Fin a, deadline i ≤ dlAt a := fun i => by
    have ha_pos : 0 < a := by have := i.isLt; omega
    have hda : dlAt a = deadline (vSeq ⟨a - 1, by omega⟩) := by simp [dlAt, ha_pos]
    rw [hda]
    have := hvSeq_dl_mono (dRank i) ⟨a - 1, by omega⟩ (Fin.le_def.mpr (by dsimp only; have := (dRank i).isLt; omega))
    simpa [vSeq] using this
  have hdlAt_le_m : dlAt a ≤ m := by
    dsimp only [dlAt]; split_ifs with h1 h2
    · exact hdl_le_m _
    · omega
    · omega
  let Fiber := { f : LinExt P // restrictExt σ a f = e_ext }
  -- Helper: in any `f : Fiber`, `f.1 (extElem k1) < f.1 (extElem k2) ↔ k1 < k2`!
  have hfib_ext_lt : ∀ (f : Fiber) (k1 k2 : Fin m), f.1.1 (extElem k1) < f.1.1 (extElem k2) ↔ k1 < k2 := by
    intro f k1 k2
    rw [← restrictExt_lt_iff σ a f.1 (e_ext.1.symm k1) (e_ext.1.symm k2), f.2]
    simp
  -- Forward map `toPart : Fiber → ValidPartial spec.p (dlAt a) (RAt a) (fullMask a)`:
  let toPart : Fiber → ValidPartial spec.p (dlAt a) (RAt a) (fullMask a) := fun f => by
    let ordFun : {i : Fin a // hasBit (fullMask a) i.val = true} → Fin (popcount a (fullMask a)) :=
      fun u => ⟨(Finset.univ.filter fun j : Fin a => f.1.1 (namedElem σ (le_of_lt hpa) j) < f.1.1 (namedElem σ (le_of_lt hpa) u.1)).card, by
        rw [hpop_full]
        have hss : (Finset.univ.filter fun j : Fin a => f.1.1 (namedElem σ (le_of_lt hpa) j) < f.1.1 (namedElem σ (le_of_lt hpa) u.1)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          have : u.1 ∈ Finset.univ.filter fun j : Fin a => f.1.1 (namedElem σ (le_of_lt hpa) j) < f.1.1 (namedElem σ (le_of_lt hpa) u.1) := by
            rw [heq]; exact Finset.mem_univ _
          exact lt_irrefl _ (Finset.mem_filter.mp this).2
        simpa [Finset.card_univ] using Finset.card_lt_card hss⟩
    have hord_mono : ∀ u v : {i : Fin a // hasBit (fullMask a) i.val = true},
        f.1.1 (namedElem σ (le_of_lt hpa) u.1) < f.1.1 (namedElem σ (le_of_lt hpa) v.1) →
        ordFun u < ordFun v := fun u v hlt => by
      rw [Fin.lt_def]
      dsimp only [ordFun]
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact lt_trans hx hlt)]
      exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    have hord_inj : Function.Injective ordFun := fun u v h => by
      by_contra hne
      have hfne : f.1.1 (namedElem σ (le_of_lt hpa) u.1) ≠ f.1.1 (namedElem σ (le_of_lt hpa) v.1) := fun hf =>
        hne (Subtype.ext (Fin.ext (by
          have := σ.injective (f.1.1.injective hf)
          exact congrArg (Fin.val : Fin (Fintype.card P) → ℕ) this)))
      rcases lt_or_gt_of_ne hfne with hlt | hgt
      · exact ne_of_lt (hord_mono u v hlt) h
      · exact ne_of_gt (hord_mono v u hgt) h
    have hcard_S : Fintype.card {i : Fin a // hasBit (fullMask a) i.val = true} = popcount a (fullMask a) := by
      rw [popcount_eq_card, Fintype.card_subtype]
    let ordEq := Equiv.ofBijective ordFun
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hord_inj, by rw [hcard_S, Fintype.card_fin]⟩)
    have hsl_le_dl : ∀ i : Fin a,
        (Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) i)).card ≤ deadline i := by
      intro i
      by_cases hdm : deadline i < m
      · have hsub : (Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) i)) ⊆
            Finset.univ.filter fun k : Fin m => k.val < deadline i := by
          intro k hk
          have hfk : f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) i) := (Finset.mem_filter.mp hk).2
          have hfd : f.1.1 (namedElem σ (le_of_lt hpa) i) < f.1.1 (extElem ⟨deadline i, hdm⟩) :=
            f.1.2 (hdl_lt_ext i hdm)
          have hlt := (hfib_ext_lt f k ⟨deadline i, hdm⟩).mp (lt_trans hfk hfd)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hlt⟩
        have hcard_lt : (Finset.univ.filter fun k : Fin m => k.val < deadline i).card = deadline i := by
          refine (Finset.card_bij (fun k _ => k.val)
            (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun r hr => ⟨⟨r, lt_trans (Finset.mem_range.mp hr) hdm⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)).trans
            (Finset.card_range _)
        exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_lt)
      · have hdeq : deadline i = m := le_antisymm (hdl_le_m i) (not_lt.mp hdm)
        rw [hdeq]
        simpa [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
    let slotFun : {i : Fin a // hasBit (fullMask a) i.val = true} → Fin (dlAt a + 1) := fun u =>
      ⟨(Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) u.1)).card,
       Nat.lt_succ_of_le (le_trans (hsl_le_dl u.1) (hdl_le_dlAt u.1))⟩
    exact
      { ord := ordEq
        ord_resp := fun u v huv => hord_mono u v (f.1.2 ((hpm.2 u.1 v.1).mpr huv))
        slot := slotFun
        slot_mono := fun u v huv => by
          rw [Fin.le_def]
          have hf_le : f.1.1 (namedElem σ (le_of_lt hpa) u.1) ≤ f.1.1 (namedElem σ (le_of_lt hpa) v.1) := by
            by_contra hgt; push Not at hgt
            exact not_lt_of_ge huv (hord_mono v u hgt)
          dsimp only [slotFun]
          exact Finset.card_le_card fun k hk => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact lt_of_lt_of_le hk hf_le
        req_sat := fun s _ i hi => by
          obtain ⟨_, _, hdl_le_s⟩ := (hasBit_bitmaskOf a _ i.val).mp hi
          refine ⟨by rw [hasBit_fullMask]; exact decide_eq_true i.isLt, ?_⟩
          dsimp only [slotFun]
          exact le_trans (hsl_le_dl i) hdl_le_s }
  -- Inverse map `ofPart : ValidPartial spec.p (dlAt a) (RAt a) (fullMask a) → Fiber`:
  let ofPart : ValidPartial spec.p (dlAt a) (RAt a) (fullMask a) → Fiber := fun x => by
    let toSub : Fin a → {i : Fin a // hasBit (fullMask a) i.val = true} :=
      fun i => ⟨i, by rw [hasBit_fullMask]; simp [i.isLt]⟩
    let ordVal : Fin a → ℕ := fun i => (x.ord (toSub i)).val
    let slotVal : Fin a → ℕ := fun i => (x.slot (toSub i)).val
    have hslot_le_dl : ∀ i : Fin a, slotVal i ≤ deadline i := fun i => by
      have hi_mem : hasBit (RAt a (deadline i)) i.val = true :=
        (hasBit_bitmaskOf a _ i.val).mpr ⟨i.isLt, (dRank i).isLt, le_rfl⟩
      exact (x.req_sat (deadline i) (hdl_le_dlAt i) i hi_mem).2
    -- Raw rank function `posFun : P → Fin (Fintype.card P)`:
    let posVal : P → ℕ := fun u =>
      if h : (σ.symm u).val < a then
        ordVal ⟨(σ.symm u).val, h⟩ + slotVal ⟨(σ.symm u).val, h⟩
      else
        let k := e_ext.1 ⟨u, by omega⟩
        k.val + (Finset.univ.filter fun i : Fin a => slotVal i ≤ k.val).card
    have hpos_lt : ∀ u : P, posVal u < Fintype.card P := fun u => by
      dsimp only [posVal]
      split_ifs with h
      · have h1 : ordVal ⟨(σ.symm u).val, h⟩ < a := by
          dsimp only [ordVal]
          exact lt_of_lt_of_eq (x.ord (toSub ⟨(σ.symm u).val, h⟩)).isLt hpop_full
        have h2 : slotVal ⟨(σ.symm u).val, h⟩ ≤ m :=
          le_trans (hslot_le_dl _) (hdl_le_m _)
        omega
      · have h1 : (e_ext.1 ⟨u, by omega⟩).val < m := (e_ext.1 ⟨u, by omega⟩).isLt
        have h2 : (Finset.univ.filter fun i : Fin a => slotVal i ≤ (e_ext.1 ⟨u, by omega⟩).val).card ≤ a := by
          simpa [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset (Fin a)) _
        omega
    -- Key separation lemma between named `i` and exterior `k`:
    have hsep_lt : ∀ (i : Fin a) (k : Fin m),
        slotVal i ≤ k.val → ordVal i + slotVal i < k.val + (Finset.univ.filter fun j : Fin a => slotVal j ≤ k.val).card := by
      intro i k hsl
      have hcard_gt : ordVal i < (Finset.univ.filter fun j : Fin a => slotVal j ≤ k.val).card := by
        have hsub : (Finset.univ.filter fun j : Fin a => ordVal j ≤ ordVal i) ⊆
            Finset.univ.filter fun j : Fin a => slotVal j ≤ k.val := by
          intro j hj
          have ho : x.ord (toSub j) ≤ x.ord (toSub i) := Fin.le_def.mpr (Finset.mem_filter.mp hj).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Fin.le_def.mp (x.slot_mono _ _ ho)) hsl⟩
        have hcard_le : (Finset.univ.filter fun j : Fin a => ordVal j ≤ ordVal i).card = ordVal i + 1 := by
          refine (Finset.card_bij (fun j _ => ordVal j)
            (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
            (fun j1 _ j2 _ h => by
              have := x.ord.injective (Fin.ext h)
              exact congrArg Subtype.val this)
            (fun r hr => by
              have hpop_r : r < popcount a (fullMask a) := by
                have hlt1 : r < (x.ord (toSub i)).val + 1 := Finset.mem_range.mp hr
                have hlt2 : (x.ord (toSub i)).val < popcount a (fullMask a) := (x.ord (toSub i)).isLt
                omega
              let u := x.ord.symm ⟨r, hpop_r⟩
              refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · change (x.ord (toSub u.1)).val ≤ ordVal i
                have : toSub u.1 = u := Subtype.ext rfl
                rw [this, Equiv.apply_symm_apply]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
              · change (x.ord (toSub u.1)).val = r
                have : toSub u.1 = u := Subtype.ext rfl
                rw [this, Equiv.apply_symm_apply])).trans (Finset.card_range _)
        have := Finset.card_le_card hsub
        omega
      omega
    have hsep_gt : ∀ (i : Fin a) (k : Fin m),
        k.val < slotVal i → k.val + (Finset.univ.filter fun j : Fin a => slotVal j ≤ k.val).card < ordVal i + slotVal i := by
      intro i k hsl
      have hcard_le : (Finset.univ.filter fun j : Fin a => slotVal j ≤ k.val).card ≤ ordVal i := by
        have hsub : (Finset.univ.filter fun j : Fin a => slotVal j ≤ k.val) ⊆
            Finset.univ.filter fun j : Fin a => ordVal j < ordVal i := by
          intro j hj
          have hjle : slotVal j ≤ k.val := (Finset.mem_filter.mp hj).2
          have holt : ordVal j < ordVal i := by
            by_contra hge; push Not at hge
            have hsm := Fin.le_def.mp (x.slot_mono (toSub i) (toSub j) (Fin.le_def.mpr hge))
            dsimp only [slotVal] at hjle hsl; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, holt⟩
        have hcard_eq : (Finset.univ.filter fun j : Fin a => ordVal j < ordVal i).card = ordVal i := by
          refine (Finset.card_bij (fun j _ => ordVal j)
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun j1 _ j2 _ h => congrArg Subtype.val (x.ord.injective (Fin.ext h)))
            (fun r hr => by
              have hpop_r : r < popcount a (fullMask a) := lt_trans (Finset.mem_range.mp hr) (x.ord (toSub i)).isLt
              let u := x.ord.symm ⟨r, hpop_r⟩
              refine ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · change (x.ord (toSub u.1)).val < ordVal i
                have : toSub u.1 = u := Subtype.ext rfl
                rw [this, Equiv.apply_symm_apply]; exact Finset.mem_range.mp hr
              · change (x.ord (toSub u.1)).val = r
                have : toSub u.1 = u := Subtype.ext rfl
                rw [this, Equiv.apply_symm_apply])).trans (Finset.card_range _)
        exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_eq)
      omega
    let posFin : P → Fin (Fintype.card P) := fun u => ⟨posVal u, hpos_lt u⟩
    have hpos_inj : Function.Injective posFin := fun u1 u2 heq => by
      have hval : posVal u1 = posVal u2 := congrArg Fin.val heq
      dsimp only [posVal] at hval
      by_cases h1 : (σ.symm u1).val < a <;> by_cases h2 : (σ.symm u2).val < a
      · simp only [h1, h2, ↓reduceDIte] at hval
        let i1 : Fin a := ⟨(σ.symm u1).val, h1⟩
        let i2 : Fin a := ⟨(σ.symm u2).val, h2⟩
        have hi_eq : i1 = i2 := by
          by_contra hne
          have hone : ordVal i1 ≠ ordVal i2 := fun ho =>
            hne (congrArg Subtype.val (x.ord.injective (Fin.ext ho)))
          rcases lt_or_gt_of_ne hone with hlt | hgt
          · have hsm := Fin.le_def.mp (x.slot_mono (toSub i1) (toSub i2) (Fin.le_def.mpr (le_of_lt hlt)))
            dsimp only [ordVal, slotVal, i1, i2] at hval hlt hsm; omega
          · have hsm := Fin.le_def.mp (x.slot_mono (toSub i2) (toSub i1) (Fin.le_def.mpr (le_of_lt hgt)))
            dsimp only [ordVal, slotVal, i1, i2] at hval hgt hsm; omega
        have hval_i : (σ.symm u1).val = (σ.symm u2).val := congrArg (Fin.val : Fin a → ℕ) hi_eq
        exact σ.symm.injective (Fin.ext hval_i)
      · simp only [h1, h2, ↓reduceDIte] at hval
        let i1 : Fin a := ⟨(σ.symm u1).val, h1⟩
        let k2 : Fin m := e_ext.1 ⟨u2, by omega⟩
        rcases le_or_gt (slotVal i1) k2.val with hle | hgt
        · exact absurd hval (ne_of_lt (hsep_lt i1 k2 hle))
        · exact absurd hval (ne_of_gt (hsep_gt i1 k2 hgt))
      · simp only [h1, h2, ↓reduceDIte] at hval
        let i2 : Fin a := ⟨(σ.symm u2).val, h2⟩
        let k1 : Fin m := e_ext.1 ⟨u1, by omega⟩
        rcases le_or_gt (slotVal i2) k1.val with hle | hgt
        · exact absurd hval.symm (ne_of_lt (hsep_lt i2 k1 hle))
        · exact absurd hval.symm (ne_of_gt (hsep_gt i2 k1 hgt))
      · simp only [h1, h2, ↓reduceDIte] at hval
        let b1 : Exterior σ a := ⟨u1, by omega⟩
        let b2 : Exterior σ a := ⟨u2, by omega⟩
        have hk_eq : e_ext.1 b1 = e_ext.1 b2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hcard_le : (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b1).val).card ≤
                (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b2).val).card :=
              Finset.card_le_card fun j hj => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 (le_of_lt (Fin.lt_def.mp hlt))⟩
            have hlt' := Fin.lt_def.mp hlt
            dsimp only [b1, b2] at hcard_le hlt'; omega
          · have hcard_le : (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b2).val).card ≤
                (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b1).val).card :=
              Finset.card_le_card fun j hj => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 (le_of_lt (Fin.lt_def.mp hgt))⟩
            have hgt' := Fin.lt_def.mp hgt
            dsimp only [b1, b2] at hcard_le hgt'; omega
        exact congrArg Subtype.val (e_ext.1.injective hk_eq)
    let fEq : P ≃ Fin (Fintype.card P) := Equiv.ofBijective posFin
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpos_inj, by rw [Fintype.card_fin]⟩)
    have hf_lin : IsLinExt fEq := fun u1 u2 huv => by
      rw [Fin.lt_def]
      change posVal u1 < posVal u2
      dsimp only [posVal]
      by_cases h1 : (σ.symm u1).val < a <;> by_cases h2 : (σ.symm u2).val < a
      · simp only [h1, h2, ↓reduceDIte]
        let i1 : Fin a := ⟨(σ.symm u1).val, h1⟩
        let i2 : Fin a := ⟨(σ.symm u2).val, h2⟩
        have hnm : namedElem σ (le_of_lt hpa) i1 < namedElem σ (le_of_lt hpa) i2 := by
          unfold namedElem; simpa [i1, i2] using huv
        have hbit : hasBit (getNat spec.p i2.val) i1.val = true := (hpm.2 i1 i2).mp hnm
        have ho : x.ord (toSub i1) < x.ord (toSub i2) := x.ord_resp (toSub i1) (toSub i2) hbit
        have hs := Fin.le_def.mp (x.slot_mono (toSub i1) (toSub i2) (le_of_lt ho))
        have ho' := Fin.lt_def.mp ho
        dsimp only [ordVal, slotVal, i1, i2] at hs ho' ⊢; omega
      · simp only [h1, h2, ↓reduceDIte]
        let i1 : Fin a := ⟨(σ.symm u1).val, h1⟩
        let k2 : Fin m := e_ext.1 ⟨u2, by omega⟩
        have hnm : namedElem σ (le_of_lt hpa) i1 < extElem k2 := by
          unfold namedElem extElem; simpa [i1, k2] using huv
        exact hsep_lt i1 k2 (le_trans (hslot_le_dl i1) (hdl_le_of_lt i1 k2 hnm))
      · exfalso
        have hlt := Fin.lt_def.mp (hlin huv); omega
      · simp only [h1, h2, ↓reduceDIte]
        let b1 : Exterior σ a := ⟨u1, by omega⟩
        let b2 : Exterior σ a := ⟨u2, by omega⟩
        have hlt := Fin.lt_def.mp (e_ext.2 (show b1 < b2 from huv))
        have hcard_le : (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b1).val).card ≤
            (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b2).val).card :=
          Finset.card_le_card fun j hj => Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 (le_of_lt hlt)⟩
        dsimp only [b1, b2] at hlt hcard_le ⊢; omega
    let f : LinExt P := ⟨fEq, hf_lin⟩
    have hrestr_eq : restrictExt σ a f = e_ext := by
      -- Two linear extensions on `Exterior σ a` agreeing on all `<` comparisons are equal!
      have hlt_eq : ∀ b1 b2 : Exterior σ a, (restrictExt σ a f).1 b1 < (restrictExt σ a f).1 b2 ↔ e_ext.1 b1 < e_ext.1 b2 := by
        intro b1 b2
        rw [restrictExt_lt_iff]
        change posVal b1.1 < posVal b2.1 ↔ _
        have h1 : ¬ (σ.symm b1.1).val < a := not_lt.mpr b1.2
        have h2 : ¬ (σ.symm b2.1).val < a := not_lt.mpr b2.2
        simp only [posVal, h1, h2, ↓reduceDIte]
        constructor
        · intro hlt
          by_contra hnot; push Not at hnot
          have hcard_le : (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b2).val).card ≤
              (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b1).val).card :=
            Finset.card_le_card fun j hj => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 (Fin.le_def.mp hnot)⟩
          have hle' := Fin.le_def.mp hnot
          have hlt' : (e_ext.1 b1).val + (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b1).val).card <
              (e_ext.1 b2).val + (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b2).val).card := hlt
          omega
        · intro hlt
          have hlt' := Fin.lt_def.mp hlt
          have hcard_le : (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b1).val).card ≤
              (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b2).val).card :=
            Finset.card_le_card fun j hj => Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hj).2 (le_of_lt hlt')⟩
          change (e_ext.1 b1).val + (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b1).val).card <
              (e_ext.1 b2).val + (Finset.univ.filter fun j : Fin a => slotVal j ≤ (e_ext.1 b2).val).card
          omega
      apply Subtype.ext; apply Equiv.ext; intro b; apply Fin.ext
      -- Rank of `b` in any bijection `g : Exterior σ a ≃ Fin m` is `#{b' | g b' < g b}`!
      have hcard_fin : ∀ (g : Exterior σ a ≃ Fin m),
          (g b).val = (Finset.univ.filter fun b' : Exterior σ a => g b' < g b).card := fun g => by
        refine (Finset.card_range (g b).val).symm.trans ?_
        refine Finset.card_bij (fun r hr => g.symm ⟨r, lt_trans (Finset.mem_range.mp hr) (g b).isLt⟩)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.lt_def] using Finset.mem_range.mp hr⟩)
          (fun r1 _ r2 _ h => congrArg Fin.val (g.symm.injective h))
          (fun b' hb' => ⟨(g b').val, Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hb').2), by simp⟩)
      rw [hcard_fin (restrictExt σ a f).1, hcard_fin e_ext.1]
      congr 1; ext b'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt_eq]
    exact ⟨f, hrestr_eq⟩
  -- Prove `toPart` and `ofPart` are mutual inverses AND `partScore = extScore`!
  have hright_inv : ∀ x, toPart (ofPart x) = x := by
    intro x
    let toSub : Fin a → {i : Fin a // hasBit (fullMask a) i.val = true} :=
      fun i => ⟨i, by rw [hasBit_fullMask]; simp [i.isLt]⟩
    -- Notice in `ofPart x`, for named `i, j`: `f(nm i) < f(nm j) ↔ x.ord i < x.ord j`,
    -- and for named `i` and ext `k`: `f(ext k) < f(nm i) ↔ k.val < (x.slot i).val`!
    have hnm_lt : ∀ u v : {i : Fin a // hasBit (fullMask a) i.val = true},
        (ofPart x).1.1 (namedElem σ (le_of_lt hpa) u.1) < (ofPart x).1.1 (namedElem σ (le_of_lt hpa) v.1) ↔
        x.ord u < x.ord v := by
      intro u v
      rw [Fin.lt_def]
      have hu_lt : (σ.symm (namedElem σ (le_of_lt hpa) u.1)).val < a := by simp [namedElem, u.1.isLt]
      have hv_lt : (σ.symm (namedElem σ (le_of_lt hpa) v.1)).val < a := by simp [namedElem, v.1.isLt]
      have hpos_u : ((ofPart x).1.1 (namedElem σ (le_of_lt hpa) u.1)).val = (x.ord u).val + (x.slot u).val := by
        dsimp only [ofPart]
        rw [Equiv.ofBijective_apply]; dsimp only
        rw [dite_eq_left hu_lt]
        have hu1 : (⟨⟨(σ.symm (namedElem σ (le_of_lt hpa) u.1)).val, hu_lt⟩, by rw [hasBit_fullMask]; exact decide_eq_true hu_lt⟩ :
            {i : Fin a // hasBit (fullMask a) i.val = true}) = u := by
          apply Subtype.ext; apply Fin.ext; simp [namedElem]
        rw [hu1]
      have hpos_v : ((ofPart x).1.1 (namedElem σ (le_of_lt hpa) v.1)).val = (x.ord v).val + (x.slot v).val := by
        dsimp only [ofPart]
        rw [Equiv.ofBijective_apply]; dsimp only
        rw [dite_eq_left hv_lt]
        have hv1 : (⟨⟨(σ.symm (namedElem σ (le_of_lt hpa) v.1)).val, hv_lt⟩, by rw [hasBit_fullMask]; exact decide_eq_true hv_lt⟩ :
            {i : Fin a // hasBit (fullMask a) i.val = true}) = v := by
          apply Subtype.ext; apply Fin.ext; simp [namedElem]
        rw [hv1]
      rw [hpos_u, hpos_v]
      constructor
      · intro hlt
        by_contra hnot; push Not at hnot
        have hsl := Fin.le_def.mp (x.slot_mono v u hnot)
        have ho := Fin.le_def.mp hnot; omega
      · intro hlt
        have hsl := Fin.le_def.mp (x.slot_mono u v (le_of_lt hlt))
        have ho := Fin.lt_def.mp hlt; omega
    have hext_lt : ∀ (u : {i : Fin a // hasBit (fullMask a) i.val = true}) (k : Fin m),
        (ofPart x).1.1 (extElem k) < (ofPart x).1.1 (namedElem σ (le_of_lt hpa) u.1) ↔
        k.val < (x.slot u).val := by
      intro u k
      rw [Fin.lt_def]
      have hk_ge : ¬ (σ.symm (extElem k)).val < a := not_lt.mpr (hext_mem k)
      have hu_lt : (σ.symm (namedElem σ (le_of_lt hpa) u.1)).val < a := by simp [namedElem, u.1.isLt]
      have hk_eq : e_ext.1 ⟨extElem k, hext_mem k⟩ = k := by simp [extElem]
      have hu_eq : toSub u.1 = u := Subtype.ext rfl
      have hpos_k : ((ofPart x).1.1 (extElem k)).val =
          k.val + (Finset.univ.filter fun j : Fin a => (x.slot (toSub j)).val ≤ k.val).card := by
        dsimp only [ofPart]
        rw [Equiv.ofBijective_apply]; dsimp only
        rw [dite_eq_right hk_ge, hk_eq]
      have hpos_u : ((ofPart x).1.1 (namedElem σ (le_of_lt hpa) u.1)).val = (x.ord u).val + (x.slot u).val := by
        dsimp only [ofPart]
        rw [Equiv.ofBijective_apply]; dsimp only
        rw [dite_eq_left hu_lt]
        have hu1 : (⟨⟨(σ.symm (namedElem σ (le_of_lt hpa) u.1)).val, hu_lt⟩, by rw [hasBit_fullMask]; exact decide_eq_true hu_lt⟩ :
            {i : Fin a // hasBit (fullMask a) i.val = true}) = u := by
          apply Subtype.ext; apply Fin.ext; simp [namedElem]
        rw [hu1]
      rw [hpos_k, hpos_u]
      -- Reuse separation between `slot` and `k.val`!
      constructor
      · intro hlt
        by_contra hle; push Not at hle
        -- `x.slot u ≤ k.val`, so `ord u + slot u < k.val + #{slot ≤ k}`:
        have hcard_gt : (x.ord u).val < (Finset.univ.filter fun j : Fin a => (x.slot (toSub j)).val ≤ k.val).card := by
          have hsub : (Finset.univ.filter fun j : Fin a => (x.ord (toSub j)).val ≤ (x.ord u).val) ⊆
              Finset.univ.filter fun j : Fin a => (x.slot (toSub j)).val ≤ k.val := by
            intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              le_trans (Fin.le_def.mp (x.slot_mono _ _ (Fin.le_def.mpr (Finset.mem_filter.mp hj).2))) hle⟩
          have hcard_eq : (Finset.univ.filter fun j : Fin a => (x.ord (toSub j)).val ≤ (x.ord u).val).card = (x.ord u).val + 1 := by
            refine (Finset.card_bij (fun j _ => (x.ord (toSub j)).val)
              (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
              (fun _ _ _ _ h => congrArg Subtype.val (x.ord.injective (Fin.ext h)))
              (fun r hr => by
                have hrp : r < popcount a (fullMask a) := by
                  have h1 : r < (x.ord u).val + 1 := Finset.mem_range.mp hr
                  have h2 : (x.ord u).val < popcount a (fullMask a) := (x.ord u).isLt
                  omega
                let w := x.ord.symm ⟨r, hrp⟩
                refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · have : toSub w.1 = w := Subtype.ext rfl
                  rw [this, Equiv.apply_symm_apply]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
                · have : toSub w.1 = w := Subtype.ext rfl
                  rw [this, Equiv.apply_symm_apply])).trans (Finset.card_range _)
          have := Finset.card_le_card hsub; omega
        omega
      · intro hlt
        have hcard_le : (Finset.univ.filter fun j : Fin a => (x.slot (toSub j)).val ≤ k.val).card ≤ (x.ord u).val := by
          have hsub : (Finset.univ.filter fun j : Fin a => (x.slot (toSub j)).val ≤ k.val) ⊆
              Finset.univ.filter fun j : Fin a => (x.ord (toSub j)).val < (x.ord u).val := by
            intro j hj
            have hjl := (Finset.mem_filter.mp hj).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            by_contra hge; push Not at hge
            have := Fin.le_def.mp (x.slot_mono u (toSub j) (Fin.le_def.mpr hge)); omega
          have hcard_eq : (Finset.univ.filter fun j : Fin a => (x.ord (toSub j)).val < (x.ord u).val).card = (x.ord u).val := by
            refine (Finset.card_bij (fun j _ => (x.ord (toSub j)).val)
              (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
              (fun _ _ _ _ h => congrArg Subtype.val (x.ord.injective (Fin.ext h)))
              (fun r hr => by
                have hrp : r < popcount a (fullMask a) := lt_trans (Finset.mem_range.mp hr) (x.ord u).isLt
                let w := x.ord.symm ⟨r, hrp⟩
                refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · have : toSub w.1 = w := Subtype.ext rfl
                  rw [this, Equiv.apply_symm_apply]; exact Finset.mem_range.mp hr
                · have : toSub w.1 = w := Subtype.ext rfl
                  rw [this, Equiv.apply_symm_apply])).trans (Finset.card_range _)
          exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_eq)
        omega
    refine ValidPartial.ext (Equiv.ext fun u => Fin.ext ?_) (funext fun u => Fin.ext ?_)
    · change (Finset.univ.filter fun j : Fin a =>
        (ofPart x).1.1 (namedElem σ (le_of_lt hpa) j) < (ofPart x).1.1 (namedElem σ (le_of_lt hpa) u.1)).card = (x.ord u).val
      have heq_f : (Finset.univ.filter fun j : Fin a =>
          (ofPart x).1.1 (namedElem σ (le_of_lt hpa) j) < (ofPart x).1.1 (namedElem σ (le_of_lt hpa) u.1)) =
          Finset.univ.filter fun j : Fin a => (x.ord (toSub j)).val < (x.ord u).val := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hnm_lt (toSub j) u).trans Fin.lt_def
      rw [heq_f]
      refine (Finset.card_bij (fun j _ => (x.ord (toSub j)).val)
        (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h => congrArg Subtype.val (x.ord.injective (Fin.ext h)))
        (fun r hr => by
          have hrp : r < popcount a (fullMask a) := lt_trans (Finset.mem_range.mp hr) (x.ord u).isLt
          let w := x.ord.symm ⟨r, hrp⟩
          refine ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have : toSub w.1 = w := Subtype.ext rfl
            rw [this, Equiv.apply_symm_apply]; exact Finset.mem_range.mp hr
          · have : toSub w.1 = w := Subtype.ext rfl
            rw [this, Equiv.apply_symm_apply])).trans (Finset.card_range _)
    · change (Finset.univ.filter fun k : Fin m =>
        (ofPart x).1.1 (extElem k) < (ofPart x).1.1 (namedElem σ (le_of_lt hpa) u.1)).card = (x.slot u).val
      have heq_f : (Finset.univ.filter fun k : Fin m =>
          (ofPart x).1.1 (extElem k) < (ofPart x).1.1 (namedElem σ (le_of_lt hpa) u.1)) =
          Finset.univ.filter fun k : Fin m => k.val < (x.slot u).val := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hext_lt u k
      rw [heq_f]
      have hsl_le_m : (x.slot u).val ≤ m := le_trans (Nat.lt_succ_iff.mp (x.slot u).isLt) hdlAt_le_m
      refine (Finset.card_bij (fun k _ => k.val)
        (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hsl_le_m⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)).trans (Finset.card_range _)
  have hleft_inv : ∀ f, ofPart (toPart f) = f := by
    intro f
    apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro u; apply Fin.ext
    -- For any `u : P`, `(f.1.1 u).val = #{v : P | f.1.1 v < f.1.1 u}` = named before `u` + ext before `u`!
    have hsplit_card : (f.1.1 u).val =
        (Finset.univ.filter fun i : Fin a => f.1.1 (namedElem σ (le_of_lt hpa) i) < f.1.1 u).card +
        (Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 u).card := by
      have htot : (f.1.1 u).val = (Finset.univ.filter fun v : P => f.1.1 v < f.1.1 u).card := by
        refine (Finset.card_range (f.1.1 u).val).symm.trans ?_
        refine Finset.card_bij (fun r hr => f.1.1.symm ⟨r, lt_trans (Finset.mem_range.mp hr) (f.1.1 u).isLt⟩)
          (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.lt_def] using Finset.mem_range.mp hr⟩)
          (fun _ _ _ _ h => congrArg Fin.val (f.1.1.symm.injective h))
          (fun v hv => ⟨(f.1.1 v).val, Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hv).2), by simp⟩)
      rw [htot]
      let S_all := Finset.univ.filter fun v : P => f.1.1 v < f.1.1 u
      have hpart : S_all.card =
          (S_all.filter fun v => (σ.symm v).val < a).card +
          (S_all.filter fun v => ¬ (σ.symm v).val < a).card :=
        (Finset.card_filter_add_card_filter_not _).symm
      rw [hpart]
      congr 1
      · refine Finset.card_bij (fun v hv => ⟨(σ.symm v).val, (Finset.mem_filter.mp hv).2⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            have hnm : namedElem σ (le_of_lt hpa) ⟨(σ.symm v).val, (Finset.mem_filter.mp hv).2⟩ = v := by
              unfold namedElem; exact σ.apply_symm_apply v
            rwa [hnm]⟩)
          (fun _ _ _ _ h => σ.symm.injective (Fin.ext (congrArg (Fin.val : Fin a → ℕ) h)))
          (fun i hi => ⟨namedElem σ (le_of_lt hpa) i, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, by simp [namedElem, i.isLt]⟩,
            by ext; simp [namedElem]⟩)
      · refine Finset.card_bij (fun v hv => e_ext.1 ⟨v, not_lt.mp (Finset.mem_filter.mp hv).2⟩)
          (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
            simpa [extElem] using h1⟩)
          (fun _ _ _ _ h => congrArg Subtype.val (e_ext.1.injective h))
          (fun k hk => ⟨extElem k, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, not_lt.mpr (hext_mem k)⟩,
            by simp [extElem]⟩)
    rw [hsplit_card]
    by_cases hu : (σ.symm u).val < a
    · have hnm : namedElem σ (le_of_lt hpa) ⟨(σ.symm u).val, hu⟩ = u := by
        unfold namedElem; exact σ.apply_symm_apply u
      change (if h : (σ.symm u).val < a then _ else _) = _
      simp only [hu, ↓reduceDIte]
      change (Finset.univ.filter fun j : Fin a => f.1.1 (namedElem σ (le_of_lt hpa) j) < f.1.1 (namedElem σ (le_of_lt hpa) ⟨(σ.symm u).val, hu⟩)).card +
        (Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) ⟨(σ.symm u).val, hu⟩)).card = _
      rw [hnm]
    · change (if h : (σ.symm u).val < a then _ else _) = _
      simp only [hu, ↓reduceDIte]
      let k0 : Fin m := e_ext.1 ⟨u, not_lt.mp hu⟩
      have hext_k0 : extElem k0 = u := by simp [extElem, k0]
      have hcard_ext : (Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 u).card = k0.val := by
        rw [← hext_k0]
        have hf_eq : (Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 (extElem k0)) =
            Finset.univ.filter fun k : Fin m => k.val < k0.val := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hfib_ext_lt, Fin.lt_def]
        rw [hf_eq]
        refine (Finset.card_bij (fun k _ => k.val)
          (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun r hr => ⟨⟨r, lt_trans (Finset.mem_range.mp hr) k0.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)).trans (Finset.card_range _)
      have hcard_nm : (Finset.univ.filter fun i : Fin a =>
            ((toPart f).slot ⟨i, by rw [hasBit_fullMask]; simp [i.isLt]⟩).val ≤ k0.val) =
          Finset.univ.filter fun i : Fin a => f.1.1 (namedElem σ (le_of_lt hpa) i) < f.1.1 u := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hext_k0]
        change (Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) i)).card ≤ k0.val ↔ _
        constructor
        · intro hle
          by_contra hnot; push Not at hnot
          have hne : f.1.1 (extElem k0) ≠ f.1.1 (namedElem σ (le_of_lt hpa) i) := fun h => by
            have := f.1.1.injective h
            have h1 := hext_mem k0
            rw [this] at h1; simp [namedElem] at h1; omega
          have hgt : f.1.1 (extElem k0) < f.1.1 (namedElem σ (le_of_lt hpa) i) := lt_of_le_of_ne hnot hne
          have hsub : (Finset.univ.filter fun k : Fin m => k.val ≤ k0.val) ⊆
              Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) i) := by
            intro k hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases lt_or_eq_of_le (Finset.mem_filter.mp hk).2 with hlt | heq
            · exact lt_trans ((hfib_ext_lt f k k0).mpr (Fin.lt_def.mpr hlt)) hgt
            · rw [Fin.ext heq]; exact hgt
          have hcard_k0 : (Finset.univ.filter fun k : Fin m => k.val ≤ k0.val).card = k0.val + 1 := by
            refine (Finset.card_bij (fun k _ => k.val)
              (fun k hk => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2))
              (fun _ _ _ _ h => Fin.ext h)
              (fun r hr => ⟨⟨r, by have := Finset.mem_range.mp hr; have := k0.isLt; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)⟩, rfl⟩)).trans
              (Finset.card_range _)
          have := Finset.card_le_card hsub; omega
        · intro hlt
          have hsub : (Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) i)) ⊆
              Finset.univ.filter fun k : Fin m => k.val < k0.val := by
            intro k hk
            have := (hfib_ext_lt f k k0).mp (lt_trans (Finset.mem_filter.mp hk).2 hlt)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp this⟩
          have hcard_k0 : (Finset.univ.filter fun k : Fin m => k.val < k0.val).card = k0.val := by
            refine (Finset.card_bij (fun k _ => k.val)
              (fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun r hr => ⟨⟨r, lt_trans (Finset.mem_range.mp hr) k0.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)).trans (Finset.card_range _)
          exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_k0)
      rw [hcard_ext, add_comm]
      congr 1
      exact congrArg Finset.card hcard_nm
  let eFib : Fiber ≃ ValidPartial spec.p (dlAt a) (RAt a) (fullMask a) :=
    { toFun := toPart, invFun := ofPart, left_inv := hleft_inv, right_inv := hright_inv }
  -- Prove `partScore spec (dlAt a) (fullMask a) (toPart f) = extScore spec σ hpa f.1`!
  have hscore_eq : ∀ f : Fiber,
      partScore spec (dlAt a) (fullMask a) (toPart f) = extScore spec σ hpa f.1 := by
    intro f
    let toSub : Fin a → {i : Fin a // hasBit (fullMask a) i.val = true} :=
      fun i => ⟨i, by rw [hasBit_fullMask]; simp [i.isLt]⟩
    have hrank_eq : ∀ i : Fin a,
        ((toPart f).ord (toSub i)).val + 1 + ((toPart f).slot (toSub i)).val =
        rank f.1 (namedElem σ (le_of_lt hpa) i) := fun i => by
      have hli := congrArg (fun g : Fiber => (g.1.1 (namedElem σ (le_of_lt hpa) i)).val) (hleft_inv f)
      have hi_lt : (σ.symm (namedElem σ (le_of_lt hpa) i)).val < a := by simp [namedElem, i.isLt]
      have hval_eq : ((toPart f).ord (toSub i)).val + ((toPart f).slot (toSub i)).val =
          (f.1.1 (namedElem σ (le_of_lt hpa) i)).val := by
        dsimp only [ofPart, namedElem, toSub] at hli
        simp only [Equiv.ofBijective_apply, Equiv.symm_apply_apply, i.isLt, ↓reduceDIte] at hli
        exact hli
      unfold rank; omega
    have hord_lt_iff : ∀ u v : {i : Fin a // hasBit (fullMask a) i.val = true},
        (toPart f).ord u < (toPart f).ord v ↔
        f.1.1 (namedElem σ (le_of_lt hpa) u.1) < f.1.1 (namedElem σ (le_of_lt hpa) v.1) := by
      intro u v
      constructor
      · intro hlt
        by_contra hnot; push Not at hnot
        rcases lt_or_eq_of_le hnot with hgt | heq
        · have hrev : (toPart f).ord v < (toPart f).ord u := by
            rw [Fin.lt_def]
            dsimp only [toPart]
            simp only [Equiv.ofBijective_apply]
            refine Finset.card_lt_card ?_
            rw [Finset.ssubset_iff_of_subset (fun x hx => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact lt_trans hx hgt)]
            exact ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
          exact lt_asymm hlt hrev
        · have : u = v := Subtype.ext (Fin.ext (congrArg (Fin.val : Fin (Fintype.card P) → ℕ) (σ.injective (f.1.1.injective heq.symm))))
          subst this; exact lt_irrefl _ hlt
      · intro hlt
        rw [Fin.lt_def]
        dsimp only [toPart]
        simp only [Equiv.ofBijective_apply]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact lt_trans hx hlt)]
        exact ⟨u.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    unfold partScore extScore
    rw [remainingRank_fullMask spec, mul_zero, add_zero]
    -- 1. Rank sum:
    have h1 : (∑ u : {i : Fin a // hasBit (fullMask a) i.val = true},
          getInt spec.ranks u.1.val * (((toPart f).ord u).val + 1 + ((toPart f).slot u).val : ℤ)) =
        ∑ i : Fin a, getInt spec.ranks i.val * (rank f.1 (namedElem σ (le_of_lt hpa) i) : ℤ) := by
      refine Finset.sum_bij (fun u _ => u.1) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Subtype.ext h) (fun i _ => ⟨toSub i, Finset.mem_univ _, rfl⟩)
        (fun u _ => by
          have : toSub u.1 = u := Subtype.ext rfl
          have hr := hrank_eq u.1; rw [this] at hr
          congr 1; exact_mod_cast hr)
    -- 2. Vote sum:
    have h2 : (∑ u : {i : Fin a // hasBit (fullMask a) i.val = true},
          if h : 0 < u.1.val then
            if ∀ hu' : hasBit (fullMask a) (u.1.val - 1) = true,
                (toPart f).ord u < (toPart f).ord ⟨⟨u.1.val - 1, by omega⟩, hu'⟩ then
              getInt spec.votes (u.1.val - 1)
            else 0
          else 0) =
        ∑ i : Fin (a - 1),
          if f.1.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
              f.1.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
            getInt spec.votes i.val
          else 0 := by
      have hre : (∑ u : {i : Fin a // hasBit (fullMask a) i.val = true},
            if h : 0 < u.1.val then
              if ∀ hu' : hasBit (fullMask a) (u.1.val - 1) = true,
                  (toPart f).ord u < (toPart f).ord ⟨⟨u.1.val - 1, by omega⟩, hu'⟩ then
                getInt spec.votes (u.1.val - 1)
              else 0
            else 0) =
          ∑ i : Fin a, if h : 0 < i.val then
            if f.1.1 (namedElem σ (le_of_lt hpa) i) <
                f.1.1 (namedElem σ (le_of_lt hpa) ⟨i.val - 1, by omega⟩) then
              getInt spec.votes (i.val - 1)
            else 0
          else 0 := by
        refine Finset.sum_bij (fun u _ => u.1) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Subtype.ext h) (fun i _ => ⟨toSub i, Finset.mem_univ _, rfl⟩)
          (fun u _ => by
            by_cases hpos : 0 < u.1.val
            · simp only [hpos, ↓reduceDIte]
              have hbit_prev : hasBit (fullMask a) (u.1.val - 1) = true := by
                rw [hasBit_fullMask]; simp [show u.1.val - 1 < a by omega]
              have hiff : (∀ hu' : hasBit (fullMask a) (u.1.val - 1) = true,
                  (toPart f).ord u < (toPart f).ord ⟨⟨u.1.val - 1, by omega⟩, hu'⟩) ↔
                  f.1.1 (namedElem σ (le_of_lt hpa) u.1) <
                    f.1.1 (namedElem σ (le_of_lt hpa) ⟨u.1.val - 1, by omega⟩) :=
                ⟨fun h => (hord_lt_iff u ⟨⟨u.1.val - 1, by omega⟩, hbit_prev⟩).mp (h hbit_prev),
                 fun h hu' => (hord_lt_iff u ⟨⟨u.1.val - 1, by omega⟩, hu'⟩).mpr h⟩
              simp only [hiff]
            · simp [hpos])
      rw [hre]
      have hshift : ∀ (n : ℕ) (g : ℕ → ℤ),
          (∑ i : Fin n, if 0 < i.val then g (i.val - 1) else 0) =
          ∑ i : Fin (n - 1), g i.val := by
        intro n g
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by
            have h1 := (Finset.mem_filter.mp hi).2; have h2 := i.isLt; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i1 hi1 i2 hi2 h => by
            have h1 := (Finset.mem_filter.mp hi1).2
            have h2 := (Finset.mem_filter.mp hi2).2
            have hv : i1.val - 1 = i2.val - 1 := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨j.val + 1, by have := j.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, Fin.ext (by simp)⟩)
          (fun _ _ => rfl)
      have hre_g : (∑ i : Fin a, if h : 0 < i.val then
            if f.1.1 (namedElem σ (le_of_lt hpa) i) <
                f.1.1 (namedElem σ (le_of_lt hpa) ⟨i.val - 1, by omega⟩) then
              getInt spec.votes (i.val - 1)
            else 0
          else 0) =
          ∑ i : Fin a, if 0 < i.val then
            (if h1 : i.val - 1 + 1 < a then
              if f.1.1 (namedElem σ (le_of_lt hpa) ⟨i.val - 1 + 1, h1⟩) <
                  f.1.1 (namedElem σ (le_of_lt hpa) ⟨i.val - 1, by omega⟩) then
                getInt spec.votes (i.val - 1)
              else 0
             else 0)
          else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hpos : 0 < i.val
        · have h1 : i.val - 1 + 1 < a := by have := i.isLt; omega
          have hi_eq : (⟨i.val - 1 + 1, h1⟩ : Fin a) = i := Fin.ext (by dsimp only; omega)
          simp only [hpos, h1, ↓reduceDIte, ↓reduceIte, hi_eq]
        · simp [hpos]
      rw [hre_g, hshift a (fun k => if h1 : k + 1 < a then
        if f.1.1 (namedElem σ (le_of_lt hpa) ⟨k + 1, h1⟩) <
            f.1.1 (namedElem σ (le_of_lt hpa) ⟨k, by omega⟩) then
          getInt spec.votes k
        else 0
      else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : i.val + 1 < a := by have := i.isLt; omega
      simp [h1]
    -- 3. Bonus term:
    have h3 : (if ∃ h1 : 1 < a, ∃ hj1 : hasBit (fullMask a) 1 = true,
          ((toPart f).slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
          (let bm := bitmaskOf a fun k =>
              ∃ hjk : hasBit (fullMask a) k.val = true, (toPart f).ord ⟨k, hjk⟩ < (toPart f).ord ⟨⟨1, h1⟩, hj1⟩
           bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)
        then spec.bonus else 0) = (if isBonusExt σ hpa f.1 then spec.bonus else 0) := by
      have hiff : (∃ h1 : 1 < a, ∃ hj1 : hasBit (fullMask a) 1 = true,
          ((toPart f).slot ⟨⟨1, h1⟩, hj1⟩).val = 0 ∧
          (let bm := bitmaskOf a fun k =>
              ∃ hjk : hasBit (fullMask a) k.val = true, (toPart f).ord ⟨k, hjk⟩ < (toPart f).ord ⟨⟨1, h1⟩, hj1⟩
           bm = 0 ∨ bm = 1 ∨ bm = 5 ∨ bm = 9)) ↔ isBonusExt σ hpa f.1 := by
        unfold isBonusExt
        constructor
        · rintro ⟨h1, hj1, hsl0, hbm⟩
          refine ⟨h1, fun u hua => ?_, ?_⟩
          · let k : Fin m := e_ext.1 ⟨u, hua⟩
            have hku : extElem k = u := by simp [extElem, k]
            rw [← hku]
            by_contra hnot; push Not at hnot
            have hne : f.1.1 (extElem k) ≠ f.1.1 (namedElem σ (le_of_lt hpa) ⟨1, h1⟩) := fun heq => by
              have hfeq := f.1.1.injective heq
              have hk := hext_mem k; rw [hfeq] at hk; simp [namedElem] at hk; omega
            have hlt : f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) ⟨1, h1⟩) := lt_of_le_of_ne hnot hne
            have hpos : 0 < ((toPart f).slot ⟨⟨1, h1⟩, hj1⟩).val :=
              Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
            omega
          · have hbm_eq : (bitmaskOf a fun k =>
                ∃ hjk : hasBit (fullMask a) k.val = true, (toPart f).ord ⟨k, hjk⟩ < (toPart f).ord ⟨⟨1, h1⟩, hj1⟩) =
              bitmaskOf a fun i => f.1.1 (namedElem σ (le_of_lt hpa) i) < f.1.1 (namedElem σ (le_of_lt hpa) ⟨1, h1⟩) := by
              refine bitmaskOf_congr fun i => ?_
              have hi_b : hasBit (fullMask a) i.val = true := by rw [hasBit_fullMask]; simp [i.isLt]
              exact ⟨fun ⟨hjk, hlt⟩ => (hord_lt_iff ⟨i, hjk⟩ ⟨⟨1, h1⟩, hj1⟩).mp hlt,
                fun hlt => ⟨hi_b, (hord_lt_iff ⟨i, hi_b⟩ ⟨⟨1, h1⟩, hj1⟩).mpr hlt⟩⟩
            rwa [← hbm_eq]
        · rintro ⟨h1, hbefore, hbm⟩
          have hj1 : hasBit (fullMask a) 1 = true := by rw [hasBit_fullMask]; exact decide_eq_true h1
          refine ⟨h1, hj1, ?_, ?_⟩
          · change (Finset.univ.filter fun k : Fin m => f.1.1 (extElem k) < f.1.1 (namedElem σ (le_of_lt hpa) ⟨1, h1⟩)).card = 0
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro k _; exact not_lt_of_gt (hbefore (extElem k) (hext_mem k))
          · have hbm_eq : (bitmaskOf a fun k =>
                ∃ hjk : hasBit (fullMask a) k.val = true, (toPart f).ord ⟨k, hjk⟩ < (toPart f).ord ⟨⟨1, h1⟩, hj1⟩) =
              bitmaskOf a fun i => f.1.1 (namedElem σ (le_of_lt hpa) i) < f.1.1 (namedElem σ (le_of_lt hpa) ⟨1, h1⟩) := by
              refine bitmaskOf_congr fun i => ?_
              have hi_b : hasBit (fullMask a) i.val = true := by rw [hasBit_fullMask]; exact decide_eq_true i.isLt
              exact ⟨fun ⟨hjk, hlt⟩ => (hord_lt_iff ⟨i, hjk⟩ ⟨⟨1, h1⟩, hj1⟩).mp hlt,
                fun hlt => ⟨hi_b, (hord_lt_iff ⟨i, hi_b⟩ ⟨⟨1, h1⟩, hj1⟩).mpr hlt⟩⟩
            rwa [hbm_eq]
      simp only [hiff]
    rw [h1, h2, h3]
  -- Step-count telescoping sum: `(stepsFrom 0 |>.map Prod.snd).sum = dlAt a ≤ m = card P - a`!
  have hsum_steps : ∀ k ≤ a, (stepsFrom k |>.map Prod.snd).sum + dlAt k = dlAt a := by
    intro k
    induction hrem : a - k generalizing k with
    | zero =>
      intro hk; have hka : k = a := by omega
      rw [hka, hsteps_end]; simp
    | succ d ih =>
      intro hk
      have hka : k < a := by omega
      rw [hsteps_cons k hka, List.map_cons, List.sum_cons]
      have h1 := ih (k + 1) (by omega) (by omega)
      have h2 := hdlAt_succ k hka
      omega
  have hsum_le : ((stepsFrom 0).map Prod.snd).sum ≤ Fintype.card P - a := by
    have h0 := hsum_steps 0 (Nat.zero_le a)
    simp only [dlAt, lt_self_iff_false, ↓reduceDIte, add_zero] at h0
    rw [hm_eq] at hdlAt_le_m
    exact le_trans (le_of_eq h0) hdlAt_le_m
  -- Conclude!
  refine ⟨stepsFrom 0, ?_, hsum_le, ?_⟩
  · simpa [hmask0] using hvalid_path 0 (Nat.zero_le a)
  · rw [happly_eq]
    have hdp_full : (dpVec spec (dlAt a) (RAt a) (fullMask a)).2 =
        ∑ x : ValidPartial spec.p (dlAt a) (RAt a) (fullMask a), partScore spec (dlAt a) (fullMask a) x := by
      simp [dpVec, hfull_id]
    rw [hdp_full, ← Fintype.sum_equiv eFib (fun f : Fiber => extScore spec σ hpa f.1)
      (fun x => partScore spec (dlAt a) (fullMask a) x) (fun f => (hscore_eq f).symm)]
    refine Finset.sum_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun f _ => ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩, rfl⟩)
      (fun _ _ => rfl)

/-! ## 3. Expectation Soundness and the Six Real-Valued Prefix Certificate Theorems -/

/-- **Main expectation soundness theorem**: if `checkRowCert p mode r z tree = true` and every
    exterior-minimal element satisfies `r < predMask u`, then `0 < expect P (extScore ...)`. -/
theorem expect_extScore_pos {σ : Fin (Fintype.card P) ≃ P} {p : List ℕ} {mode : RowMode}
    {r : ℤ} {z : List ℕ} {tree : OrderTree}
    (hpa : p.length < Fintype.card P)
    (hpm : PrefixMatches σ p (le_of_lt hpa))
    (hlin : IsLinExt σ.symm)
    (hrestr : ∀ u : P, p.length ≤ (σ.symm u).val →
      (∀ v : P, p.length ≤ (σ.symm v).val → ¬ (v < u)) →
      r < (predMask σ (le_of_lt hpa) u : ℤ))
    (hcert : checkRowCert p mode r z tree = true) :
    let spec := formSpec p mode z
    have hsp : spec.p.length < Fintype.card P := by cases mode <;> exact hpa
    (0 : ℝ) < expect P (fun f => (extScore spec σ hsp f : ℝ)) := by
  classical
  let spec := formSpec p mode z
  have hspec_p : spec.p = p := by cases mode <;> rfl
  have hsp : spec.p.length < Fintype.card P := by rw [hspec_p]; exact hpa
  have hpm' : PrefixMatches σ spec.p (le_of_lt hsp) := by
    revert hsp; rw [hspec_p]; intro _; exact hpm
  -- Show the integer sum over all `f : LinExt P` is strictly positive by fiberwise decomposition!
  have hsum_pos : (0 : ℤ) < ∑ f : LinExt P, extScore spec σ hsp f := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := restrictExt σ spec.p.length)
      (t := (Finset.univ : Finset (LinExt (Exterior σ spec.p.length))))
      (fun _ _ => Finset.mem_univ _)]
    have hne : (Finset.univ : Finset (LinExt (Exterior σ spec.p.length))).Nonempty :=
      Finset.univ_nonempty_iff.mpr (linExt_nonempty _)
    refine Finset.sum_pos (fun e_ext _ => ?_) hne
    have hm_pos : 0 < Fintype.card (Exterior σ spec.p.length) := by
      rw [card_exterior σ (le_of_lt hsp)]; omega
    -- `e_ext.1.symm 0` is minimal in `Exterior σ spec.p.length`!
    let b0 := e_ext.1.symm ⟨0, hm_pos⟩
    have hb0_min : ∀ v : P, spec.p.length ≤ (σ.symm v).val → ¬ (v < b0.1) := by
      intro v hv hlt
      have hlt_ext := e_ext.2 (show (⟨v, hv⟩ : Exterior σ spec.p.length) < b0 from hlt)
      simp only [b0, Equiv.apply_symm_apply] at hlt_ext
      exact Nat.not_lt_zero _ (Fin.lt_def.mp hlt_ext)
    have hrestr_e : r < (predMask σ (le_of_lt hsp) b0.1 : ℤ) := by
      have h1 := hrestr b0.1 (by rw [← hspec_p]; exact b0.2) (fun v hv => hb0_min v (by rw [hspec_p]; exact hv))
      rw [predMask_eq_of_eq σ (congrArg List.length hspec_p) (le_of_lt hsp) (le_of_lt hpa) b0.1]
      exact h1
    obtain ⟨steps, hpath, _, hfib⟩ := fiber_sum_extScore spec hsp hpm' hlin e_ext hrestr_e
    rw [hfib]
    have hpath_p : ValidDeadlinePath p r 0 steps := by rwa [← hspec_p]
    have hpos := checkRowCert_applySteps_pos hpm.1 hcert hpath_p
    revert hpos
    simp only [spec]
    cases mode <;> exact id
  unfold expect
  refine div_pos ?_ (linExtCard_pos_real P)
  have hcast : (∑ f : LinExt P, (extScore spec σ hsp f : ℝ)) =
      ((∑ f : LinExt P, extScore spec σ hsp f : ℤ) : ℝ) := by push_cast; rfl
  rw [hcast]
  exact Int.cast_pos.mpr hsum_pos

/-- Helper: `getInt (xs.map f) i` for `i < xs.length`. -/
lemma getInt_map_range {n : ℕ} (f : ℕ → ℤ) {i : ℕ} (hi : i < n) :
    getInt ((List.range n).map f) i = f i := by
  have haux : ∀ (l : List ℤ) (k : ℕ) (hk : k < l.length), getInt l k = l[k] := by
    intro l; induction l with
    | nil => intro _ hk; simp at hk
    | cons x xs ih =>
      intro k hk
      cases k with
      | zero => rfl
      | succ k => exact ih k (by simpa using hk)
  rw [haux _ i (by simp [hi])]
  simp

lemma getInt_addAt (xs : List ℤ) (idx : ℕ) (delta : ℤ) (i : ℕ) (hidx : idx < xs.length) :
    getInt (addAt xs idx delta) i = getInt xs i + if i = idx then delta else 0 := by
  induction xs generalizing idx i with
  | nil => simp at hidx
  | cons x rest ih =>
    cases idx with
    | zero =>
      cases i with
      | zero => simp [addAt, getInt]
      | succ i => simp [addAt, getInt]
    | succ idx =>
      cases i with
      | zero => simp [addAt, getInt]
      | succ i =>
        simp only [addAt, getInt]
        rw [ih idx i (by simpa using hidx)]
        simp

/-- Helper: evaluate the `foldl` sums in `formSpec` as `Finset.sum`s. -/
lemma foldl_range_int (n : ℕ) (f : ℕ → ℤ) (init : ℤ) :
    (List.range n).foldl (fun acc i => acc + f i) init = init + ∑ i : Fin n, f i.val := by
  induction n generalizing init with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    ring

lemma foldl_range_int_sub (n : ℕ) (f : ℕ → ℤ) (init : ℤ) :
    (List.range n).foldl (fun acc i => acc - f i) init = init - ∑ i : Fin n, f i.val := by
  have h := foldl_range_int n (fun i => -f i) init
  have h1 : (List.range n).foldl (fun acc i => acc - f i) init =
      (List.range n).foldl (fun acc i => acc + -f i) init := by
    congr 1
  rw [h1, h, Finset.sum_neg_distrib]; ring

/-- Under `N(P, σ) ≤ qCut = 311/1000`, the common base score part of `formSpec p mode z`
    (displacement + consecutive votes + consecutive gaps) has expectation `≤ 0`! -/
lemma expect_formSpec_base_nonpos {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {p : List ℕ} (hpa : p.length < Fintype.card P) (z : List ℕ) :
    let a := p.length
    let h := fun i : Fin a => expRank P (namedElem σ (le_of_lt hpa) i)
    (∑ i : Fin a, (getNat z i.val : ℝ) * (h i - (((i.val + 1 : ℕ) : ℝ) + 975 / 1000))) +
    (∑ i : Fin (a - 1), (getNat z (a + i.val) : ℝ) *
      (probLt P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩)
                (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) - 311 / 1000)) +
    (∑ i : Fin (a - 1), (getNat z (2 * a - 1 + i.val) : ℝ) *
      (h ⟨i.val, by omega⟩ - h ⟨i.val + 1, by omega⟩ + 789 / 1000)) ≤ 0 := by
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have h1 : (∑ i : Fin p.length, (getNat z i.val : ℝ) *
      (expRank P (namedElem σ (le_of_lt hpa) i) - (((i.val + 1 : ℕ) : ℝ) + 975 / 1000))) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    have hdisp := prop_disp_lt_975 hord hnb ⟨i.val, by omega⟩
    rw [abs_lt] at hdisp
    unfold namedElem; linarith
  have h2 : (∑ i : Fin (p.length - 1), (getNat z (p.length + i.val) : ℝ) *
      (probLt P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩)
                (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) - 311 / 1000)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    have hcon := consec_probLt_and_strict_of_le_third hord hnb3 (show i.val + 1 < Fintype.card P by omega)
    have hle : probLt P (σ ⟨i.val + 1, by omega⟩) (σ ⟨i.val, by omega⟩) ≤ 311 / 1000 :=
      le_trans hcon.1 (by simpa [qCut] using hnb)
    unfold namedElem; linarith
  have h3 : (∑ i : Fin (p.length - 1), (getNat z (2 * p.length - 1 + i.val) : ℝ) *
      (expRank P (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) -
       expRank P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) + 789 / 1000)) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) ?_
    have hgap := prop_gap_spacing hord hnb (show i.val + 1 < Fintype.card P by omega)
    unfold namedElem; linarith
  linarith

/-- Helper: algebraic identity expanding the expectation of `extScore (formSpec p .x z)`! -/
lemma expect_extScore_x_eq {σ : Fin (Fintype.card P) ≃ P} {p : List ℕ} (z : List ℕ)
    (hpa : p.length < Fintype.card P) :
    let a := p.length
    let h := fun i : Fin a => expRank P (namedElem σ (le_of_lt hpa) i)
    expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) =
      (1000 : ℝ) * (
        (∑ i : Fin a, (getNat z i.val : ℝ) * (h i - (((i.val + 1 : ℕ) : ℝ) + 975 / 1000))) +
        (∑ i : Fin (a - 1), (getNat z (a + i.val) : ℝ) *
          (probLt P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩)
                    (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) - 311 / 1000)) +
        (∑ i : Fin (a - 1), (getNat z (2 * a - 1 + i.val) : ℝ) *
          (h ⟨i.val, by omega⟩ - h ⟨i.val + 1, by omega⟩ + 789 / 1000))) := by
  classical
  let a := p.length
  let spec := formSpec p .x z
  have hspec_bonus : spec.bonus = 0 := rfl
  -- Expand `expect` using linearity:
  have hexp_sum : ∀ {α : Type} (s : Finset α) (F : α → LinExt P → ℝ),
      expect P (fun f => ∑ i ∈ s, F i f) = ∑ i ∈ s, expect P (F i) := by
    intro α s F
    induction s using Finset.induction_on with
    | empty => simp [expect]
    | insert x s hx ih =>
      simp only [Finset.sum_insert hx, expect_add, ih]
  have hbase_eq : (spec.base : ℝ) =
      -(∑ i : Fin a, (getNat z i.val : ℝ) * (1000 * ((i.val + 1 : ℕ) : ℝ) + 975)) +
      (∑ i : Fin (a - 1), (789 : ℝ) * (getNat z (2 * a - 1 + i.val) : ℝ)) -
      (∑ i : Fin (a - 1), (311 : ℝ) * (getNat z (a + i.val) : ℝ)) := by
    dsimp only [spec, formSpec, modeScale]
    rw [foldl_range_int_sub a (fun i => (getNat z i : ℤ) * (1000 * ((i : ℤ) + 1) + 975)) 0,
      foldl_range_int (a - 1) (fun i => 789 * (getNat z (2 * a - 1 + i) : ℤ)) 0,
      foldl_range_int_sub (a - 1) (fun i => 311 * (getNat z (a + i) : ℤ)) 0]
    norm_num
    ring
  have hrank_eq : (∑ i : Fin a, (getInt spec.ranks i.val : ℝ) * expRank P (namedElem σ (le_of_lt hpa) i)) =
      (1000 : ℝ) * ((∑ i : Fin a, (getNat z i.val : ℝ) * expRank P (namedElem σ (le_of_lt hpa) i)) +
        (∑ i : Fin (a - 1), (getNat z (2 * a - 1 + i.val) : ℝ) *
          (expRank P (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) -
           expRank P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩)))) := by
    have hri : ∀ i : Fin a, (getInt spec.ranks i.val : ℝ) =
        (1000 : ℝ) * ((getNat z i.val : ℝ) +
          (if i.val + 1 < a then (getNat z (2 * a - 1 + i.val) : ℝ) else 0) -
          (if 0 < i.val then (getNat z (2 * a - 1 + (i.val - 1)) : ℝ) else 0)) := fun i => by
      dsimp only [spec, formSpec, modeScale]
      rw [getInt_map_range _ i.isLt, getInt_map_range _ i.isLt]
      have hg1 : (if i.val + 1 < a then getInt (List.map (fun i => (getNat z (2 * a - 1 + i) : ℤ)) (List.range (a - 1))) i.val else 0) =
          if i.val + 1 < a then (getNat z (2 * a - 1 + i.val) : ℤ) else 0 := by
        split_ifs with h
        · exact getInt_map_range _ (by omega)
        · rfl
      have hg2 : (if 0 < i.val then getInt (List.map (fun i => (getNat z (2 * a - 1 + i) : ℤ)) (List.range (a - 1))) (i.val - 1) else 0) =
          if 0 < i.val then (getNat z (2 * a - 1 + (i.val - 1)) : ℤ) else 0 := by
        split_ifs with h
        · exact getInt_map_range _ (by have := i.isLt; omega)
        · rfl
      rw [hg1, hg2]; norm_num; split_ifs <;> ring
    simp_rw [hri]
    -- Split the sum into `r`, `gPlus`, `-gMinus`!
    have hsplit : (∑ i : Fin a, (1000 : ℝ) * ((getNat z i.val : ℝ) +
          (if i.val + 1 < a then (getNat z (2 * a - 1 + i.val) : ℝ) else 0) -
          (if 0 < i.val then (getNat z (2 * a - 1 + (i.val - 1)) : ℝ) else 0)) *
          expRank P (namedElem σ (le_of_lt hpa) i)) =
        (1000 : ℝ) * ((∑ i : Fin a, (getNat z i.val : ℝ) * expRank P (namedElem σ (le_of_lt hpa) i)) +
          (∑ i : Fin a, (if i.val + 1 < a then (getNat z (2 * a - 1 + i.val) : ℝ) else 0) * expRank P (namedElem σ (le_of_lt hpa) i)) -
          (∑ i : Fin a, (if 0 < i.val then (getNat z (2 * a - 1 + (i.val - 1)) : ℝ) else 0) * expRank P (namedElem σ (le_of_lt hpa) i))) := by
      conv_rhs => rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit]
    congr 1
    have hgp : (∑ i : Fin a, (if i.val + 1 < a then (getNat z (2 * a - 1 + i.val) : ℝ) else 0) * expRank P (namedElem σ (le_of_lt hpa) i)) =
        ∑ i : Fin (a - 1), (getNat z (2 * a - 1 + i.val) : ℝ) * expRank P (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i hi => ⟨i.val, by have h1 := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i1 _ i2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; have := j.isLt; omega⟩, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hgm : (∑ i : Fin a, (if 0 < i.val then (getNat z (2 * a - 1 + (i.val - 1)) : ℝ) else 0) * expRank P (namedElem σ (le_of_lt hpa) i)) =
        ∑ i : Fin (a - 1), (getNat z (2 * a - 1 + i.val) : ℝ) * expRank P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by have h1 := (Finset.mem_filter.mp hi).2; have h2 := i.isLt; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun i1 hi1 i2 hi2 h => by
          have h1 := (Finset.mem_filter.mp hi1).2
          have h2 := (Finset.mem_filter.mp hi2).2
          have hv : i1.val - 1 = i2.val - 1 := congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨j.val + 1, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos _⟩, Fin.ext (by simp)⟩)
        (fun i hi => by
          have h1 := (Finset.mem_filter.mp hi).2
          have hi_eq : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin a) = i := Fin.ext (by dsimp only; omega)
          simp only [hi_eq])
    rw [hgp, hgm, add_sub_assoc, ← Finset.sum_sub_distrib]
    have hsub_eq : (∑ i : Fin (a - 1), ((getNat z (2 * a - 1 + i.val) : ℝ) * expRank P (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) -
          (getNat z (2 * a - 1 + i.val) : ℝ) * expRank P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩))) =
        ∑ i : Fin (a - 1), (getNat z (2 * a - 1 + i.val) : ℝ) *
          (expRank P (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) -
           expRank P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩)) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hvote_eq : (∑ i : Fin (a - 1), expect P (fun f =>
        if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
            f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
          (getInt spec.votes i.val : ℝ)
        else 0)) =
      (1000 : ℝ) * ∑ i : Fin (a - 1), (getNat z (a + i.val) : ℝ) *
        probLt P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩)
                 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hvi : (getInt spec.votes i.val : ℝ) = (1000 : ℝ) * (getNat z (a + i.val) : ℝ) := by
      dsimp only [spec, formSpec, modeScale]
      rw [List.map_map, getInt_map_range _ i.isLt]
      norm_num; ring
    rw [hvi]
    have hpt : (fun f : LinExt P =>
        if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
            f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
          (1000 : ℝ) * (getNat z (a + i.val) : ℝ)
        else 0) =
      fun f : LinExt P => ((1000 : ℝ) * (getNat z (a + i.val) : ℝ)) *
        (if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
            f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then (1 : ℝ) else 0) := by
      funext f; split_ifs <;> ring
    rw [hpt, expect_mul_left, ← prob_eq_expect]
    unfold probLt; ring
  have hpt_ext : (fun f : LinExt P => (extScore spec σ hpa f : ℝ)) =
      fun f : LinExt P => (spec.base : ℝ) +
        (∑ i : Fin a, (getInt spec.ranks i.val : ℝ) * (rank f (namedElem σ (le_of_lt hpa) i) : ℝ)) +
        (∑ i : Fin (a - 1),
          if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
              f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
            (getInt spec.votes i.val : ℝ)
          else 0) := by
    funext f
    unfold extScore
    rw [hspec_bonus]
    simp only [ite_self, add_zero, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Int.cast_ite, Int.cast_zero]; convert rfl <;> rfl
  dsimp only
  rw [show expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) =
      expect P (fun f => (extScore spec σ hpa f : ℝ)) from rfl, hpt_ext,
    expect_add, expect_add, expect_const, hexp_sum, hexp_sum]
  have hrank_exp : (∑ i : Fin a, expect P (fun f => (getInt spec.ranks i.val : ℝ) * (rank f (namedElem σ (le_of_lt hpa) i) : ℝ))) =
      ∑ i : Fin a, (getInt spec.ranks i.val : ℝ) * expRank P (namedElem σ (le_of_lt hpa) i) := by
    refine Finset.sum_congr rfl fun i _ => expect_mul_left _ _
  rw [hrank_exp, hbase_eq, hrank_eq, hvote_eq]
  change _ = (1000 : ℝ) * (
    (∑ i : Fin a, (getNat z i.val : ℝ) * (expRank P (namedElem σ (le_of_lt hpa) i) - (((i.val + 1 : ℕ) : ℝ) + 975 / 1000))) +
    (∑ i : Fin (a - 1), (getNat z (a + i.val) : ℝ) * (probLt P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) - 311 / 1000)) +
    (∑ i : Fin (a - 1), (getNat z (2 * a - 1 + i.val) : ℝ) * (expRank P (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) - expRank P (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) + 789 / 1000)))
  simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∀ i : Fin a, (1000 : ℝ) * ((getNat z i.val : ℝ) * (((i.val + 1 : ℕ) : ℝ))) =
      (getNat z i.val : ℝ) * (1000 * ((i.val + 1 : ℕ) : ℝ)) := fun _ => by ring
  have h2 : ∀ i : Fin a, (1000 : ℝ) * ((getNat z i.val : ℝ) * (975 / 1000)) =
      (getNat z i.val : ℝ) * 975 := fun _ => by ring
  have h3 : ∀ i : Fin (a - 1), (1000 : ℝ) * ((getNat z (a + i.val) : ℝ) * (311 / 1000)) =
      311 * (getNat z (a + i.val) : ℝ) := fun _ => by ring
  have h4 : ∀ i : Fin (a - 1), (1000 : ℝ) * ((getNat z (2 * a - 1 + i.val) : ℝ) * (789 / 1000)) =
      789 * (getNat z (2 * a - 1 + i.val) : ℝ) := fun _ => by ring
  simp_rw [h1, h2, h3, h4]
  ring

/-- **Mode `.x` (impossibility)**: a verified `.x` prefix certificate yields `False`! -/
theorem prefix_cert_x {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {p : List ℕ} {r : ℤ} {z : List ℕ} {tree : OrderTree}
    (hpa : p.length < Fintype.card P)
    (hpm : PrefixMatches σ p (le_of_lt hpa))
    (hrestr : ∀ u : P, p.length ≤ (σ.symm u).val →
      (∀ v : P, p.length ≤ (σ.symm v).val → ¬ (v < u)) →
      r < (predMask σ (le_of_lt hpa) u : ℤ))
    (hcert : checkRowCert p .x r z tree = true) : False := by
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin := isLinExt_symm_of_le_third hord hnb3
  have hpos := expect_extScore_pos hpa hpm hlin hrestr hcert
  dsimp only at hpos
  rw [expect_extScore_x_eq z hpa] at hpos
  have hle := expect_formSpec_base_nonpos hord hnb hpa z
  linarith

/-- **Mode `.m` at `a = 4`**: certifies `h_4 > 3.900`. -/
theorem prefix_cert_m {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {p : List ℕ} {r : ℤ} {z : List ℕ} {tree : OrderTree}
    (hlen : p.length = 4) (hpa : p.length < Fintype.card P)
    (hpm : PrefixMatches σ p (le_of_lt hpa))
    (hrestr : ∀ u : P, p.length ≤ (σ.symm u).val →
      (∀ v : P, p.length ≤ (σ.symm v).val → ¬ (v < u)) →
      r < (predMask σ (le_of_lt hpa) u : ℤ))
    (hcert : checkRowCert p .m r z tree = true) :
    (3900 / 1000 : ℝ) < expRank P (σ ⟨3, by omega⟩) := by
  classical
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin := isLinExt_symm_of_le_third hord hnb3
  have hpos := expect_extScore_pos hpa hpm hlin hrestr hcert
  dsimp only at hpos
  have hdiff : ∀ f : LinExt P,
      (extScore (formSpec p .m z) σ hpa f : ℝ) =
        (extScore (formSpec p .x z) σ hpa f : ℝ) +
        (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) *
          ((rank f (σ ⟨3, by omega⟩) : ℝ) - 3900 / 1000) := by
    intro f
    have hbase : (formSpec p .m z).base = (formSpec p .x z).base - 3900 * (getNat z (3 * p.length - 2) : ℤ) := by
      dsimp only [formSpec, modeScale]; simp [hlen]
    have hvotes : (formSpec p .m z).votes = (formSpec p .x z).votes := rfl
    have hbonus : (formSpec p .m z).bonus = (formSpec p .x z).bonus := rfl
    have hranks : ∀ i : Fin p.length,
        getInt (formSpec p .m z).ranks i.val = getInt (formSpec p .x z).ranks i.val +
          if i.val = 3 then (getNat z (3 * p.length - 2) : ℤ) * 1000 else 0 := fun i => by
      dsimp only [formSpec, modeScale]
      have hidx : p.length - 1 = 3 := by omega
      rw [hidx]
      exact getInt_addAt _ 3 _ i.val (by simp [hlen])
    have hsum_r : (∑ i : Fin p.length, getInt (formSpec p .m z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) =
        (∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
        (getNat z (3 * p.length - 2) : ℤ) * 1000 * (rank f (σ ⟨3, by omega⟩) : ℤ) := by
      simp_rw [hranks, add_mul, Finset.sum_add_distrib]
      congr 1
      let i3 : Fin p.length := ⟨3, by omega⟩
      rw [Finset.sum_eq_single i3]
      · simp [i3, namedElem]
      · intro i _ hne
        have : i.val ≠ 3 := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hint : extScore (formSpec p .m z) σ hpa f =
        extScore (formSpec p .x z) σ hpa f +
        (getNat z (3 * p.length - 2) : ℤ) * 1000 * (rank f (σ ⟨3, by omega⟩) : ℤ) -
        3900 * (getNat z (3 * p.length - 2) : ℤ) := by
      change ((formSpec p .m z).base +
          (∑ i : Fin p.length, getInt (formSpec p .m z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .m z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .m z).bonus else 0)) =
        ((formSpec p .x z).base +
          (∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .x z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .x z).bonus else 0)) + _ - _
      rw [hbase, hvotes, hbonus, hsum_r]; ring
    rw [hint]; push_cast; ring
  have hexp : expect P (fun f => (extScore (formSpec p .m z) σ hpa f : ℝ)) =
      expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) +
      (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) * (expRank P (σ ⟨3, by omega⟩) - 3900 / 1000) := by
    have hpt : (fun f : LinExt P => (extScore (formSpec p .m z) σ hpa f : ℝ)) =
        fun f => (extScore (formSpec p .x z) σ hpa f : ℝ) +
          ((1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ)) * ((rank f (σ ⟨3, by omega⟩) : ℝ) - 3900 / 1000) := by
      funext f; rw [hdiff f]
    rw [hpt, expect_add, expect_mul_left, expect_sub, expect_const]; rfl
  have hle_x : expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) ≤ 0 := by
    rw [expect_extScore_x_eq z hpa]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (expect_formSpec_base_nonpos hord hnb hpa z)
  have hw_nn : (0 : ℝ) ≤ (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) := by positivity
  rw [hexp] at hpos
  nlinarith

/-- **Mode `.h` at `a = 4`**: certifies `h_4 > 4.515`. -/
theorem prefix_cert_h4 {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {p : List ℕ} {r : ℤ} {z : List ℕ} {tree : OrderTree}
    (hlen : p.length = 4) (hpa : p.length < Fintype.card P)
    (hpm : PrefixMatches σ p (le_of_lt hpa))
    (hrestr : ∀ u : P, p.length ≤ (σ.symm u).val →
      (∀ v : P, p.length ≤ (σ.symm v).val → ¬ (v < u)) →
      r < (predMask σ (le_of_lt hpa) u : ℤ))
    (hcert : checkRowCert p .h r z tree = true) :
    (4515 / 1000 : ℝ) < expRank P (σ ⟨3, by omega⟩) := by
  classical
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin := isLinExt_symm_of_le_third hord hnb3
  have hpos := expect_extScore_pos hpa hpm hlin hrestr hcert
  dsimp only at hpos
  have hdiff : ∀ f : LinExt P,
      (extScore (formSpec p .h z) σ hpa f : ℝ) =
        (extScore (formSpec p .x z) σ hpa f : ℝ) +
        (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) *
          ((rank f (σ ⟨3, by omega⟩) : ℝ) - 4515 / 1000) := by
    intro f
    have hbase : (formSpec p .h z).base = (formSpec p .x z).base - 4515 * (getNat z (3 * p.length - 2) : ℤ) := by
      dsimp only [formSpec, modeScale]; simp [hlen]
    have hvotes : (formSpec p .h z).votes = (formSpec p .x z).votes := rfl
    have hbonus : (formSpec p .h z).bonus = (formSpec p .x z).bonus := rfl
    have hranks : ∀ i : Fin p.length,
        getInt (formSpec p .h z).ranks i.val = getInt (formSpec p .x z).ranks i.val +
          if i.val = 3 then (getNat z (3 * p.length - 2) : ℤ) * 1000 else 0 := fun i => by
      dsimp only [formSpec, modeScale]
      have hidx : p.length - 1 = 3 := by omega
      rw [hidx]; exact getInt_addAt _ 3 _ i.val (by simp [hlen])
    have hsum_r : (∑ i : Fin p.length, getInt (formSpec p .h z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) =
        (∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
        (getNat z (3 * p.length - 2) : ℤ) * 1000 * (rank f (σ ⟨3, by omega⟩) : ℤ) := by
      simp_rw [hranks, add_mul, Finset.sum_add_distrib]
      congr 1
      let i3 : Fin p.length := ⟨3, by omega⟩
      rw [Finset.sum_eq_single i3]
      · simp [i3, namedElem]
      · intro i _ hne; simp [show i.val ≠ 3 from fun h => hne (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hint : extScore (formSpec p .h z) σ hpa f =
        extScore (formSpec p .x z) σ hpa f +
        (getNat z (3 * p.length - 2) : ℤ) * 1000 * (rank f (σ ⟨3, by omega⟩) : ℤ) -
        4515 * (getNat z (3 * p.length - 2) : ℤ) := by
      change ((formSpec p .h z).base +
          (∑ i : Fin p.length, getInt (formSpec p .h z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .h z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .h z).bonus else 0)) =
        ((formSpec p .x z).base +
          (∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .x z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .x z).bonus else 0)) + _ - _
      rw [hbase, hvotes, hbonus, hsum_r]; ring
    rw [hint]; push_cast; ring
  have hexp : expect P (fun f => (extScore (formSpec p .h z) σ hpa f : ℝ)) =
      expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) +
      (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) * (expRank P (σ ⟨3, by omega⟩) - 4515 / 1000) := by
    have hpt : (fun f : LinExt P => (extScore (formSpec p .h z) σ hpa f : ℝ)) =
        fun f => (extScore (formSpec p .x z) σ hpa f : ℝ) +
          ((1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ)) * ((rank f (σ ⟨3, by omega⟩) : ℝ) - 4515 / 1000) := by
      funext f; rw [hdiff f]
    rw [hpt, expect_add, expect_mul_left, expect_sub, expect_const]; rfl
  have hle_x : expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) ≤ 0 := by
    rw [expect_extScore_x_eq z hpa]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (expect_formSpec_base_nonpos hord hnb hpa z)
  have hw_nn : (0 : ℝ) ≤ (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) := by positivity
  rw [hexp] at hpos
  nlinarith

/-- **Mode `.h` at `a = 6`**: certifies `h_6 > 6.300`. -/
theorem prefix_cert_h6 {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {p : List ℕ} {r : ℤ} {z : List ℕ} {tree : OrderTree}
    (hlen : p.length = 6) (hpa : p.length < Fintype.card P)
    (hpm : PrefixMatches σ p (le_of_lt hpa))
    (hrestr : ∀ u : P, p.length ≤ (σ.symm u).val →
      (∀ v : P, p.length ≤ (σ.symm v).val → ¬ (v < u)) →
      r < (predMask σ (le_of_lt hpa) u : ℤ))
    (hcert : checkRowCert p .h r z tree = true) :
    (6300 / 1000 : ℝ) < expRank P (σ ⟨5, by omega⟩) := by
  classical
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin := isLinExt_symm_of_le_third hord hnb3
  have hpos := expect_extScore_pos hpa hpm hlin hrestr hcert
  dsimp only at hpos
  have hdiff : ∀ f : LinExt P,
      (extScore (formSpec p .h z) σ hpa f : ℝ) =
        (extScore (formSpec p .x z) σ hpa f : ℝ) +
        (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) *
          ((rank f (σ ⟨5, by omega⟩) : ℝ) - 6300 / 1000) := by
    intro f
    have hbase : (formSpec p .h z).base = (formSpec p .x z).base - 6300 * (getNat z (3 * p.length - 2) : ℤ) := by
      dsimp only [formSpec, modeScale]; simp [hlen]
    have hvotes : (formSpec p .h z).votes = (formSpec p .x z).votes := rfl
    have hbonus : (formSpec p .h z).bonus = (formSpec p .x z).bonus := rfl
    have hranks : ∀ i : Fin p.length,
        getInt (formSpec p .h z).ranks i.val = getInt (formSpec p .x z).ranks i.val +
          if i.val = 5 then (getNat z (3 * p.length - 2) : ℤ) * 1000 else 0 := fun i => by
      dsimp only [formSpec, modeScale]
      have hidx : p.length - 1 = 5 := by omega
      rw [hidx]; exact getInt_addAt _ 5 _ i.val (by simp [hlen])
    have hsum_r : (∑ i : Fin p.length, getInt (formSpec p .h z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) =
        (∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
        (getNat z (3 * p.length - 2) : ℤ) * 1000 * (rank f (σ ⟨5, by omega⟩) : ℤ) := by
      simp_rw [hranks, add_mul, Finset.sum_add_distrib]
      congr 1
      let i5 : Fin p.length := ⟨5, by omega⟩
      rw [Finset.sum_eq_single i5]
      · simp [i5, namedElem]
      · intro i _ hne; simp [show i.val ≠ 5 from fun h => hne (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hint : extScore (formSpec p .h z) σ hpa f =
        extScore (formSpec p .x z) σ hpa f +
        (getNat z (3 * p.length - 2) : ℤ) * 1000 * (rank f (σ ⟨5, by omega⟩) : ℤ) -
        6300 * (getNat z (3 * p.length - 2) : ℤ) := by
      change ((formSpec p .h z).base +
          (∑ i : Fin p.length, getInt (formSpec p .h z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .h z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .h z).bonus else 0)) =
        ((formSpec p .x z).base +
          (∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .x z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .x z).bonus else 0)) + _ - _
      rw [hbase, hvotes, hbonus, hsum_r]; ring
    rw [hint]; push_cast; ring
  have hexp : expect P (fun f => (extScore (formSpec p .h z) σ hpa f : ℝ)) =
      expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) +
      (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) * (expRank P (σ ⟨5, by omega⟩) - 6300 / 1000) := by
    have hpt : (fun f : LinExt P => (extScore (formSpec p .h z) σ hpa f : ℝ)) =
        fun f => (extScore (formSpec p .x z) σ hpa f : ℝ) +
          ((1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ)) * ((rank f (σ ⟨5, by omega⟩) : ℝ) - 6300 / 1000) := by
      funext f; rw [hdiff f]
    rw [hpt, expect_add, expect_mul_left, expect_sub, expect_const]; rfl
  have hle_x : expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) ≤ 0 := by
    rw [expect_extScore_x_eq z hpa]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (expect_formSpec_base_nonpos hord hnb hpa z)
  have hw_nn : (0 : ℝ) ≤ (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) := by positivity
  rw [hexp] at hpos
  nlinarith

/-- **Mode `.b` at `a = 6`**: certifies `Pr(isBonusExt) > 85/100` and hence `Pr(rank f (σ 1) > 3) < 15/100`. -/
theorem prefix_cert_b {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {p : List ℕ} {r : ℤ} {z : List ℕ} {tree : OrderTree}
    (hlen : p.length = 6) (hpa : p.length < Fintype.card P)
    (hpm : PrefixMatches σ p (le_of_lt hpa))
    (hrestr : ∀ u : P, p.length ≤ (σ.symm u).val →
      (∀ v : P, p.length ≤ (σ.symm v).val → ¬ (v < u)) →
      r < (predMask σ (le_of_lt hpa) u : ℤ))
    (hcert : checkRowCert p .b r z tree = true) :
    (850 / 1000 : ℝ) < prob P (isBonusExt σ hpa) ∧
    prob P (fun f => 3 < rank f (σ ⟨1, by omega⟩)) < 150 / 1000 := by
  classical
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin := isLinExt_symm_of_le_third hord hnb3
  have hpos := expect_extScore_pos hpa hpm hlin hrestr hcert
  dsimp only at hpos
  have hdiff : ∀ f : LinExt P,
      (extScore (formSpec p .b z) σ hpa f : ℝ) =
        (extScore (formSpec p .x z) σ hpa f : ℝ) +
        (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) *
          ((if isBonusExt σ hpa f then (1 : ℝ) else 0) - 850 / 1000) := by
    intro f
    have hbase : (formSpec p .b z).base = (formSpec p .x z).base - 850 * (getNat z (3 * p.length - 2) : ℤ) := by
      dsimp only [formSpec, modeScale]; norm_num
    have hranks : (formSpec p .b z).ranks = (formSpec p .x z).ranks := rfl
    have hvotes : (formSpec p .b z).votes = (formSpec p .x z).votes := rfl
    have hbonus_x : (formSpec p .x z).bonus = 0 := rfl
    have hbonus_b : (formSpec p .b z).bonus = (getNat z (3 * p.length - 2) : ℤ) * 1000 := rfl
    have hint : extScore (formSpec p .b z) σ hpa f =
        extScore (formSpec p .x z) σ hpa f - 850 * (getNat z (3 * p.length - 2) : ℤ) +
        if isBonusExt σ hpa f then (getNat z (3 * p.length - 2) : ℤ) * 1000 else 0 := by
      change ((formSpec p .b z).base +
          (∑ i : Fin p.length, getInt (formSpec p .b z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .b z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .b z).bonus else 0)) =
        ((formSpec p .x z).base +
          (∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .x z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .x z).bonus else 0)) - _ + _
      rw [hbase, hranks, hvotes, hbonus_x, hbonus_b]
      by_cases hb : isBonusExt σ hpa f <;> simp [hb] <;> ring
    rw [hint]; by_cases hb : isBonusExt σ hpa f <;> simp [hb] <;> ring
  have hexp : expect P (fun f => (extScore (formSpec p .b z) σ hpa f : ℝ)) =
      expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) +
      (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) * (prob P (isBonusExt σ hpa) - 850 / 1000) := by
    have hpt : (fun f : LinExt P => (extScore (formSpec p .b z) σ hpa f : ℝ)) =
        fun f => (extScore (formSpec p .x z) σ hpa f : ℝ) +
          ((1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ)) *
            ((if isBonusExt σ hpa f then (1 : ℝ) else 0) - 850 / 1000) := by
      funext f; rw [hdiff f]
    rw [hpt, expect_add, expect_mul_left, expect_sub, expect_const, ← prob_eq_expect]
  have hle_x : expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) ≤ 0 := by
    rw [expect_extScore_x_eq z hpa]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (expect_formSpec_base_nonpos hord hnb hpa z)
  have hw_nn : (0 : ℝ) ≤ (1000 : ℝ) * (getNat z (3 * p.length - 2) : ℝ) := by positivity
  rw [hexp] at hpos
  have hprob_b : (850 / 1000 : ℝ) < prob P (isBonusExt σ hpa) := by nlinarith
  refine ⟨hprob_b, ?_⟩
  have hle_one : prob P (fun f => 3 < rank f (σ ⟨1, by omega⟩)) + prob P (isBonusExt σ hpa) ≤ 1 := by
    rw [prob_eq_expect, prob_eq_expect, ← expect_add]
    have hmon : expect P (fun f => (if 3 < rank f (σ ⟨1, by omega⟩) then (1 : ℝ) else 0) +
        (if isBonusExt σ hpa f then (1 : ℝ) else 0)) ≤ expect P (fun _ => (1 : ℝ)) := by
      refine expect_mono fun f => ?_
      by_cases hb : isBonusExt σ hpa f
      · have hle3 := rank_le_three_of_isBonusExt hpa (by omega) hb
        have hnot : ¬ (3 < rank f (σ ⟨1, by omega⟩)) := by omega
        simp [hb, hnot]
      · by_cases hgt : 3 < rank f (σ ⟨1, by omega⟩) <;> simp [hb, hgt]
    simpa [expect_const] using hmon
  linarith

/-- **Mode `.d` at `a = 6`**: certifies the delayed-gap linear combination `> 8.980`. -/
theorem prefix_cert_d {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ qCut)
    {p : List ℕ} {r : ℤ} {z : List ℕ} {tree : OrderTree}
    (hlen : p.length = 6) (hpa : p.length < Fintype.card P)
    (hpm : PrefixMatches σ p (le_of_lt hpa))
    (hrestr : ∀ u : P, p.length ≤ (σ.symm u).val →
      (∀ v : P, p.length ≤ (σ.symm v).val → ¬ (v < u)) →
      r < (predMask σ (le_of_lt hpa) u : ℤ))
    (hcert : checkRowCert p .d r z tree = true) :
    let h1 := expRank P (σ ⟨0, by omega⟩)
    let h2 := expRank P (σ ⟨1, by omega⟩)
    let h6 := expRank P (σ ⟨5, by omega⟩)
    let T0 := h1 + h2 - 1
    (8980 / 1000 : ℝ) <
      (115 / 100 : ℝ) * (h6 + 344 / 1000 + (246 / 1000 : ℝ) * (h6 - T0 + 150 / 1000)) +
        430 / 1000 - (150 / 1000 : ℝ) * T0 := by
  classical
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_trans hnb (by unfold qCut; norm_num)
  have hlin := isLinExt_symm_of_le_third hord hnb3
  have hpos := expect_extScore_pos hpa hpm hlin hrestr hcert
  dsimp only at hpos
  let w : ℕ := getNat z (3 * p.length - 2)
  have hdiff : ∀ f : LinExt P,
      (extScore (formSpec p .d z) σ hpa f : ℝ) =
        (200 : ℝ) * (extScore (formSpec p .x z) σ hpa f : ℝ) +
        (200000 : ℝ) * (w : ℝ) *
          ((286580 / 200000 : ℝ) * (rank f (σ ⟨5, by omega⟩) : ℝ) -
           (86580 / 200000 : ℝ) * (rank f (σ ⟨0, by omega⟩) : ℝ) -
           (86580 / 200000 : ℝ) * (rank f (σ ⟨1, by omega⟩) : ℝ) -
           (1535813 / 200000 : ℝ)) := by
    intro f
    have hbase : (formSpec p .d z).base = 200 * (formSpec p .x z).base - (w : ℤ) * 1535813 := by
      dsimp only [formSpec, modeScale, w]; norm_num; ring
    have hvotes : ∀ i : Fin (p.length - 1),
        getInt (formSpec p .d z).votes i.val = 200 * getInt (formSpec p .x z).votes i.val := fun i => by
      dsimp only [formSpec, modeScale]
      rw [List.map_map, List.map_map, getInt_map_range _ i.isLt, getInt_map_range _ i.isLt]
      norm_num; ring
    have hbonus_d : (formSpec p .d z).bonus = 0 := rfl
    have hbonus_x : (formSpec p .x z).bonus = 0 := rfl
    have hranks : ∀ i : Fin p.length,
        getInt (formSpec p .d z).ranks i.val =
          200 * getInt (formSpec p .x z).ranks i.val +
          (if i.val = 5 then (w : ℤ) * 286580 else 0) +
          (if i.val = 0 then -((w : ℤ) * 86580) else 0) +
          (if i.val = 1 then -((w : ℤ) * 86580) else 0) := fun i => by
      dsimp only [formSpec, modeScale, w]
      have hidx : p.length - 1 = 5 := by omega
      rw [hidx]
      have hlen_addAt : ∀ (l : List ℤ) (idx : ℕ) (d : ℤ), (addAt l idx d).length = l.length := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons x xs ih => intro idx d; cases idx <;> simp [addAt, ih]
      rw [getInt_addAt _ 1 _ i.val (by simp [hlen_addAt, hlen]),
        getInt_addAt _ 0 _ i.val (by simp [hlen_addAt, hlen]),
        getInt_addAt _ 5 _ i.val (by simp [hlen])]
      simp_rw [getInt_map_range _ i.isLt]
      norm_num; ring
    have hsum_v : (∑ i : Fin (p.length - 1),
          if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
              f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
            getInt (formSpec p .d z).votes i.val
          else 0) =
        200 * ∑ i : Fin (p.length - 1),
          if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
              f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
            getInt (formSpec p .x z).votes i.val
          else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hvotes i]; split_ifs <;> ring
    have hsum_r : (∑ i : Fin p.length, getInt (formSpec p .d z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) =
        200 * (∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
        (w : ℤ) * 286580 * (rank f (σ ⟨5, by omega⟩) : ℤ) -
        (w : ℤ) * 86580 * (rank f (σ ⟨0, by omega⟩) : ℤ) -
        (w : ℤ) * 86580 * (rank f (σ ⟨1, by omega⟩) : ℤ) := by
      simp_rw [hranks, add_mul, Finset.sum_add_distrib]
      have hs0 : (∑ i : Fin p.length, (200 * getInt (formSpec p .x z).ranks i.val) * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) =
          200 * ∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hs5 : (∑ i : Fin p.length, (if i.val = 5 then (w : ℤ) * 286580 else 0) * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) =
          (w : ℤ) * 286580 * (rank f (σ ⟨5, by omega⟩) : ℤ) := by
        rw [Finset.sum_eq_single (⟨5, by omega⟩ : Fin p.length)]
        · simp [namedElem]
        · intro i _ hne; simp [show i.val ≠ 5 from fun h => hne (Fin.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs1 : (∑ i : Fin p.length, (if i.val = 0 then -((w : ℤ) * 86580) else 0) * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) =
          -((w : ℤ) * 86580 * (rank f (σ ⟨0, by omega⟩) : ℤ)) := by
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin p.length)]
        · simp [namedElem]
        · intro i _ hne; simp [show i.val ≠ 0 from fun h => hne (Fin.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs2 : (∑ i : Fin p.length, (if i.val = 1 then -((w : ℤ) * 86580) else 0) * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) =
          -((w : ℤ) * 86580 * (rank f (σ ⟨1, by omega⟩) : ℤ)) := by
        rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin p.length)]
        · simp [namedElem]
        · intro i _ hne; simp [show i.val ≠ 1 from fun h => hne (Fin.ext h)]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hs0, hs5, hs1, hs2]; ring
    have hint : extScore (formSpec p .d z) σ hpa f =
        200 * extScore (formSpec p .x z) σ hpa f +
        (w : ℤ) * 286580 * (rank f (σ ⟨5, by omega⟩) : ℤ) -
        (w : ℤ) * 86580 * (rank f (σ ⟨0, by omega⟩) : ℤ) -
        (w : ℤ) * 86580 * (rank f (σ ⟨1, by omega⟩) : ℤ) -
        (w : ℤ) * 1535813 := by
      change ((formSpec p .d z).base +
          (∑ i : Fin p.length, getInt (formSpec p .d z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .d z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .d z).bonus else 0)) =
        200 * ((formSpec p .x z).base +
          (∑ i : Fin p.length, getInt (formSpec p .x z).ranks i.val * (rank f (namedElem σ (le_of_lt hpa) i) : ℤ)) +
          (∑ i : Fin (p.length - 1),
            if f.1 (namedElem σ (le_of_lt hpa) ⟨i.val + 1, by omega⟩) <
                f.1 (namedElem σ (le_of_lt hpa) ⟨i.val, by omega⟩) then
              getInt (formSpec p .x z).votes i.val else 0) +
          (if isBonusExt σ hpa f then (formSpec p .x z).bonus else 0)) + _ - _ - _ - _
      rw [hbase, hbonus_d, hbonus_x, hsum_v, hsum_r]
      simp only [ite_self, add_zero]; ring
    rw [hint]; push_cast; ring
  have hexp : expect P (fun f => (extScore (formSpec p .d z) σ hpa f : ℝ)) =
      (200 : ℝ) * expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) +
      (200000 : ℝ) * (w : ℝ) *
        ((286580 / 200000 : ℝ) * expRank P (σ ⟨5, by omega⟩) -
         (86580 / 200000 : ℝ) * expRank P (σ ⟨0, by omega⟩) -
         (86580 / 200000 : ℝ) * expRank P (σ ⟨1, by omega⟩) -
         (1535813 / 200000 : ℝ)) := by
    have hpt : (fun f : LinExt P => (extScore (formSpec p .d z) σ hpa f : ℝ)) =
        fun f => (200 : ℝ) * (extScore (formSpec p .x z) σ hpa f : ℝ) +
          ((200000 : ℝ) * (w : ℝ)) *
            ((286580 / 200000 : ℝ) * (rank f (σ ⟨5, by omega⟩) : ℝ) -
             (86580 / 200000 : ℝ) * (rank f (σ ⟨0, by omega⟩) : ℝ) -
             (86580 / 200000 : ℝ) * (rank f (σ ⟨1, by omega⟩) : ℝ) -
             (1535813 / 200000 : ℝ)) := by
      funext f; rw [hdiff f]
    rw [hpt, expect_add, expect_mul_left, expect_mul_left, expect_sub, expect_sub, expect_sub,
      expect_mul_left, expect_mul_left, expect_mul_left, expect_const]
    rfl
  have hle_x : expect P (fun f => (extScore (formSpec p .x z) σ hpa f : ℝ)) ≤ 0 := by
    rw [expect_extScore_x_eq z hpa]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (expect_formSpec_base_nonpos hord hnb hpa z)
  have hw_nn : (0 : ℝ) ≤ (200000 : ℝ) * (w : ℝ) := by positivity
  rw [hexp] at hpos
  have hlin_pos : (0 : ℝ) <
      (286580 / 200000 : ℝ) * expRank P (σ ⟨5, by omega⟩) -
      (86580 / 200000 : ℝ) * expRank P (σ ⟨0, by omega⟩) -
      (86580 / 200000 : ℝ) * expRank P (σ ⟨1, by omega⟩) -
      (1535813 / 200000 : ℝ) := by nlinarith
  dsimp only
  linarith

end PrefixSoundness

end PosetNeighbors0311
