module

public import Kanakubo.SymmetricOrbit
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Finsupp.Basic

/-!
# Symmetrizable Descent via Block Stub-Matching and Coefficient-Sum Folding

This file formalizes §4 of `RESULT-3.md`:
- `UnfoldedIdx d`: block-expanded color set `Σ i : I, Fin (d i)` replacing color `i` by `d_i` clones;
- `stubCount` & `unfoldGCM`: explicit, manifestly symmetric stub matching producing a symmetric
  generalized Cartan matrix `Â` with zero within-block entries and constant block row sums
  `∑_{h' ∈ C_j} Â_{h, h'} = A_{ij}`;
- `unfoldSeq`: replacing each occurrence in `ι` by its block in fixed order, with proofs of
  `IsValidSeq`, exact `posOf_unfoldSeq`, `IsAdapted Â î`, and offset invariance;
- `foldForm`: coefficient-sum homomorphism `F` sending `x̂_{t, h} ↦ x_{t, i}` (`h ∈ C_i`), with
  **Equation (8)** (`foldForm_beta`: `F(β̂_{t, h}) = β^A_{t, i}`);
- `symmetrizable_criterion_21`: full proof of Kanakubo's criterion (21)
  `U^+(b) = U(b) = Trop(M_{s,k,ι})`, layer-`s` nonnegativity, `Ξ'`-positivity (14), and the
  projected monomial component identity `F(Trop(M̂_{s, h, î})) = Trop(M_{s, k, ι})` for EVERY
  symmetrizable generalized Cartan matrix `A` and EVERY adapted sequence `ι`.
-/

@[expose] public section

namespace Kanakubo

open Finset

section BlockFolding

variable {I : Type*}

/-- Block-expanded index set `Î = ⊔_{i ∈ I} C_i`, where `C_i = Fin (d i)`. -/
abbrev UnfoldedIdx (d : I → ℕ) := Σ i : I, Fin (d i)

/-- Explicit symmetric stub-matching multiplicity between `h₁ ∈ C_i` and `h₂ ∈ C_j`:
number of `k < d_i * (-a_{ij})` with `k / (-a_{ij}) = h₁.2` and `k / (-a_{ji}) = h₂.2`. -/
def stubCount (A : GCM I) (d : I → ℕ) (h₁ h₂ : UnfoldedIdx d) : ℕ :=
  let a := A.mult h₁.1 h₂.1
  let b := A.mult h₂.1 h₁.1
  ((Finset.range (d h₁.1 * a)).filter (fun k => k / a = h₁.2.val ∧ k / b = h₂.2.val)).card

lemma mul_mult_symm (A : GCM I) (d : I → ℕ)
    (hsym : ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i)
    {i j : I} (hne : i ≠ j) :
    d i * A.mult i j = d j * A.mult j i := by
  have h1 : (A.mult i j : ℤ) = -A.entry i j := A.int_mult_of_ne hne
  have h2 : (A.mult j i : ℤ) = -A.entry j i := A.int_mult_of_ne hne.symm
  have hint : ((d i * A.mult i j : ℕ) : ℤ) = ((d j * A.mult j i : ℕ) : ℤ) := by
    push_cast
    rw [h1, h2]
    linarith [hsym i j]
  exact Nat.cast_injective hint

lemma stubCount_symm (A : GCM I) (d : I → ℕ)
    (hsym : ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i)
    {h₁ h₂ : UnfoldedIdx d} (hne : h₁.1 ≠ h₂.1) :
    stubCount A d h₁ h₂ = stubCount A d h₂ h₁ := by
  unfold stubCount
  dsimp only
  rw [mul_mult_symm A d hsym hne]
  congr 1
  ext k
  simp [and_comm]

/-- For `i ≠ j` and any `c₁ : Fin (d i)`, the stub counts to block `C_j` sum to `-a_{ij}`. -/
lemma sum_stubCount_block (A : GCM I) (d : I → ℕ)
    (hsym : ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i)
    {i j : I} (hne : i ≠ j) (c₁ : Fin (d i)) :
    (∑ c₂ : Fin (d j), stubCount A d ⟨i, c₁⟩ ⟨j, c₂⟩) = A.mult i j := by
  let a := A.mult i j
  let b := A.mult j i
  have hN : d i * a = d j * b := mul_mult_symm A d hsym hne
  by_cases ha : a = 0
  · simp [stubCount, a, ha]
  · have hapos : 0 < a := Nat.pos_of_ne_zero ha
    have hneg_ij : A.entry i j < 0 := (A.mult_pos_iff i j).mp hapos
    have hneg_ji : A.entry j i < 0 := (A.neg_iff_neg i j).mp hneg_ij
    have hbpos : 0 < b := (A.mult_pos_iff j i).mpr hneg_ji
    let S : Finset ℕ := (Finset.range (d i * a)).filter (fun k => k / a = c₁.val)
    -- Step 1: ∑ c₂, stubCount ⟨i, c₁⟩ ⟨j, c₂⟩ = S.card
    have hpart : (∑ c₂ : Fin (d j), stubCount A d ⟨i, c₁⟩ ⟨j, c₂⟩) = S.card := by
      have hcard : ∀ c₂ : Fin (d j),
          stubCount A d ⟨i, c₁⟩ ⟨j, c₂⟩ = (S.filter (fun k => k / b = c₂.val)).card := by
        intro c₂
        unfold stubCount
        dsimp only
        congr 1
        ext k
        simp [S, a, b, and_assoc]
      simp_rw [hcard]
      rw [← Finset.card_biUnion]
      · congr 1
        ext k
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨_, hkS, _⟩; exact hkS
        · intro hkS
          have hklt : k < d j * b := by
            rw [← hN]
            exact Finset.mem_range.mp (Finset.mem_filter.mp hkS).1
          have hdiv_lt : k / b < d j := by
            rw [Nat.div_lt_iff_lt_mul hbpos]
            simpa [mul_comm] using hklt
          exact ⟨⟨k / b, hdiv_lt⟩, hkS, rfl⟩
      · intro c₂ _ c₂' _ hne_c
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro k _ h1 h2
        exact hne_c (Fin.ext (h1.symm.trans h2))
    rw [hpart]
    -- Step 2: S.card = a via bijection r : Fin a ↦ c₁.val * a + r.val
    have hbij : S.card = (Finset.univ : Finset (Fin a)).card := by
      symm
      refine Finset.card_bij (fun (r : Fin a) _ => c₁.val * a + r.val) ?_ ?_ ?_
      · intro r _
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
        · have h1 : (c₁.val + 1) * a ≤ d i * a := Nat.mul_le_mul_right a c₁.isLt
          have h2 : c₁.val * a + r.val < (c₁.val + 1) * a := by
            rw [add_mul, one_mul]
            exact Nat.add_lt_add_left r.isLt _
          exact lt_of_lt_of_le h2 h1
        · rw [mul_comm c₁.val a, Nat.mul_add_div hapos, Nat.div_eq_of_lt r.isLt, add_zero]
      · intro r₁ _ r₂ _ heq
        exact Fin.ext (Nat.add_left_cancel heq)
      · intro k hk
        have hkdiv : k / a = c₁.val := (Finset.mem_filter.mp hk).2
        refine ⟨⟨k % a, Nat.mod_lt k hapos⟩, Finset.mem_univ _, ?_⟩
        rw [← hkdiv, mul_comm]
        exact Nat.div_add_mod k a
    rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- The unfolded symmetric generalized Cartan matrix `Â` (`RESULT-3.md` §4). -/
def unfoldGCM [DecidableEq I] (A : GCM I) (d : I → ℕ)
    (hsym : ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i) :
    SymmGCM (UnfoldedIdx d) where
  entry h₁ h₂ :=
    if h₁ = h₂ then 2
    else if h₁.1 = h₂.1 then 0
    else -(stubCount A d h₁ h₂ : ℤ)
  diag h := by simp
  off_diag_nonpos h₁ h₂ hne := by
    simp only [hne, ↓reduceIte]
    split_ifs
    · exact le_refl 0
    · omega
  zero_symm h₁ h₂ := by
    by_cases heq : h₁ = h₂
    · subst heq; simp
    · by_cases hblk : h₁.1 = h₂.1
      · simp [heq, Ne.symm heq, hblk]
      · simp only [heq, Ne.symm heq, hblk, Ne.symm hblk, ↓reduceIte]
        rw [stubCount_symm A d hsym hblk]
  symm h₁ h₂ := by
    by_cases heq : h₁ = h₂
    · subst heq; simp
    · by_cases hblk : h₁.1 = h₂.1
      · simp [heq, Ne.symm heq, hblk]
      · simp only [heq, Ne.symm heq, hblk, Ne.symm hblk, ↓reduceIte]
        rw [stubCount_symm A d hsym hblk]

lemma unfoldGCM_neg_imp [DecidableEq I] (A : GCM I) (d : I → ℕ)
    (hsym : ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i)
    {h₁ h₂ : UnfoldedIdx d} (hneg : (unfoldGCM A d hsym).entry h₁ h₂ < 0) :
    h₁.1 ≠ h₂.1 ∧ A.entry h₁.1 h₂.1 < 0 := by
  unfold unfoldGCM at hneg
  dsimp only at hneg
  by_cases heq : h₁ = h₂
  · simp [heq] at hneg
  · by_cases hblk : h₁.1 = h₂.1
    · simp [heq, hblk] at hneg
    · simp only [heq, hblk, ↓reduceIte] at hneg
      refine ⟨hblk, ?_⟩
      by_contra hnot
      have h0 : A.entry h₁.1 h₂.1 = 0 := A.eq_zero_of_not_neg hblk hnot
      have hm0 : A.mult h₁.1 h₂.1 = 0 := by simp [GCM.mult, h0]
      have hsc0 : stubCount A d h₁ h₂ = 0 := by simp [stubCount, hm0]
      omega

lemma sum_unfoldGCM_block [DecidableEq I] (A : GCM I) (d : I → ℕ)
    (hsym : ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i)
    {i j : I} (hne : i ≠ j) (c₁ : Fin (d i)) :
    (∑ c₂ : Fin (d j), (unfoldGCM A d hsym).entry ⟨i, c₁⟩ ⟨j, c₂⟩) = A.entry i j := by
  have hterm : ∀ c₂ : Fin (d j),
      (unfoldGCM A d hsym).entry ⟨i, c₁⟩ ⟨j, c₂⟩ = -(stubCount A d ⟨i, c₁⟩ ⟨j, c₂⟩ : ℤ) := by
    intro c₂
    unfold unfoldGCM
    dsimp only
    have hne_sig : (⟨i, c₁⟩ : UnfoldedIdx d) ≠ ⟨j, c₂⟩ := fun h => hne (congrArg Sigma.fst h)
    simp [hne_sig, hne]
  simp_rw [hterm, Finset.sum_neg_distrib]
  rw [← Nat.cast_sum, sum_stubCount_block A d hsym hne c₁, A.int_mult_of_ne hne, neg_neg]

end BlockFolding

section UnfoldedSequence

variable {I : Type*}

/-- Cumulative block start index `∑_{m < r} d(ι m)`. -/
def blockStart (ι : ℕ → I) (d : I → ℕ) (r : ℕ) : ℕ :=
  ∑ m ∈ Finset.range r, d (ι m)

lemma blockStart_zero (ι : ℕ → I) (d : I → ℕ) : blockStart ι d 0 = 0 := by
  simp [blockStart]

lemma blockStart_succ (ι : ℕ → I) (d : I → ℕ) (r : ℕ) :
    blockStart ι d (r + 1) = blockStart ι d r + d (ι r) := by
  simp [blockStart, Finset.sum_range_succ]

lemma blockStart_strictMono (ι : ℕ → I) (d : I → ℕ) (hd : ∀ i, 0 < d i) :
    StrictMono (blockStart ι d) := by
  refine strictMono_nat_of_lt_succ (fun r => ?_)
  rw [blockStart_succ]
  have := hd (ι r)
  omega

lemma exists_lt_blockStart (ι : ℕ → I) (d : I → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    ∃ m : ℕ, n < blockStart ι d m :=
  ⟨n + 1, lt_of_lt_of_le (Nat.lt_succ_self n) ((blockStart_strictMono ι d hd).id_le (n + 1))⟩

/-- Unique original position `r` whose expanded block contains `n`. -/
def blockOf (ι : ℕ → I) (d : I → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) : ℕ :=
  Nat.find (exists_lt_blockStart ι d hd n) - 1

lemma blockStart_blockOf_le (ι : ℕ → I) (d : I → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    blockStart ι d (blockOf ι d hd n) ≤ n := by
  let m := Nat.find (exists_lt_blockStart ι d hd n)
  have hm_lt : n < blockStart ι d m := Nat.find_spec (exists_lt_blockStart ι d hd n)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, blockStart_zero] at hm_lt
    omega
  have hprev : ¬ n < blockStart ι d (m - 1) :=
    Nat.find_min (exists_lt_blockStart ι d hd n) (by omega)
  exact le_of_not_gt hprev

lemma lt_blockStart_blockOf_succ (ι : ℕ → I) (d : I → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) :
    n < blockStart ι d (blockOf ι d hd n + 1) := by
  let m := Nat.find (exists_lt_blockStart ι d hd n)
  have hm_lt : n < blockStart ι d m := Nat.find_spec (exists_lt_blockStart ι d hd n)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, blockStart_zero] at hm_lt
    omega
  have hsucc : blockOf ι d hd n + 1 = m := by
    unfold blockOf
    omega
  rw [hsucc]
  exact hm_lt

lemma blockOf_eq_of_bounds (ι : ℕ → I) (d : I → ℕ) (hd : ∀ i, 0 < d i) {r n : ℕ}
    (h1 : blockStart ι d r ≤ n) (h2 : n < blockStart ι d (r + 1)) :
    blockOf ι d hd n = r := by
  have hmono := blockStart_strictMono ι d hd
  have ha := blockStart_blockOf_le ι d hd n
  have hb := lt_blockStart_blockOf_succ ι d hd n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : blockOf ι d hd n + 1 ≤ r := hlt
    have := hmono.monotone hle
    omega
  · have hle : r + 1 ≤ blockOf ι d hd n := hgt
    have := hmono.monotone hle
    omega

/-- Block-expanded sequence `î : ℕ → UnfoldedIdx d` (`RESULT-3.md` §4). -/
def unfoldSeq (ι : ℕ → I) (d : I → ℕ) (hd : ∀ i, 0 < d i) (n : ℕ) : UnfoldedIdx d :=
  ⟨ι (blockOf ι d hd n),
    ⟨n - blockStart ι d (blockOf ι d hd n), by
      have h1 := blockStart_blockOf_le ι d hd n
      have h2 := lt_blockStart_blockOf_succ ι d hd n
      rw [blockStart_succ] at h2
      omega⟩⟩

lemma unfoldSeq_blockStart_add (ι : ℕ → I) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (r : ℕ) (c : Fin (d (ι r))) :
    unfoldSeq ι d hd (blockStart ι d r + c.val) = ⟨ι r, c⟩ := by
  have hbo : blockOf ι d hd (blockStart ι d r + c.val) = r := by
    apply blockOf_eq_of_bounds ι d hd
    · omega
    · rw [blockStart_succ]; omega
  unfold unfoldSeq
  refine Sigma.ext (by dsimp only; rw [hbo]) ?_
  have haux : ∀ (r' : ℕ) (hr : r' = r)
      (h : blockStart ι d r + c.val - blockStart ι d r' < d (ι r')),
      HEq (⟨blockStart ι d r + c.val - blockStart ι d r', h⟩ : Fin (d (ι r'))) c := by
    rintro _ rfl h
    apply heq_of_eq
    apply Fin.ext
    dsimp only
    omega
  exact haux _ hbo _

lemma unfoldSeq_blockStart_add_eq (ι : ℕ → I) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    {r : ℕ} {i : I} (hr : ι r = i) (c : Fin (d i)) :
    unfoldSeq ι d hd (blockStart ι d r + c.val) = ⟨i, c⟩ := by
  subst hr
  exact unfoldSeq_blockStart_add ι d hd r c

lemma unfoldSeq_valid {ι : ℕ → I} (hι : IsValidSeq ι) (d : I → ℕ) (hd : ∀ i, 0 < d i) :
    IsValidSeq (unfoldSeq ι d hd) where
  adj_ne n := by
    let r := blockOf ι d hd n
    have h1 : blockStart ι d r ≤ n := blockStart_blockOf_le ι d hd n
    have h2 : n < blockStart ι d (r + 1) := lt_blockStart_blockOf_succ ι d hd n
    by_cases hlt : n + 1 < blockStart ι d (r + 1)
    · have hbo1 : blockOf ι d hd (n + 1) = r := blockOf_eq_of_bounds ι d hd (by omega) hlt
      intro heq
      have hval : (unfoldSeq ι d hd n).2.val = (unfoldSeq ι d hd (n + 1)).2.val := by
        rw [heq]
      simp only [unfoldSeq, hbo1] at hval
      change n - blockStart ι d r = n + 1 - blockStart ι d r at hval
      omega
    · have heq_b : n + 1 = blockStart ι d (r + 1) := by omega
      have hbo1 : blockOf ι d hd (n + 1) = r + 1 := by
        apply blockOf_eq_of_bounds ι d hd (by omega)
        have hsucc := blockStart_succ ι d (r + 1)
        have hpos := hd (ι (r + 1))
        omega
      intro heq
      have hfst := congrArg Sigma.fst heq
      simp only [unfoldSeq, hbo1] at hfst
      exact hι.adj_ne r hfst
  inf_many h N := by
    rcases h with ⟨i, c⟩
    rcases hι.inf_many i N with ⟨r, hrN, hιr⟩
    refine ⟨blockStart ι d r + c.val, ?_, ?_⟩
    · have hle : r ≤ blockStart ι d r := (blockStart_strictMono ι d hd).id_le r
      omega
    · subst hιr
      exact unfoldSeq_blockStart_add ι d hd r c

variable [DecidableEq I]

/-- Golden position formula: `posOf î t ⟨i, c⟩ = blockStart (posOf ι t i) + c.val`. -/
lemma posOf_unfoldSeq {ι : ℕ → I} (hι : IsValidSeq ι) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (t : ℕ) (h : UnfoldedIdx d) :
    posOf (unfoldSeq ι d hd) (unfoldSeq_valid hι d hd) t h =
      blockStart ι d (posOf ι hι t h.1) + h.2.val := by
  rcases h with ⟨i, c⟩
  dsimp only
  have hmono := blockStart_strictMono ι d hd
  have hhit : ∀ s : ℕ, unfoldSeq ι d hd (blockStart ι d (posOf ι hι s i) + c.val) = ⟨i, c⟩ :=
    fun s => unfoldSeq_blockStart_add_eq ι d hd (seq_posOf ι hι s i) c
  induction t with
  | zero =>
    change Nat.find ((unfoldSeq_valid hι d hd).inf_many ⟨i, c⟩ 0) = _
    apply le_antisymm
    · exact Nat.find_min' _ ⟨Nat.zero_le _, hhit 0⟩
    · by_contra hlt
      have hspec := Nat.find_spec ((unfoldSeq_valid hι d hd).inf_many ⟨i, c⟩ 0)
      set n := Nat.find ((unfoldSeq_valid hι d hd).inf_many ⟨i, c⟩ 0)
      have hιr : ι (blockOf ι d hd n) = i := congrArg Sigma.fst hspec.2
      have hcval : n - blockStart ι d (blockOf ι d hd n) = c.val := by
        have h2 := congrArg (fun x : UnfoldedIdx d => x.2.val) hspec.2
        exact h2
      have hr_ge : posOf ι hι 0 i ≤ blockOf ι d hd n := by
        by_contra hr_lt
        exact seq_ne_of_lt_posOf_zero ι hι (lt_of_not_ge hr_lt) hιr
      rcases eq_or_lt_of_le hr_ge with hreq | hrgt
      · have hle := blockStart_blockOf_le ι d hd n
        rw [← hreq] at hle hcval
        omega
      · have h1 : blockStart ι d (posOf ι hι 0 i + 1) ≤ blockStart ι d (blockOf ι d hd n) :=
          hmono.monotone hrgt
        have h2 := blockStart_blockOf_le ι d hd n
        rw [blockStart_succ, seq_posOf ι hι] at h1
        have hc_lt := c.isLt
        omega
  | succ t ih =>
    change Nat.find ((unfoldSeq_valid hι d hd).inf_many ⟨i, c⟩
      (posOf (unfoldSeq ι d hd) (unfoldSeq_valid hι d hd) t ⟨i, c⟩ + 1)) = _
    rw [ih]
    apply le_antisymm
    · refine Nat.find_min' _ ⟨?_, hhit (t + 1)⟩
      have hstep : posOf ι hι t i + 1 ≤ posOf ι hι (t + 1) i := posOf_lt_succ ι hι t i
      have h1 := hmono.monotone hstep
      rw [blockStart_succ, seq_posOf ι hι] at h1
      have hc_lt := c.isLt
      omega
    · by_contra hlt
      have hspec := Nat.find_spec ((unfoldSeq_valid hι d hd).inf_many ⟨i, c⟩
        (blockStart ι d (posOf ι hι t i) + c.val + 1))
      set n := Nat.find ((unfoldSeq_valid hι d hd).inf_many ⟨i, c⟩
        (blockStart ι d (posOf ι hι t i) + c.val + 1))
      have hιr : ι (blockOf ι d hd n) = i := congrArg Sigma.fst hspec.2
      have hcval : n - blockStart ι d (blockOf ι d hd n) = c.val :=
        congrArg (fun x : UnfoldedIdx d => x.2.val) hspec.2
      have hbn_le := blockStart_blockOf_le ι d hd n
      have hbn_lt := lt_blockStart_blockOf_succ ι d hd n
      -- Show posOf ι hι t i < blockOf n
      have hr_gt_t : posOf ι hι t i < blockOf ι d hd n := by
        by_contra hle
        rcases eq_or_lt_of_le (le_of_not_gt hle) with hreq | hrlt
        · rw [hreq] at hbn_le hcval
          have hn_ge := hspec.1
          omega
        · have h1 : blockStart ι d (blockOf ι d hd n + 1) ≤ blockStart ι d (posOf ι hι t i) :=
            hmono.monotone hrlt
          have hn_ge := hspec.1
          omega
      -- Hence posOf ι hι (t + 1) i ≤ blockOf n
      have hr_ge : posOf ι hι (t + 1) i ≤ blockOf ι d hd n := by
        by_contra hr_lt
        exact seq_ne_between_posOf ι hι hr_gt_t (lt_of_not_ge hr_lt) hιr
      rcases eq_or_lt_of_le hr_ge with hreq | hrgt
      · rw [← hreq] at hbn_le hcval
        omega
      · have h1 : blockStart ι d (posOf ι hι (t + 1) i + 1) ≤ blockStart ι d (blockOf ι d hd n) :=
          hmono.monotone hrgt
        rw [blockStart_succ, seq_posOf ι hι] at h1
        have hc_lt := c.isLt
        omega

/-- Strict order on positions across distinct blocks is preserved identically by unfolding. -/
lemma posOf_unfoldSeq_lt_iff {ι : ℕ → I} (hι : IsValidSeq ι) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    {t₁ t₂ : ℕ} {h₁ h₂ : UnfoldedIdx d} (hne : h₁.1 ≠ h₂.1) :
    posOf (unfoldSeq ι d hd) (unfoldSeq_valid hι d hd) t₁ h₁ <
      posOf (unfoldSeq ι d hd) (unfoldSeq_valid hι d hd) t₂ h₂ ↔
      posOf ι hι t₁ h₁.1 < posOf ι hι t₂ h₂.1 := by
  rw [posOf_unfoldSeq hι d hd, posOf_unfoldSeq hι d hd]
  have hmono := blockStart_strictMono ι d hd
  have hne_pos : posOf ι hι t₁ h₁.1 ≠ posOf ι hι t₂ h₂.1 := fun heq =>
    hne (congrArg Prod.snd (posOf_inj ι hι (u := (t₁, h₁.1)) (v := (t₂, h₂.1)) heq))
  constructor
  · intro hlt
    by_contra hge
    have hgt : posOf ι hι t₂ h₂.1 < posOf ι hι t₁ h₁.1 := lt_of_le_of_ne (le_of_not_gt hge) hne_pos.symm
    have hstep : posOf ι hι t₂ h₂.1 + 1 ≤ posOf ι hι t₁ h₁.1 := hgt
    have h1 := hmono.monotone hstep
    rw [blockStart_succ, seq_posOf ι hι] at h1
    have hc2 := h₂.2.isLt
    omega
  · intro hlt
    have hstep : posOf ι hι t₁ h₁.1 + 1 ≤ posOf ι hι t₂ h₂.1 := hlt
    have h1 := hmono.monotone hstep
    rw [blockStart_succ, seq_posOf ι hι] at h1
    have hc1 := h₁.2.isLt
    omega

lemma unfoldSeq_offset {ι : ℕ → I} (hι : IsValidSeq ι) (d : I → ℕ) (hd : ∀ i, 0 < d i)
    {h₁ h₂ : UnfoldedIdx d} (hne : h₁.1 ≠ h₂.1) :
    offset (unfoldSeq ι d hd) (unfoldSeq_valid hι d hd) h₂ h₁ = offset ι hι h₂.1 h₁.1 := by
  unfold offset
  simp only [posOf_unfoldSeq_lt_iff hι d hd hne]

/-- The block-expanded sequence `î` is adapted to the unfolded symmetric GCM `Â`. -/
lemma unfoldSeq_isAdapted [Fintype I] {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hsym : ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i) :
    IsAdapted (unfoldGCM A d hsym).toGCM (unfoldSeq ι d hd) := by
  apply isAdapted_of_interlace (unfoldSeq_valid hA.valid d hd)
  intro h₁ h₂ hneg t
  obtain ⟨hne, hnegA⟩ := unfoldGCM_neg_imp A d hsym hneg
  rw [unfoldSeq_offset hA.valid d hd hne,
    posOf_unfoldSeq_lt_iff hA.valid d hd hne,
    posOf_unfoldSeq_lt_iff hA.valid d hd hne.symm]
  exact posOf_interlace hA hnegA t

end UnfoldedSequence

section CoefficientSumDescent

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Coefficient-sum homomorphism `F : Form (UnfoldedIdx d) →+ Form I` sending `x̂_{t, h} ↦ x_{t, h.1}`. -/
noncomputable def foldForm (d : I → ℕ) : Form (UnfoldedIdx d) →+ Form I :=
  Finsupp.mapDomain.addMonoidHom (fun u : ℕ × UnfoldedIdx d => (u.1, u.2.1))

omit [Fintype I] [DecidableEq I] in
lemma foldForm_xCoord (d : I → ℕ) (t : ℕ) (h : UnfoldedIdx d) :
    foldForm d (xCoord (t, h)) = xCoord (t, h.1) := by
  unfold foldForm xCoord
  exact Finsupp.mapDomain_single

omit [Fintype I] [DecidableEq I] in
lemma foldForm_zsmul (d : I → ℕ) (c : ℤ) (φ : Form (UnfoldedIdx d)) :
    foldForm d (c • φ) = c • foldForm d φ :=
  map_zsmul (foldForm d) c φ

omit [Fintype I] in
/-- Evaluating `F(φ)` at `(t, i)` sums `φ` over all clones `c ∈ Fin (d i)` in block `C_i`. -/
lemma foldForm_apply (d : I → ℕ) (φ : Form (UnfoldedIdx d)) (t : ℕ) (i : I) :
    foldForm d φ (t, i) = ∑ c : Fin (d i), φ (t, ⟨i, c⟩) := by
  induction φ using Finsupp.induction_linear with
  | zero => simp
  | add φ₁ φ₂ h₁ h₂ =>
    rw [map_add, Finsupp.add_apply, h₁, h₂, ← Finset.sum_add_distrib]
    simp
  | single u a =>
    rcases u with ⟨tu, ⟨iu, cu⟩⟩
    change (Finsupp.mapDomain (fun p : ℕ × UnfoldedIdx d => (p.1, p.2.1))
      (Finsupp.single (tu, ⟨iu, cu⟩) a)) (t, i) = _
    rw [Finsupp.mapDomain_single, Finsupp.single_apply]
    by_cases hti : (tu, iu) = (t, i)
    · rcases Prod.mk.inj hti with ⟨rfl, rfl⟩
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single cu]
      · simp
      · intro c _ hne
        have hne' : (tu, (⟨iu, cu⟩ : UnfoldedIdx d)) ≠ (tu, ⟨iu, c⟩) := by
          intro heq
          exact hne (eq_of_heq (Sigma.mk.inj (Prod.mk.inj heq).2).2).symm
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ cu) h
    · rw [ite_eq_right hti]
      symm
      apply Finset.sum_eq_zero
      intro c _
      have hne' : (tu, (⟨iu, cu⟩ : UnfoldedIdx d)) ≠ (t, ⟨i, c⟩) := by
        intro heq
        apply hti
        exact Prod.ext (Prod.mk.inj heq).1 (congrArg Sigma.fst (Prod.mk.inj heq).2)
      simp [hne']

/-- **Equation (8) of `RESULT-3.md`**: `F(β̂_{t, h}) = β^A_{t, h.1}` for every `t, h`. -/
theorem foldForm_beta {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hsym : ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i)
    (t : ℕ) (h : UnfoldedIdx d) :
    foldForm d (betaDouble (unfoldGCM A d hsym).toGCM (unfoldSeq ι d hd)
      (unfoldSeq_valid hA.valid d hd) (t, h)) =
      betaDouble A ι hA.valid (t, h.1) := by
  set Â := unfoldGCM A d hsym
  set î := unfoldSeq ι d hd
  set hî := unfoldSeq_valid hA.valid d hd
  unfold betaDouble
  dsimp only
  rw [map_add, map_add, map_sum, foldForm_xCoord, foldForm_xCoord]
  congr 1
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : h.1 = j
  · subst hji
    have hdiag : ¬ A.entry h.1 h.1 < 0 := by rw [A.diag]; omega
    rw [ite_eq_right hdiag]
    apply Finset.sum_eq_zero
    intro c' _
    have hnot : ¬ Â.entry h ⟨h.1, c'⟩ < 0 := by
      intro hneg
      exact (unfoldGCM_neg_imp A d hsym hneg).1 rfl
    rw [ite_eq_right hnot, map_zero]
  · have hterm : ∀ c' : Fin (d j),
        foldForm d (if Â.toGCM.entry h ⟨j, c'⟩ < 0 then
          Â.toGCM.entry h ⟨j, c'⟩ • xCoord (t + offset î hî ⟨j, c'⟩ h, ⟨j, c'⟩) else 0) =
        Â.toGCM.entry h ⟨j, c'⟩ • xCoord (t + offset ι hA.valid j h.1, j) := by
      intro c'
      have hoff : offset î hî ⟨j, c'⟩ h = offset ι hA.valid j h.1 :=
        unfoldSeq_offset hA.valid d hd (h₁ := h) (h₂ := ⟨j, c'⟩) hji
      by_cases hneg : Â.toGCM.entry h ⟨j, c'⟩ < 0
      · rw [ite_eq_left hneg, foldForm_zsmul, foldForm_xCoord, hoff]
      · have hne_sig : h ≠ ⟨j, c'⟩ := fun heq => hji (congrArg Sigma.fst heq)
        have h0 : Â.toGCM.entry h ⟨j, c'⟩ = 0 := Â.toGCM.eq_zero_of_not_neg hne_sig hneg
        rw [ite_eq_right hneg, h0, map_zero, zero_zsmul]
    rw [Finset.sum_congr rfl (fun c' _ => hterm c')]
    rw [← Finset.sum_smul]
    have hsum_blk : (∑ c' : Fin (d j), Â.toGCM.entry h ⟨j, c'⟩) = A.entry h.1 j := by
      rcases h with ⟨i, c₁⟩
      exact sum_unfoldGCM_block A d hsym hji c₁
    rw [hsum_blk]
    by_cases hnegA : A.entry h.1 j < 0
    · rw [ite_eq_left hnegA]
    · rw [ite_eq_right hnegA, A.eq_zero_of_not_neg hji hnegA, zero_zsmul]

private lemma exists_pos_of_sum_pos {α : Type*} [Fintype α] {f : α → ℤ}
    (h : 0 < ∑ a : α, f a) : ∃ a : α, 0 < f a := by
  by_contra hall
  push Not at hall
  have hle : ∑ a : α, f a ≤ 0 := Finset.sum_nonpos (fun a _ => hall a)
  omega

private lemma exists_neg_of_sum_neg {α : Type*} [Fintype α] {f : α → ℤ}
    (h : ∑ a : α, f a < 0) : ∃ a : α, f a < 0 := by
  by_contra hall
  push Not at hall
  have hge : 0 ≤ ∑ a : α, f a := Finset.sum_nonneg (fun a _ => hall a)
  omega

/-- **Symmetrizable Descent & Criterion (21) (`RESULT-3.md` §4)**:
For EVERY generalized Cartan matrix `A` with a positive integral symmetrizer `d`,
EVERY adapted sequence `ι`, and EVERY seed `b = (s, k)`:
1. `PosOrbit = SignedOrbit` (Kanakubo's Criterion (21));
2. `SignedOrbit = Trop(M_{s,k,ι})`;
3. Every `φ ∈ SignedOrbit` has nonnegative coefficients at layer `s` and at layer `0`
   (`Ξ'`-positivity, Kanakubo eq. (14));
4. For any clone `h₀ ∈ C_k`, `F '' Trop(M̂_{s, h₀, î}) = Trop(M_{s, k, ι})`. -/
theorem symmetrizable_criterion_21_nat {A : GCM I} {ι : ℕ → I} (hA : IsAdapted A ι)
    (d : I → ℕ) (hd : ∀ i, 0 < d i)
    (hsym : ∀ i j, (d i : ℤ) * A.entry i j = (d j : ℤ) * A.entry j i)
    (b : ℕ × I) (c₀ : Fin (d b.2)) :
    let Â := unfoldGCM A d hsym
    let î := unfoldSeq ι d hd
    let hÂ := unfoldSeq_isAdapted hA d hd hsym
    ({φ | SignedOrbit A ι hA.valid b φ} = {φ | PosOrbit A ι hA.valid b φ}) ∧
    ({φ | PosOrbit A ι hA.valid b φ} =
      trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X}) ∧
    (∀ φ, SignedOrbit A ι hA.valid b φ → ∀ j : I, 0 ≤ φ (b.1, j)) ∧
    (∀ φ, SignedOrbit A ι hA.valid b φ → ∀ j : I, 0 ≤ φ (0, j)) ∧
    ((foldForm d) '' (trop '' {X | MonomialComp Â.toGCM î hÂ.valid b.1 ⟨b.2, c₀⟩ X}) =
      trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X}) := by
  intro Â î hÂ
  let h₀ : UnfoldedIdx d := ⟨b.2, c₀⟩
  let bHat : ℕ × UnfoldedIdx d := (b.1, h₀)
  obtain ⟨hUp_eq, hUp_M, hUp_layer, hUp_expand⟩ := symmetric_orbit_summary hÂ bHat
  let UHat : Set (Form (UnfoldedIdx d)) := {phiHat | PosOrbit Â.toGCM î hÂ.valid bHat phiHat}
  let W : Set (Form I) := (foldForm d) '' UHat
  -- Verify all four hypotheses of Lemma 3 for W downstairs
  have hW_seed : xCoord b ∈ W :=
    ⟨xCoord bHat, PosOrbit.seed, foldForm_xCoord d b.1 h₀⟩
  have hW_closed : ∀ (u : ℕ × I) {φ : Form I}, φ ∈ W → unitAction A ι hA.valid u φ ∈ W := by
    rintro ⟨t, i⟩ φ ⟨phiHat, hphiHat, rfl⟩
    unfold unitAction
    by_cases hpos : 0 < foldForm d phiHat (t, i)
    · rw [ite_eq_left hpos]
      rw [foldForm_apply] at hpos
      obtain ⟨c, hcpos⟩ := exists_pos_of_sum_pos hpos
      have hact_mem : unitAction Â.toGCM î hÂ.valid (t, ⟨i, c⟩) phiHat ∈ UHat := by
        have hS : SignedOrbit Â.toGCM î hÂ.valid bHat phiHat := by
          have : phiHat ∈ {ψ | SignedOrbit Â.toGCM î hÂ.valid bHat ψ} := by
            rw [hUp_eq]; exact hphiHat
          exact this
        have hS' : SignedOrbit Â.toGCM î hÂ.valid bHat
            (unitAction Â.toGCM î hÂ.valid (t, ⟨i, c⟩) phiHat) := SignedOrbit.step _ hS
        change _ ∈ {ψ | PosOrbit Â.toGCM î hÂ.valid bHat ψ}
        rw [← hUp_eq]; exact hS'
      refine ⟨unitAction Â.toGCM î hÂ.valid (t, ⟨i, c⟩) phiHat, hact_mem, ?_⟩
      unfold unitAction
      rw [ite_eq_left hcpos, map_sub, foldForm_beta hA d hd hsym t ⟨i, c⟩]
    · rw [ite_eq_right hpos]
      by_cases hneg : foldForm d phiHat (t, i) < 0
      · rw [ite_eq_left hneg]
        cases t with
        | zero => exact ⟨phiHat, hphiHat, rfl⟩
        | succ tp =>
          rw [foldForm_apply] at hneg
          obtain ⟨c, hcneg⟩ := exists_neg_of_sum_neg hneg
          have hact_mem : unitAction Â.toGCM î hÂ.valid (tp + 1, ⟨i, c⟩) phiHat ∈ UHat := by
            have hS : SignedOrbit Â.toGCM î hÂ.valid bHat phiHat := by
              have : phiHat ∈ {ψ | SignedOrbit Â.toGCM î hÂ.valid bHat ψ} := by
                rw [hUp_eq]; exact hphiHat
              exact this
            have hS' : SignedOrbit Â.toGCM î hÂ.valid bHat
                (unitAction Â.toGCM î hÂ.valid (tp + 1, ⟨i, c⟩) phiHat) := SignedOrbit.step _ hS
            change _ ∈ {ψ | PosOrbit Â.toGCM î hÂ.valid bHat ψ}
            rw [← hUp_eq]; exact hS'
          refine ⟨unitAction Â.toGCM î hÂ.valid (tp + 1, ⟨i, c⟩) phiHat, hact_mem, ?_⟩
          unfold unitAction
          have hnotpos : ¬ 0 < phiHat (tp + 1, ⟨i, c⟩) := by omega
          rw [ite_eq_right hnotpos, ite_eq_left hcneg, map_add, foldForm_beta hA d hd hsym tp ⟨i, c⟩]
      · rw [ite_eq_right hneg]
        exact ⟨phiHat, hphiHat, rfl⟩
  have hW_layer : ∀ {φ : Form I}, φ ∈ W → ∀ j : I, 0 ≤ φ (b.1, j) := by
    rintro φ ⟨phiHat, hphiHat, rfl⟩ j
    rw [foldForm_apply]
    exact Finset.sum_nonneg (fun c _ => hUp_layer phiHat hphiHat ⟨j, c⟩)
  have hW_expand : ∀ {φ : Form I}, φ ∈ W →
      ∃ n : (ℕ × I) →₀ ℕ, (∀ u ∈ n.support, b.1 ≤ u.1) ∧
        φ = xCoord b - n.sum (fun u c => (c : ℤ) • betaDouble A ι hA.valid u) := by
    rintro φ ⟨phiHat, hphiHat, rfl⟩
    obtain ⟨nHat, hnHat_supp, hphiHat_exp⟩ := hUp_expand phiHat hphiHat
    let n : (ℕ × I) →₀ ℕ :=
      Finsupp.mapDomain (fun p : ℕ × UnfoldedIdx d => (p.1, p.2.1)) nHat
    refine ⟨n, ?_, ?_⟩
    · intro u hu
      have hsub := Finsupp.mapDomain_support hu
      rw [Finset.mem_image] at hsub
      rcases hsub with ⟨p, hp, rfl⟩
      exact hnHat_supp p hp
    · rw [hphiHat_exp, map_sub, foldForm_xCoord]
      congr 1
      -- F (∑ p, (nHat p : ℤ) • β̂ p) = ∑ u, (n u : ℤ) • β u
      dsimp only [n]
      rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
        (fun _ c₁ c₂ => by push_cast; rw [add_zsmul])]
      unfold Finsupp.sum
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro p _
      rw [foldForm_zsmul, foldForm_beta hA d hd hsym p.1 p.2]
  -- Apply Lemma 3 downstairs!
  obtain ⟨hW_Signed, hSigned_Pos, hPos_M⟩ :=
    lemma3_orbit_eq hA b W hW_seed hW_closed hW_layer hW_expand
  refine ⟨hSigned_Pos, hPos_M, ?_, ?_, ?_⟩
  · intro φ hφ j
    have hmem : φ ∈ W := by rw [hW_Signed]; exact hφ
    exact hW_layer hmem j
  · intro φ hφ j
    by_cases hb0 : b.1 = 0
    · have hmem : φ ∈ W := by rw [hW_Signed]; exact hφ
      rw [← hb0]
      exact hW_layer hmem j
    · have hmem : φ ∈ W := by rw [hW_Signed]; exact hφ
      obtain ⟨n, hnsupp, hφ_exp⟩ := hW_expand hmem
      rw [hφ_exp, Finsupp.sub_apply, xCoord_apply]
      have hxb : b ≠ (0, j) := fun heq => hb0 (congrArg Prod.fst heq)
      rw [ite_eq_right hxb, zero_sub]
      simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hsum0 : ∑ u ∈ n.support, (n u : ℤ) * betaDouble A ι hA.valid u (0, j) = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have hge := hnsupp u hu
        have hb : betaDouble A ι hA.valid u (0, j) = 0 := by
          by_contra hne
          have := betaDouble_layer_ge A ι hA.valid hne
          omega
        simp [hb]
      rw [hsum0, neg_zero]
  · change (foldForm d) '' (trop '' {X | MonomialComp Â.toGCM î hÂ.valid b.1 h₀ X}) = _
    rw [← hUp_M]
    exact hW_Signed.trans (hSigned_Pos.trans hPos_M)

/-- **Kanakubo's Criterion (21)** for ANY symmetrizable generalized Cartan matrix `A`
(admitting a positive symmetrizer over an arbitrary linearly ordered field `K`, e.g. `ℚ` or `ℝ`)
and ANY adapted sequence `ι`. -/
theorem kanakubo_criterion_21
    {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : GCM I} (hSym : A.IsSymmetrizableOver K) {ι : ℕ → I} (hA : IsAdapted A ι)
    (b : ℕ × I) :
    ({φ | SignedOrbit A ι hA.valid b φ} = {φ | PosOrbit A ι hA.valid b φ}) ∧
    ({φ | PosOrbit A ι hA.valid b φ} =
      trop '' {X | MonomialComp A ι hA.valid b.1 b.2 X}) ∧
    (∀ φ, SignedOrbit A ι hA.valid b φ → ∀ j : I, 0 ≤ φ (0, j)) := by
  obtain ⟨d, hd, hsym⟩ := A.hasNatSymmetrizer_of_field hSym
  obtain ⟨h1, h2, _, h4, _⟩ :=
    symmetrizable_criterion_21_nat hA d hd hsym b ⟨0, hd b.2⟩
  exact ⟨h1, h2, h4⟩

end CoefficientSumDescent

end Kanakubo
