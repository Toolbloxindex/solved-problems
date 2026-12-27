module

public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Constructions
public import BlachereScenery.MissingCuts

/-!
# Theorem 1: Exponential Cylinder Continuity, Absence of Bad Configurations, and Continuous Version

This file formalizes Section "Comparing cylinders" and Theorem 1 of `RESULT.md` verbatim,
resolving Blachère, den Hollander, and Steif (2011), Conjecture 1.4 and `(EG2)`:
1. Prefix-cut bijection `{s : Path n // k ∈ cuts s} ≃ {p // EndsAtMax p} × {q // NonnegPath q}`,
   exact factorization of `W_w(s)` and `W0_w(b, s)` across a right cut `k`, and earlier-cut
   prefix localization (`j < k → (j ∈ cuts s ↔ j ∈ cuts p)`).
2. Exact prefix-cut factorization for first-cut events `μ(Y_0 = b, k = min(C_n ∩ A))` and
   first-cut monotonicity `μ(Y_0 = b, k = min(C_n ∩ A)) ≥ ν(Y_0 = b, k = min(C_n ∩ A))`
   whenever `w, w'` agree on `< m`, `k ∈ A ⊆ {0, ..., m - 1}`, and `μ(k ∈ C_n) ≥ ν(k ∈ C_n)`.
3. Total probability sandwich yielding `b_μ ≤ b_ν` and `|g_n(w) - g_n(w')| ≤ b_ν ≤ exp(-κ m / 2)`.
4. **Theorem 1 (`theorem1_cylinder_continuity`)** for ALL `4/5 < p ≤ 1` and ALL `0 ≤ ε < 1`:
   `∃ c > 0, ∀ n m w w', 1 ≤ m → m ≤ n → (∀ i, i.val < m → w i = w' i) → |g_n p eps w - g_n p eps w'| ≤ exp(-c * m)`.
5. Consequences:
   - **Absence of bad configurations** (`theorem1_no_bad_configurations`, BHS 2011 Definition 1.1).
   - **Tower bound** (`g_n_tower_bound`) and **uniform convergence to a continuous version**
     `g_inf : (ℕ → Bool) → ℝ` on the product space `{0, 1}^ℕ` (`theorem1_continuous_version`).
-/

@[expose] public section

namespace BlachereScenery

open scoped BigOperators

/-! ## 1. Prefix-Cut Bijection and Exact Factorization -/

/-- A path `p : Path N` ends at its maximum iff `∀ i, p i ≤ p N`. -/
def EndsAtMax {N : ℕ} (p : Path N) : Prop :=
  ∀ i : Fin (N + 1), p i ≤ p (Fin.last N)

instance {N : ℕ} (p : Path N) : Decidable (EndsAtMax p) := by
  unfold EndsAtMax; infer_instance

/-- A path `q : Path N` is nonnegative iff `∀ j, 0 ≤ q j`. -/
def NonnegPath {N : ℕ} (q : Path N) : Prop :=
  ∀ j : Fin (N + 1), 0 ≤ q j

instance {N : ℕ} (q : Path N) : Decidable (NonnegPath q) := by
  unfold NonnegPath; infer_instance

lemma allRight_endsAtMax (N : ℕ) : EndsAtMax (Path.allRight N) := fun i => by
  change (i.val : ℤ) ≤ (N : ℤ)
  have := Nat.lt_succ_iff.mp i.isLt
  omega

lemma allRight_nonnegPath (N : ℕ) : NonnegPath (Path.allRight N) := fun j => by
  change (0 : ℤ) ≤ (j.val : ℤ)
  omega

/-- Glue prefix `p : Path k` and suffix `q : Path (n - k - 1)` across a right step at `k`. -/
def glueCut {n : ℕ} (k : Fin n) (p : Path k.val) (q : Path (n - k.val - 1)) : Path n where
  val i :=
    if hi : i.val ≤ k.val then
      p ⟨i.val, by omega⟩
    else
      p (Fin.last k.val) + 1 + q ⟨i.val - k.val - 1, by omega⟩
  start := by
    have h0 : (0 : Fin (n + 1)).val ≤ k.val := Nat.zero_le _
    rw [dite_eq_left h0]
    exact p.start
  step_bound i := by
    by_cases hlt : i.val < k.val
    · have h1 : i.succ.val ≤ k.val := by simp [Fin.val_succ]; omega
      have h2 : i.castSucc.val ≤ k.val := by simp [Fin.val_castSucc]; omega
      rw [dite_eq_left h1, dite_eq_left h2]
      exact p.step_bound ⟨i.val, hlt⟩
    · by_cases heq : i.val = k.val
      · have h1 : ¬ i.succ.val ≤ k.val := by simp [Fin.val_succ]; omega
        have h2 : i.castSucc.val ≤ k.val := by simp [Fin.val_castSucc]; omega
        rw [dite_eq_right h1, dite_eq_left h2]
        have hq0 : (⟨i.succ.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = 0 :=
          Fin.ext (by simp [Fin.val_succ]; omega)
        have hp_last : (⟨i.castSucc.val, by omega⟩ : Fin (k.val + 1)) = Fin.last k.val :=
          Fin.ext (by simp [Fin.val_castSucc, Fin.val_last]; omega)
        rw [hq0, hp_last, q.start]
        norm_num
      · have h1 : ¬ i.succ.val ≤ k.val := by simp [Fin.val_succ]; omega
        have h2 : ¬ i.castSucc.val ≤ k.val := by simp [Fin.val_castSucc]; omega
        rw [dite_eq_right h1, dite_eq_right h2]
        let m : Fin (n - k.val - 1) := ⟨i.val - k.val - 1, by omega⟩
        have hm1 : (⟨i.succ.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = m.succ :=
          Fin.ext (by simp [m, Fin.val_succ]; omega)
        have hm2 : (⟨i.castSucc.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = m.castSucc :=
          Fin.ext (by simp [m, Fin.val_castSucc])
        rw [hm1, hm2]
        have halg : (p (Fin.last k.val) + 1 + q m.succ) - (p (Fin.last k.val) + 1 + q m.castSucc) =
            q m.succ - q m.castSucc := by ring
        rw [halg]
        exact q.step_bound m

lemma glueCut_val_le {n : ℕ} (k : Fin n) (p : Path k.val) (q : Path (n - k.val - 1))
    {i : Fin (n + 1)} (hi : i.val ≤ k.val) :
    glueCut k p q i = p ⟨i.val, by omega⟩ := by
  change (if h : i.val ≤ k.val then p ⟨i.val, by omega⟩
    else p (Fin.last k.val) + 1 + q ⟨i.val - k.val - 1, by omega⟩) = _
  rw [dite_eq_left hi]

lemma glueCut_val_gt {n : ℕ} (k : Fin n) (p : Path k.val) (q : Path (n - k.val - 1))
    {i : Fin (n + 1)} (hi : k.val < i.val) :
    glueCut k p q i = p (Fin.last k.val) + 1 + q ⟨i.val - k.val - 1, by omega⟩ := by
  change (if h : i.val ≤ k.val then p ⟨i.val, by omega⟩
    else p (Fin.last k.val) + 1 + q ⟨i.val - k.val - 1, by omega⟩) = _
  rw [dite_eq_right (by omega)]

lemma glueCut_at_k {n : ℕ} (k : Fin n) (p : Path k.val) (q : Path (n - k.val - 1)) :
    glueCut k p q k.castSucc = p (Fin.last k.val) := by
  rw [glueCut_val_le k p q (by simp [Fin.val_castSucc])]
  congr 1

lemma glueCut_at_succ_k {n : ℕ} (k : Fin n) (p : Path k.val) (q : Path (n - k.val - 1)) :
    glueCut k p q k.succ = p (Fin.last k.val) + 1 := by
  rw [glueCut_val_gt k p q (by simp [Fin.val_succ])]
  have h0 : (⟨k.succ.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = 0 :=
    Fin.ext (by simp [Fin.val_succ])
  rw [h0, q.start, add_zero]

lemma mem_cuts_glueCut {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (hp : EndsAtMax p) (hq : NonnegPath q) :
    k ∈ cuts (glueCut k p q) := by
  rw [mem_cuts_iff]
  refine ⟨fun i hi => ?_, fun j hj => ?_⟩
  · have hi' : i.val ≤ k.val := hi
    rw [glueCut_at_k, glueCut_val_le k p q hi']
    exact hp ⟨i.val, by omega⟩
  · have hj' : k.val < j.val := hj
    rw [glueCut_at_k, glueCut_val_gt k p q hj']
    have hqnn := hq ⟨j.val - k.val - 1, by omega⟩
    omega

lemma take_glueCut {n : ℕ} (k : Fin n) (p : Path k.val) (q : Path (n - k.val - 1)) :
    (glueCut k p q).take (le_of_lt k.isLt) = p := by
  apply Path.ext
  funext i
  change glueCut k p q ⟨i.val, by omega⟩ = p i
  rw [glueCut_val_le k p q (by dsimp; have := Nat.lt_succ_iff.mp i.isLt; omega)]

lemma fwdHalf_glueCut {n : ℕ} (k : Fin n) (p : Path k.val) (q : Path (n - k.val - 1)) :
    fwdHalf (glueCut k p q) k = q := by
  apply Path.ext
  funext j
  change glueCut k p q ⟨k.val + 1 + j.val, by omega⟩ - glueCut k p q k.succ = q j
  rw [glueCut_val_gt k p q (by dsimp; omega), glueCut_at_succ_k]
  have hidx : (⟨k.val + 1 + j.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = j :=
    Fin.ext (by dsimp; omega)
  rw [hidx]
  ring

lemma glueCut_take_fwdHalf {n : ℕ} {s : Path n} {k : Fin n} (hk : k ∈ cuts s) :
    glueCut k (s.take (le_of_lt k.isLt)) (fwdHalf s k) = s := by
  have hstep : s.step k = .right := step_eq_right_of_isRightCut (mem_cuts_iff.mp hk)
  have hsk1 : s k.succ = s k.castSucc + 1 := by
    have := s.val_succ k
    rw [hstep] at this
    exact this
  apply Path.ext
  funext i
  by_cases hi : i.val ≤ k.val
  · rw [glueCut_val_le k _ _ hi]
    rfl
  · rw [glueCut_val_gt k _ _ (by omega)]
    change s ⟨(Fin.last k.val).val, by omega⟩ + 1 +
      (s ⟨k.val + 1 + (i.val - k.val - 1), by omega⟩ - s k.succ) = s i
    have h1 : (⟨(Fin.last k.val).val, by omega⟩ : Fin (n + 1)) = k.castSucc :=
      Fin.ext (by simp [Fin.val_last, Fin.val_castSucc])
    have h2 : (⟨k.val + 1 + (i.val - k.val - 1), by omega⟩ : Fin (n + 1)) = i :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2, hsk1]
    ring

/-- Exact bijection splitting paths with a right cut at `k` into prefix `EndsAtMax`
and suffix `NonnegPath`. -/
def cutSplitEquiv {n : ℕ} (k : Fin n) :
    { s : Path n // k ∈ cuts s } ≃
      { p : Path k.val // EndsAtMax p } × { q : Path (n - k.val - 1) // NonnegPath q } where
  toFun s :=
    (⟨s.1.take (le_of_lt k.isLt), fun i => by
        have hc := mem_cuts_iff.mp s.2
        change s.1 ⟨i.val, by omega⟩ ≤ s.1 ⟨(Fin.last k.val).val, by omega⟩
        have hlast : (⟨(Fin.last k.val).val, by omega⟩ : Fin (n + 1)) = k.castSucc :=
          Fin.ext (by simp [Fin.val_last, Fin.val_castSucc])
        rw [hlast]
        exact hc.1 ⟨i.val, by omega⟩ (by
          change i.val ≤ k.val
          exact Nat.lt_succ_iff.mp i.isLt)⟩,
     ⟨fwdHalf s.1 k, fun j => by
        have hc := mem_cuts_iff.mp s.2
        have hstep := step_eq_right_of_isRightCut hc
        have hsk1 : s.1 k.succ = s.1 k.castSucc + 1 := by
          have := s.1.val_succ k
          rw [hstep] at this
          exact this
        have hgt := hc.2 ⟨k.val + 1 + j.val, by omega⟩ (by
          change k.val < k.val + 1 + j.val; omega)
        change 0 ≤ s.1 ⟨k.val + 1 + j.val, by omega⟩ - s.1 k.succ
        omega⟩)
  invFun pq := ⟨glueCut k pq.1.1 pq.2.1, mem_cuts_glueCut k pq.1.2 pq.2.2⟩
  left_inv s := Subtype.ext (glueCut_take_fwdHalf s.2)
  right_inv pq := Prod.ext (Subtype.ext (take_glueCut k pq.1.1 pq.2.1))
    (Subtype.ext (fwdHalf_glueCut k pq.1.1 pq.2.1))

lemma walkProb_glueCut (p_param eps : ℝ) {n : ℕ} (k : Fin n)
    (p : Path k.val) (q : Path (n - k.val - 1)) :
    (glueCut k p q).walkProb p_param eps =
      p.walkProb p_param eps * ((1 - eps) * p_param) * q.walkProb p_param eps := by
  rw [walkProb_split_at p_param eps (glueCut k p q) k, fwdHalf_glueCut]
  have hstep_k : (glueCut k p q).step k = .right := by
    unfold Path.step
    rw [glueCut_at_succ_k, glueCut_at_k]
    have : p (Fin.last k.val) + 1 - p (Fin.last k.val) = 1 := by ring
    rw [this]; rfl
  have hrev_prob : (revHalf (glueCut k p q) k).walkProb p_param eps = p.walkProb p_param eps := by
    unfold Path.walkProb
    refine Finset.prod_bij (fun i _ => (⟨k.val - 1 - i.val, by omega⟩ : Fin k.val))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega))
      (fun j _ => ⟨⟨k.val - 1 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
      (fun i _ => by
        rw [revHalf_step]
        congr 1
        have hlt : (⟨k.val - 1 - i.val, by omega⟩ : Fin n).val < k.val := by dsimp; omega
        have hstep_eq : (glueCut k p q).step ⟨k.val - 1 - i.val, by omega⟩ =
            ((glueCut k p q).take (le_of_lt k.isLt)).step ⟨k.val - 1 - i.val, by omega⟩ := rfl
        rw [hstep_eq, take_glueCut])
  rw [hrev_prob, hstep_k]
  rfl

/-- Suffix word `(w_{k+1}, ..., w_n)` indexed by `Fin (n - k - 1 + 1)`. -/
def wordSuffix {n : ℕ} (k : Fin n) (w : Fin n → Bool) : Fin (n - k.val - 1 + 1) → Bool :=
  fun j => w ⟨k.val + j.val, by omega⟩

lemma glueCut_range1_disjoint {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (hp : EndsAtMax p) (hq : NonnegPath q) :
    (glueCut k p q).range1 = p.range1 ∪ q.range0.image (fun z => p (Fin.last k.val) + 1 + z) ∧
    Disjoint p.range1 (q.range0.image (fun z => p (Fin.last k.val) + 1 + z)) := by
  refine ⟨?_, ?_⟩
  · ext z
    simp only [Path.range1, Path.range0, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.succ.val ≤ k.val
      · left
        rw [glueCut_val_le k p q hi]
        exact ⟨⟨i.val, by simp [Fin.val_succ] at hi; omega⟩, rfl⟩
      · right
        rw [glueCut_val_gt k p q (by omega)]
        exact ⟨q ⟨i.succ.val - k.val - 1, by omega⟩, ⟨⟨i.succ.val - k.val - 1, by omega⟩, rfl⟩, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        rw [glueCut_val_le k p q (by simp)]
        rfl
      · refine ⟨⟨k.val + j.val, by omega⟩, ?_⟩
        rw [glueCut_val_gt k p q (by simp)]
        have hidx : (⟨(⟨k.val + j.val, by omega⟩ : Fin n).succ.val - k.val - 1, by omega⟩ :
            Fin (n - k.val - 1 + 1)) = j := Fin.ext (by simp; omega)
        rw [hidx]
  · rw [Finset.disjoint_left]
    intro z hzp hzq
    rcases Finset.mem_image.mp hzp with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hzq with ⟨y, hy, hyeq⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have h1 := hp i.succ
    have h2 := hq j
    omega

lemma glueCut_range0_disjoint {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (hp : EndsAtMax p) (hq : NonnegPath q) :
    (glueCut k p q).range0 = p.range0 ∪ q.range0.image (fun z => p (Fin.last k.val) + 1 + z) ∧
    Disjoint p.range0 (q.range0.image (fun z => p (Fin.last k.val) + 1 + z)) := by
  refine ⟨?_, ?_⟩
  · ext z
    simp only [Path.range0, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i.val ≤ k.val
      · left
        rw [glueCut_val_le k p q hi]
        exact ⟨⟨i.val, by omega⟩, rfl⟩
      · right
        rw [glueCut_val_gt k p q (by omega)]
        exact ⟨q ⟨i.val - k.val - 1, by omega⟩, ⟨⟨i.val - k.val - 1, by omega⟩, rfl⟩, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩)
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        rw [glueCut_val_le k p q (by dsimp; have := Nat.lt_succ_iff.mp i.isLt; omega)]
      · refine ⟨⟨k.val + 1 + j.val, by omega⟩, ?_⟩
        rw [glueCut_val_gt k p q (by dsimp; omega)]
        have hidx : (⟨k.val + 1 + j.val - k.val - 1, by omega⟩ :
            Fin (n - k.val - 1 + 1)) = j := Fin.ext (by dsimp; omega)
        rw [hidx]
  · rw [Finset.disjoint_left]
    intro z hzp hzq
    rcases Finset.mem_image.mp hzp with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hzq with ⟨y, hy, hyeq⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have h1 := hp i
    have h2 := hq j
    omega

lemma glueCut_R_eq {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (hp : EndsAtMax p) (hq : NonnegPath q) :
    (glueCut k p q).R = p.R + q.R0 := by
  obtain ⟨hu, hd⟩ := glueCut_range1_disjoint k hp hq
  unfold Path.R Path.R0
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective]
  intro a b hab; dsimp at hab; omega

lemma glueCut_R0_eq {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (hp : EndsAtMax p) (hq : NonnegPath q) :
    (glueCut k p q).R0 = p.R0 + q.R0 := by
  obtain ⟨hu, hd⟩ := glueCut_range0_disjoint k hp hq
  unfold Path.R0
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective]
  intro a b hab; dsimp at hab; omega

lemma glueCut_compatible_iff {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (hp : EndsAtMax p) (hq : NonnegPath q) (w : Fin n → Bool) :
    Compatible (glueCut k p q) w ↔
      Compatible p (wordPrefix (le_of_lt k.isLt) w) ∧ CompatibleFull q (wordSuffix k w) := by
  constructor
  · intro hc
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have := hc ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by
        rw [glueCut_val_le k p q (by simp),
            glueCut_val_le k p q (by simp)]
        exact hij)
      exact this
    · have := hc ⟨k.val + i.val, by omega⟩ ⟨k.val + j.val, by omega⟩ (by
        rw [glueCut_val_gt k p q (by simp),
            glueCut_val_gt k p q (by simp)]
        have hi : (⟨(⟨k.val + i.val, by omega⟩ : Fin n).succ.val - k.val - 1, by omega⟩ :
            Fin (n - k.val - 1 + 1)) = i := Fin.ext (by simp; omega)
        have hj : (⟨(⟨k.val + j.val, by omega⟩ : Fin n).succ.val - k.val - 1, by omega⟩ :
            Fin (n - k.val - 1 + 1)) = j := Fin.ext (by simp; omega)
        rw [hi, hj, hij])
      exact this
  · rintro ⟨hcp, hcq⟩ i j hij
    by_cases hi : i.succ.val ≤ k.val <;> by_cases hj : j.succ.val ≤ k.val
    · rw [glueCut_val_le k p q hi, glueCut_val_le k p q hj] at hij
      have h1 := hcp ⟨i.val, by simp [Fin.val_succ] at hi; omega⟩
        ⟨j.val, by simp [Fin.val_succ] at hj; omega⟩ hij
      exact h1
    · rw [glueCut_val_le k p q hi, glueCut_val_gt k p q (by omega)] at hij
      have h1 := hp ⟨i.succ.val, by omega⟩
      have h2 := hq ⟨j.succ.val - k.val - 1, by omega⟩
      omega
    · rw [glueCut_val_gt k p q (by omega), glueCut_val_le k p q hj] at hij
      have h1 := hp ⟨j.succ.val, by omega⟩
      have h2 := hq ⟨i.succ.val - k.val - 1, by omega⟩
      omega
    · rw [glueCut_val_gt k p q (by omega), glueCut_val_gt k p q (by omega)] at hij
      have hqeq : q ⟨i.succ.val - k.val - 1, by omega⟩ = q ⟨j.succ.val - k.val - 1, by omega⟩ := by
        omega
      have h1 := hcq ⟨i.succ.val - k.val - 1, by omega⟩ ⟨j.succ.val - k.val - 1, by omega⟩ hqeq
      have hi_gt : k.val < i.val + 1 := by simp [Fin.val_succ] at hi; omega
      have hj_gt : k.val < j.val + 1 := by simp [Fin.val_succ] at hj; omega
      have hi_idx : (⟨k.val + (i.succ.val - k.val - 1), by omega⟩ : Fin n) = i :=
        Fin.ext (by simp [Fin.val_succ]; omega)
      have hj_idx : (⟨k.val + (j.succ.val - k.val - 1), by omega⟩ : Fin n) = j :=
        Fin.ext (by simp [Fin.val_succ]; omega)
      unfold wordSuffix at h1
      dsimp only at h1
      rw [hi_idx, hj_idx] at h1
      exact h1

lemma glueCut_compatible0_iff {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (hp : EndsAtMax p) (hq : NonnegPath q) (b : Bool) (w : Fin n → Bool) :
    Compatible0 (glueCut k p q) b w ↔
      Compatible0 p b (wordPrefix (le_of_lt k.isLt) w) ∧ CompatibleFull q (wordSuffix k w) := by
  have hext_le : ∀ (i : Fin (n + 1)) (hi : i.val ≤ k.val),
      extendWord0 b w i = extendWord0 b (wordPrefix (le_of_lt k.isLt) w) ⟨i.val, by omega⟩ := by
    intro i hi
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rfl
    · have hsucc : (⟨i'.succ.val, by omega⟩ : Fin (k.val + 1)) =
          (⟨i'.val, by simp [Fin.val_succ] at hi; omega⟩ : Fin k.val).succ :=
        Fin.ext (by simp [Fin.val_succ])
      rw [hsucc]
      rfl
  have hext_gt : ∀ (i : Fin (n + 1)) (hi : k.val < i.val),
      extendWord0 b w i = wordSuffix k w ⟨i.val - k.val - 1, by omega⟩ := by
    intro i hi
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · simp at hi
    · simp only [extendWord0, Fin.cases_succ, wordSuffix]
      congr 1
      have hi' : k.val < i'.val + 1 := by simp [Fin.val_succ] at hi; omega
      exact Fin.ext (by simp [Fin.val_succ]; omega)
  constructor
  · intro hc
    refine ⟨fun i j hij => ?_, fun i j hij => ?_⟩
    · have hi : (⟨i.val, by omega⟩ : Fin (n + 1)).val ≤ k.val := by
        dsimp; exact Nat.lt_succ_iff.mp i.isLt
      have hj : (⟨j.val, by omega⟩ : Fin (n + 1)).val ≤ k.val := by
        dsimp; exact Nat.lt_succ_iff.mp j.isLt
      have h := hc ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ (by
        rw [glueCut_val_le k p q hi, glueCut_val_le k p q hj]
        exact hij)
      rw [hext_le _ hi, hext_le _ hj] at h
      exact h
    · have hi : k.val < (⟨k.val + 1 + i.val, by omega⟩ : Fin (n + 1)).val := by dsimp; omega
      have hj : k.val < (⟨k.val + 1 + j.val, by omega⟩ : Fin (n + 1)).val := by dsimp; omega
      have h := hc ⟨k.val + 1 + i.val, by omega⟩ ⟨k.val + 1 + j.val, by omega⟩ (by
        rw [glueCut_val_gt k p q hi, glueCut_val_gt k p q hj]
        have hi' : (⟨k.val + 1 + i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = i :=
          Fin.ext (by dsimp; omega)
        have hj' : (⟨k.val + 1 + j.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hi', hj', hij])
      rw [hext_gt _ hi, hext_gt _ hj] at h
      have hi' : (⟨k.val + 1 + i.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = i :=
        Fin.ext (by dsimp; omega)
      have hj' : (⟨k.val + 1 + j.val - k.val - 1, by omega⟩ : Fin (n - k.val - 1 + 1)) = j :=
        Fin.ext (by dsimp; omega)
      rw [hi', hj'] at h
      exact h
  · rintro ⟨hcp, hcq⟩ i j hij
    by_cases hi : i.val ≤ k.val <;> by_cases hj : j.val ≤ k.val
    · rw [glueCut_val_le k p q hi, glueCut_val_le k p q hj] at hij
      rw [hext_le i hi, hext_le j hj]
      exact hcp ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    · rw [glueCut_val_le k p q hi, glueCut_val_gt k p q (by omega)] at hij
      have h1 := hp ⟨i.val, by omega⟩
      have h2 := hq ⟨j.val - k.val - 1, by omega⟩
      omega
    · rw [glueCut_val_gt k p q (by omega), glueCut_val_le k p q hj] at hij
      have h1 := hp ⟨j.val, by omega⟩
      have h2 := hq ⟨i.val - k.val - 1, by omega⟩
      omega
    · rw [glueCut_val_gt k p q (by omega), glueCut_val_gt k p q (by omega)] at hij
      rw [hext_gt i (by omega), hext_gt j (by omega)]
      exact hcq ⟨i.val - k.val - 1, by omega⟩ ⟨j.val - k.val - 1, by omega⟩ (by omega)

lemma W_glueCut (p_param eps : ℝ) {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (hp : EndsAtMax p) (hq : NonnegPath q) (w : Fin n → Bool) :
    W p_param eps w (glueCut k p q) =
      W p_param eps (wordPrefix (le_of_lt k.isLt) w) p *
        (((1 - eps) * p_param) * WFull p_param eps (wordSuffix k w) q) := by
  unfold W WFull
  rw [walkProb_glueCut, glueCut_R_eq k hp hq, pow_add]
  by_cases hcp : Compatible p (wordPrefix (le_of_lt k.isLt) w) <;>
    by_cases hcq : CompatibleFull q (wordSuffix k w)
  · rw [ite_eq_left ((glueCut_compatible_iff k hp hq w).mpr ⟨hcp, hcq⟩), ite_eq_left hcp, ite_eq_left hcq]; ring
  · rw [ite_eq_right (by rw [glueCut_compatible_iff k hp hq w]; simp [hcq]), ite_eq_left hcp, ite_eq_right hcq]; ring
  · rw [ite_eq_right (by rw [glueCut_compatible_iff k hp hq w]; simp [hcp]), ite_eq_right hcp]; ring
  · rw [ite_eq_right (by rw [glueCut_compatible_iff k hp hq w]; simp [hcp]), ite_eq_right hcp]; ring

lemma W0_glueCut (p_param eps : ℝ) {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (hp : EndsAtMax p) (hq : NonnegPath q) (b : Bool) (w : Fin n → Bool) :
    W0 p_param eps w b (glueCut k p q) =
      W0 p_param eps (wordPrefix (le_of_lt k.isLt) w) b p *
        (((1 - eps) * p_param) * WFull p_param eps (wordSuffix k w) q) := by
  unfold W0 WFull
  rw [walkProb_glueCut, glueCut_R0_eq k hp hq, pow_add]
  by_cases hcp : Compatible0 p b (wordPrefix (le_of_lt k.isLt) w) <;>
    by_cases hcq : CompatibleFull q (wordSuffix k w)
  · rw [ite_eq_left ((glueCut_compatible0_iff k hp hq b w).mpr ⟨hcp, hcq⟩), ite_eq_left hcp, ite_eq_left hcq]; ring
  · rw [ite_eq_right (by rw [glueCut_compatible0_iff k hp hq b w]; simp [hcq]), ite_eq_left hcp, ite_eq_right hcq]; ring
  · rw [ite_eq_right (by rw [glueCut_compatible0_iff k hp hq b w]; simp [hcp]), ite_eq_right hcp]; ring
  · rw [ite_eq_right (by rw [glueCut_compatible0_iff k hp hq b w]; simp [hcp]), ite_eq_right hcp]; ring

/-- Earlier cut localization (`RESULT.md` line 157): on the event of a right cut at `k`,
a time `j < k` is a right cut of the full path iff it is a right cut of the prefix through `k`. -/
lemma mem_cuts_glueCut_lt_iff {n : ℕ} (k : Fin n) {p : Path k.val} {q : Path (n - k.val - 1)}
    (_hp : EndsAtMax p) (hq : NonnegPath q) {j : Fin n} (hjk : j.val < k.val) :
    j ∈ cuts (glueCut k p q) ↔ (⟨j.val, hjk⟩ : Fin k.val) ∈ cuts p := by
  rw [mem_cuts_iff, mem_cuts_iff]
  have hgj : glueCut k p q j.castSucc = p (⟨j.val, hjk⟩ : Fin k.val).castSucc := by
    rw [glueCut_val_le k p q (by simp [Fin.val_castSucc]; omega)]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun t ht => ?_⟩
    · have hi' : (⟨i.val, by omega⟩ : Fin (n + 1)) ≤ j.castSucc := by
        change i.val ≤ j.val; exact hi
      have := h1 ⟨i.val, by omega⟩ hi'
      rw [hgj, glueCut_val_le k p q (by dsimp; have := Nat.lt_succ_iff.mp i.isLt; omega)] at this
      exact this
    · have ht' : j.castSucc < (⟨t.val, by omega⟩ : Fin (n + 1)) := by
        change j.val < t.val; exact ht
      have := h2 ⟨t.val, by omega⟩ ht'
      rw [hgj, glueCut_val_le k p q (by dsimp; have := Nat.lt_succ_iff.mp t.isLt; omega)] at this
      exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, fun t ht => ?_⟩
    · have hi_k : i.val ≤ k.val := by
        have : i.val ≤ j.val := hi; omega
      rw [hgj, glueCut_val_le k p q hi_k]
      exact h1 ⟨i.val, by omega⟩ (by change i.val ≤ j.val; exact hi)
    · rw [hgj]
      by_cases htk : t.val ≤ k.val
      · rw [glueCut_val_le k p q htk]
        exact h2 ⟨t.val, by omega⟩ (by change j.val < t.val; exact ht)
      · rw [glueCut_val_gt k p q (by omega)]
        have hlt_k : p (⟨j.val, hjk⟩ : Fin k.val).castSucc < p (Fin.last k.val) :=
          h2 (Fin.last k.val) (by change j.val < k.val; exact hjk)
        have hqnn := hq ⟨t.val - k.val - 1, by omega⟩
        omega

/-! ## 2. First-Cut Monotonicity and Cylinder Comparison -/

/-- `k` is the first right cut of `s` inside `A`, i.e., `k = min(C_n(s) ∩ A)`. -/
def IsFirstCutIn {n : ℕ} (A : Finset (Fin n)) (s : Path n) (k : Fin n) : Prop :=
  k ∈ A ∧ k ∈ cuts s ∧ ∀ j ∈ A, j < k → j ∉ cuts s

instance {n : ℕ} (A : Finset (Fin n)) (s : Path n) (k : Fin n) : Decidable (IsFirstCutIn A s k) := by
  unfold IsFirstCutIn; infer_instance

/-- Prefix condition corresponding to `IsFirstCutIn A s k` on `{k ∈ cuts s}`. -/
def NoEarlierCutInPrefix {n : ℕ} (A : Finset (Fin n)) (k : Fin n) (p : Path k.val) : Prop :=
  ∀ j ∈ A, ∀ hjk : j.val < k.val, (⟨j.val, hjk⟩ : Fin k.val) ∉ cuts p

instance {n : ℕ} (A : Finset (Fin n)) (k : Fin n) (p : Path k.val) :
    Decidable (NoEarlierCutInPrefix A k p) := by
  unfold NoEarlierCutInPrefix; infer_instance

lemma isFirstCutIn_glueCut_iff {n : ℕ} (A : Finset (Fin n)) {k : Fin n} (hkA : k ∈ A)
    {p : Path k.val} {q : Path (n - k.val - 1)} (hp : EndsAtMax p) (hq : NonnegPath q) :
    IsFirstCutIn A (glueCut k p q) k ↔ NoEarlierCutInPrefix A k p := by
  unfold IsFirstCutIn NoEarlierCutInPrefix
  refine ⟨fun ⟨_, _, hall⟩ j hjA hjk hcut => ?_, fun hall => ⟨hkA, mem_cuts_glueCut k hp hq, ?_⟩⟩
  · exact hall j hjA hjk ((mem_cuts_glueCut_lt_iff k hp hq hjk).mpr hcut)
  · intro j hjA hjk hcut
    exact hall j hjA hjk ((mem_cuts_glueCut_lt_iff k hp hq hjk).mp hcut)

noncomputable section

/-- Conditional probability `P(k ∈ C_n(S) | Y_{1:n} = w)`. -/
def cutProb (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (k : Fin n) : ℝ :=
  (∑ s : Path n with k ∈ cuts s, W p eps w s) / cylinderProb p eps w

/-- Conditional probability `P(Y_0 = b, k = min(C_n(S) ∩ A) | Y_{1:n} = w)`. -/
def firstCutProb0 (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) (k : Fin n)
    (b : Bool) : ℝ :=
  (∑ s : Path n with IsFirstCutIn A s k, W0 p eps w b s) / cylinderProb p eps w

/-- Conditional probability `P(Y_0 = b, C_n(S) ∩ A = ∅ | Y_{1:n} = w)`. -/
def noCutProb0 (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) (b : Bool) : ℝ :=
  (∑ s : Path n with cuts s ∩ A = ∅, W0 p eps w b s) / cylinderProb p eps w

/-- Prefix cut factor `∑_{p : EndsAtMax} W_{w_pre}(p)`. -/
def preCutMass (p_param eps : ℝ) {k : ℕ} (wPre : Fin k → Bool) : ℝ :=
  ∑ x : { p : Path k // EndsAtMax p }, W p_param eps wPre x.1

/-- Prefix first-cut factor `∑_{p : EndsAtMax, NoEarlierCut} W0_{w_pre}(b, p)`. -/
def preFirstCutMass0 (p_param eps : ℝ) {n : ℕ} (A : Finset (Fin n)) (k : Fin n)
    (wPre : Fin k.val → Bool) (b : Bool) : ℝ :=
  ∑ x : { p : Path k.val // EndsAtMax p } with NoEarlierCutInPrefix A k x.1,
    W0 p_param eps wPre b x.1

/-- Suffix cut factor `(1 - ε)p * ∑_{q : NonnegPath} WFull_{w_suf}(q)`. -/
def sufCutMass (p_param eps : ℝ) {m : ℕ} (wSuf : Fin (m + 1) → Bool) : ℝ :=
  ((1 - eps) * p_param) * ∑ y : { q : Path m // NonnegPath q }, WFull p_param eps wSuf y.1

lemma preCutMass_pos {p_param eps : ℝ} (hp0 : 0 < p_param) (hp1 : p_param ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) {k : ℕ} (wPre : Fin k → Bool) :
    0 < preCutMass p_param eps wPre := by
  unfold preCutMass
  let ar : { p : Path k // EndsAtMax p } := ⟨Path.allRight k, allRight_endsAtMax k⟩
  have har_pos : 0 < W p_param eps wPre ar.1 := by
    unfold W
    rw [ite_eq_left (Path.allRight_compatible wPre), Path.walkProb_allRight]
    have hq : 0 < (1 - eps) * p_param := by nlinarith
    positivity
  exact lt_of_lt_of_le har_pos (Finset.single_le_sum
    (fun x _ => W_nonneg (le_of_lt hp0) hp1 he0 (le_of_lt he1) wPre x.1)
    (Finset.mem_univ ar))

lemma sufCutMass_pos {p_param eps : ℝ} (hp0 : 0 < p_param) (hp1 : p_param ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) {m : ℕ} (wSuf : Fin (m + 1) → Bool) :
    0 < sufCutMass p_param eps wSuf := by
  unfold sufCutMass
  have hq : 0 < (1 - eps) * p_param := by nlinarith
  refine mul_pos hq ?_
  let ar : { q : Path m // NonnegPath q } := ⟨Path.allRight m, allRight_nonnegPath m⟩
  have har_pos : 0 < WFull p_param eps wSuf ar.1 := by
    unfold WFull
    rw [ite_eq_left (Path.allRight_compatibleFull wSuf), Path.walkProb_allRight]
    positivity
  exact lt_of_lt_of_le har_pos (Finset.single_le_sum
    (fun y _ => WFull_nonneg (le_of_lt hp0) hp1 he0 (le_of_lt he1) wSuf y.1)
    (Finset.mem_univ ar))

lemma preFirstCutMass0_nonneg {p_param eps : ℝ} (hp0 : 0 ≤ p_param) (hp1 : p_param ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps ≤ 1) {n : ℕ} (A : Finset (Fin n)) (k : Fin n)
    (wPre : Fin k.val → Bool) (b : Bool) :
    0 ≤ preFirstCutMass0 p_param eps A k wPre b :=
  Finset.sum_nonneg fun x _ => W0_nonneg hp0 hp1 he0 he1 wPre b x.1

lemma sum_cut_W_eq_prod (p_param eps : ℝ) {n : ℕ} (w : Fin n → Bool) (k : Fin n) :
    (∑ s : Path n with k ∈ cuts s, W p_param eps w s) =
      preCutMass p_param eps (wordPrefix (le_of_lt k.isLt) w) *
        sufCutMass p_param eps (wordSuffix k w) := by
  have hsub : (∑ s : Path n with k ∈ cuts s, W p_param eps w s) =
      ∑ s : { s : Path n // k ∈ cuts s }, W p_param eps w s.1 :=
    Finset.sum_subtype (Finset.univ.filter (fun s : Path n => k ∈ cuts s))
      (p := fun s : Path n => k ∈ cuts s)
      (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun s => W p_param eps w s)
  rw [hsub, Fintype.sum_equiv (cutSplitEquiv k) _
    (fun pq => W p_param eps w (glueCut k pq.1.1 pq.2.1))]
  · rw [Fintype.sum_prod_type]
    unfold preCutMass sufCutMass
    simp_rw [fun (x : { p : Path k.val // EndsAtMax p })
        (y : { q : Path (n - k.val - 1) // NonnegPath q }) =>
      W_glueCut p_param eps k x.2 y.2 w, ← Finset.mul_sum, ← Finset.sum_mul]
  · intro s
    dsimp only [cutSplitEquiv, Equiv.coe_fn_mk]
    rw [glueCut_take_fwdHalf s.2]

lemma sum_firstCut_W0_eq_prod (p_param eps : ℝ) {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n))
    {k : Fin n} (hkA : k ∈ A) (b : Bool) :
    (∑ s : Path n with IsFirstCutIn A s k, W0 p_param eps w b s) =
      preFirstCutMass0 p_param eps A k (wordPrefix (le_of_lt k.isLt) w) b *
        sufCutMass p_param eps (wordSuffix k w) := by
  have hsub1 : (∑ s : Path n with IsFirstCutIn A s k, W0 p_param eps w b s) =
      ∑ s : { s : Path n // k ∈ cuts s },
        if IsFirstCutIn A s.1 k then W0 p_param eps w b s.1 else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun s : Path n => k ∈ cuts s))
      (p := fun s : Path n => k ∈ cuts s)
      (fun _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun s => if IsFirstCutIn A s k then W0 p_param eps w b s else 0)]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_filter]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h.2.1, h⟩, fun h => h.2⟩
  rw [hsub1]
  rw [← Fintype.sum_equiv (cutSplitEquiv k).symm
    (fun pq => if NoEarlierCutInPrefix A k pq.1.1 then W0 p_param eps w b (glueCut k pq.1.1 pq.2.1)
               else 0)
    (fun s => if IsFirstCutIn A s.1 k then W0 p_param eps w b s.1 else 0)]
  · rw [Fintype.sum_prod_type]
    unfold preFirstCutMass0 sufCutMass
    have hrewrite :
        (∑ x : { p : Path k.val // EndsAtMax p },
          ∑ y : { q : Path (n - k.val - 1) // NonnegPath q },
            if NoEarlierCutInPrefix A k x.1 then W0 p_param eps w b (glueCut k x.1 y.1) else 0) =
        ∑ x : { p : Path k.val // EndsAtMax p } with NoEarlierCutInPrefix A k x.1,
          W0 p_param eps (wordPrefix (le_of_lt k.isLt) w) b x.1 *
            (((1 - eps) * p_param) *
              ∑ y : { q : Path (n - k.val - 1) // NonnegPath q },
                WFull p_param eps (wordSuffix k w) y.1) := by
      have hite : ∀ x : { p : Path k.val // EndsAtMax p },
          (∑ y : { q : Path (n - k.val - 1) // NonnegPath q },
            if NoEarlierCutInPrefix A k x.1 then W0 p_param eps w b (glueCut k x.1 y.1) else 0) =
          if NoEarlierCutInPrefix A k x.1 then
            W0 p_param eps (wordPrefix (le_of_lt k.isLt) w) b x.1 *
              (((1 - eps) * p_param) *
                ∑ y : { q : Path (n - k.val - 1) // NonnegPath q },
                  WFull p_param eps (wordSuffix k w) y.1)
          else 0 := by
        intro x
        by_cases hx : NoEarlierCutInPrefix A k x.1
        · rw [ite_eq_left hx]
          have hterm : ∀ y : { q : Path (n - k.val - 1) // NonnegPath q },
              (if NoEarlierCutInPrefix A k x.1 then W0 p_param eps w b (glueCut k x.1 y.1) else 0) =
                W0 p_param eps (wordPrefix (le_of_lt k.isLt) w) b x.1 *
                  (((1 - eps) * p_param) * WFull p_param eps (wordSuffix k w) y.1) := by
            intro y
            rw [ite_eq_left hx, W0_glueCut p_param eps k x.2 y.2 b w]
          simp_rw [hterm, ← Finset.mul_sum]
        · rw [ite_eq_right hx]
          exact Finset.sum_eq_zero fun y _ => ite_eq_right hx
      simp_rw [hite]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [hrewrite, ← Finset.sum_mul]
  · intro pq
    change (if NoEarlierCutInPrefix A k pq.1.1 then W0 p_param eps w b (glueCut k pq.1.1 pq.2.1)
            else 0) =
      if IsFirstCutIn A (glueCut k pq.1.1 pq.2.1) k then
        W0 p_param eps w b (glueCut k pq.1.1 pq.2.1)
      else 0
    exact if_congr (isFirstCutIn_glueCut_iff A hkA pq.1.2 pq.2.2).symm rfl rfl

/-- Exact prefix-cut factorization identity (`RESULT.md` line 164):
`μ(Y_0 = b, k = min(C_n ∩ A)) = (prefix_factor(w_{1:k}, A, k, b)) * μ(k ∈ C_n)`. -/
lemma firstCutProb0_factorization {p eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) {k : Fin n} (hkA : k ∈ A) (b : Bool) :
    firstCutProb0 p eps w A k b =
      (preFirstCutMass0 p eps A k (wordPrefix (le_of_lt k.isLt) w) b /
        preCutMass p eps (wordPrefix (le_of_lt k.isLt) w)) * cutProb p eps w k := by
  unfold firstCutProb0 cutProb
  rw [sum_firstCut_W0_eq_prod p eps w A hkA b, sum_cut_W_eq_prod p eps w k]
  have hpre : preCutMass p eps (wordPrefix (le_of_lt k.isLt) w) ≠ 0 :=
    ne_of_gt (preCutMass_pos hp0 hp1 he0 he1 _)
  field_simp [hpre]

/-- First-cut monotonicity (`RESULT.md` line 160):
`μ(Y_0 = b, k = min(C_n ∩ A)) ≥ ν(Y_0 = b, k = min(C_n ∩ A))`. -/
lemma firstCutProb0_mono {p eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n m : ℕ} {w w' : Fin n → Bool}
    (hagree : ∀ i : Fin n, i.val < m → w i = w' i)
    (A : Finset (Fin n)) {k : Fin n} (hkA : k ∈ A) (hkm : k.val < m)
    (hcut : cutProb p eps w' k ≤ cutProb p eps w k) (b : Bool) :
    firstCutProb0 p eps w' A k b ≤ firstCutProb0 p eps w A k b := by
  rw [firstCutProb0_factorization hp0 hp1 he0 he1 w A hkA b,
      firstCutProb0_factorization hp0 hp1 he0 he1 w' A hkA b]
  have hpre_eq : wordPrefix (le_of_lt k.isLt) w = wordPrefix (le_of_lt k.isLt) w' := by
    funext i
    exact hagree ⟨i.val, by omega⟩ (by dsimp; omega)
  rw [hpre_eq]
  have hfac_nn : 0 ≤ preFirstCutMass0 p eps A k (wordPrefix (le_of_lt k.isLt) w') b /
      preCutMass p eps (wordPrefix (le_of_lt k.isLt) w') :=
    div_nonneg (preFirstCutMass0_nonneg (le_of_lt hp0) hp1 he0 (le_of_lt he1) A k _ b)
      (le_of_lt (preCutMass_pos hp0 hp1 he0 he1 _))
  exact mul_le_mul_of_nonneg_left hcut hfac_nn

/-- Disjoint partition of `Path n` by `min(C_n(s) ∩ A)` vs `C_n(s) ∩ A = ∅`. -/
lemma sum_firstCutProb0_add_noCutProb0 (p eps : ℝ) {n : ℕ} (w : Fin n → Bool)
    (A : Finset (Fin n)) (b : Bool) :
    (∑ k ∈ A, firstCutProb0 p eps w A k b) + noCutProb0 p eps w A b =
      cylinderProb0 p eps w b / cylinderProb p eps w := by
  unfold firstCutProb0 noCutProb0
  rw [← Finset.sum_div, ← add_div, cylinderProb0_eq_sum_W0]
  congr 1
  have hpart : (Finset.univ : Finset (Path n)) =
      (A.biUnion (fun k => Finset.univ.filter (fun s : Path n => IsFirstCutIn A s k))) ∪
      Finset.univ.filter (fun s : Path n => cuts s ∩ A = ∅) := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
      true_and, true_iff]
    by_cases hempty : (cuts s ∩ A).Nonempty
    · left
      let k0 := (cuts s ∩ A).min' hempty
      have hk0_mem : k0 ∈ cuts s ∩ A := Finset.min'_mem _ hempty
      rcases Finset.mem_inter.mp hk0_mem with ⟨hk0_cut, hk0_A⟩
      refine ⟨k0, hk0_A, hk0_A, hk0_cut, fun j hjA hjk hjcut => ?_⟩
      have hle : k0 ≤ j := Finset.min'_le _ j (Finset.mem_inter.mpr ⟨hjcut, hjA⟩)
      exact not_lt_of_ge hle hjk
    · right
      exact Finset.not_nonempty_iff_eq_empty.mp hempty
  have hdisj_bi : Set.PairwiseDisjoint (A : Set (Fin n))
      (fun k => Finset.univ.filter (fun s : Path n => IsFirstCutIn A s k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    have h1 := (Finset.mem_filter.mp hs₁).2
    have h2 := (Finset.mem_filter.mp hs₂).2
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact h2.2.2 k₁ h1.1 hlt h1.2.1
    · exact hne rfl
    · exact h1.2.2 k₂ h2.1 hgt h2.2.1
  have hdisj_empty : Disjoint
      (A.biUnion (fun k => Finset.univ.filter (fun s : Path n => IsFirstCutIn A s k)))
      (Finset.univ.filter (fun s : Path n => cuts s ∩ A = ∅)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_biUnion.mp hs1 with ⟨k, _, hsk⟩
    have hfc := (Finset.mem_filter.mp hsk).2
    have hemp := (Finset.mem_filter.mp hs2).2
    have hmem : k ∈ cuts s ∩ A := Finset.mem_inter.mpr ⟨hfc.2.1, hfc.1⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty k hmem
  conv_rhs => rw [hpart, Finset.sum_union hdisj_empty, Finset.sum_biUnion hdisj_bi]

lemma noCutProb0_true_add_false (p eps : ℝ) {n : ℕ} (w : Fin n → Bool) (A : Finset (Fin n)) :
    noCutProb0 p eps w A true + noCutProb0 p eps w A false = missingCutsProb p eps w A := by
  unfold noCutProb0 missingCutsProb
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun s _ => W0_true_add_false p eps w s

/-- Cylinder comparison sandwich (`RESULT.md` line 166):
`b_μ ≤ b_ν` and `|g_n(w) - g_n(w')| ≤ b_ν` whenever `∀ k ∈ A, k < m ∧ μ(k ∈ C_n) ≥ ν(k ∈ C_n)`. -/
lemma cylinder_comparison_sandwich {p eps : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n m : ℕ} {w w' : Fin n → Bool}
    (hagree : ∀ i : Fin n, i.val < m → w i = w' i)
    (A : Finset (Fin n))
    (hAm : ∀ k ∈ A, k.val < m)
    (hdom : ∀ k ∈ A, cutProb p eps w' k ≤ cutProb p eps w k) :
    missingCutsProb p eps w A ≤ missingCutsProb p eps w' A ∧
    |g_n p eps w - g_n p eps w'| ≤ missingCutsProb p eps w' A := by
  have hZ_pos : 0 < cylinderProb p eps w := cylinderProb_pos hp0 hp1 he0 he1 w
  have hZ'_pos : 0 < cylinderProb p eps w' := cylinderProb_pos hp0 hp1 he0 he1 w'
  set c1μ := ∑ k ∈ A, firstCutProb0 p eps w A k true
  set c0μ := ∑ k ∈ A, firstCutProb0 p eps w A k false
  set n1μ := noCutProb0 p eps w A true
  set n0μ := noCutProb0 p eps w A false
  set bμ := missingCutsProb p eps w A
  set c1ν := ∑ k ∈ A, firstCutProb0 p eps w' A k true
  set c0ν := ∑ k ∈ A, firstCutProb0 p eps w' A k false
  set n1ν := noCutProb0 p eps w' A true
  set n0ν := noCutProb0 p eps w' A false
  set bν := missingCutsProb p eps w' A
  have hc1 : c1ν ≤ c1μ :=
    Finset.sum_le_sum fun k hk =>
      firstCutProb0_mono hp0 hp1 he0 he1 hagree A hk (hAm k hk) (hdom k hk) true
  have hc0 : c0ν ≤ c0μ :=
    Finset.sum_le_sum fun k hk =>
      firstCutProb0_mono hp0 hp1 he0 he1 hagree A hk (hAm k hk) (hdom k hk) false
  have hgμ : c1μ + n1μ = g_n p eps w := sum_firstCutProb0_add_noCutProb0 p eps w A true
  have hgν : c1ν + n1ν = g_n p eps w' := sum_firstCutProb0_add_noCutProb0 p eps w' A true
  have htotμ : c1μ + c0μ + bμ = 1 := by
    have ht := sum_firstCutProb0_add_noCutProb0 p eps w A true
    have hf := sum_firstCutProb0_add_noCutProb0 p eps w A false
    have hnb := noCutProb0_true_add_false p eps w A
    have hsum1 : cylinderProb0 p eps w true / cylinderProb p eps w +
        cylinderProb0 p eps w false / cylinderProb p eps w = 1 := by
      rw [← add_div, cylinderProb0_true_add_false, div_self (ne_of_gt hZ_pos)]
    linarith
  have htotν : c1ν + c0ν + bν = 1 := by
    have ht := sum_firstCutProb0_add_noCutProb0 p eps w' A true
    have hf := sum_firstCutProb0_add_noCutProb0 p eps w' A false
    have hnb := noCutProb0_true_add_false p eps w' A
    have hsum1 : cylinderProb0 p eps w' true / cylinderProb p eps w' +
        cylinderProb0 p eps w' false / cylinderProb p eps w' = 1 := by
      rw [← add_div, cylinderProb0_true_add_false, div_self (ne_of_gt hZ'_pos)]
    linarith
  have hn1μ_nn : 0 ≤ n1μ :=
    div_nonneg (Finset.sum_nonneg fun s _ => W0_nonneg (le_of_lt hp0) hp1 he0 (le_of_lt he1) w true s)
      (le_of_lt hZ_pos)
  have hn0μ_nn : 0 ≤ n0μ :=
    div_nonneg (Finset.sum_nonneg fun s _ => W0_nonneg (le_of_lt hp0) hp1 he0 (le_of_lt he1) w false s)
      (le_of_lt hZ_pos)
  have hn1ν_nn : 0 ≤ n1ν :=
    div_nonneg (Finset.sum_nonneg fun s _ => W0_nonneg (le_of_lt hp0) hp1 he0 (le_of_lt he1) w' true s)
      (le_of_lt hZ'_pos)
  have hn0ν_nn : 0 ≤ n0ν :=
    div_nonneg (Finset.sum_nonneg fun s _ => W0_nonneg (le_of_lt hp0) hp1 he0 (le_of_lt he1) w' false s)
      (le_of_lt hZ'_pos)
  have hnbμ : n1μ + n0μ = bμ := noCutProb0_true_add_false p eps w A
  have hnbν : n1ν + n0ν = bν := noCutProb0_true_add_false p eps w' A
  refine ⟨by linarith, ?_⟩
  rw [abs_le]
  constructor <;> linarith

/-! ## 3. Main Theorem 1 (`RESULT.md`, Theorem 1) -/

/-- Explicit exponential continuity bound for `4/5 < p < 1`, `0 ≤ ε < 1`
with rate `c = kappa_const p eps / 2 > 0`. -/
theorem theorem1_lt_one {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p < 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1)
    {n m : ℕ} (hmn : m ≤ n) (w w' : Fin n → Bool)
    (hagree : ∀ i : Fin n, i.val < m → w i = w' i) :
    |g_n p eps w - g_n p eps w'| ≤ Real.exp (-(kappa_const p eps / 2) * (m : ℝ)) := by
  have hp0 : 0 < p := by linarith
  have hκ : 0 < kappa_const p eps := kappa_const_pos hp hp1 he1
  let Im : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.val < m)
  have hIm_card : Im.card = m := by
    have hbij : Im.card = (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin m))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ hab => Fin.ext (by simpa using congrArg Fin.val hab))
        (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
          Fin.ext rfl⟩)
    simpa using hbij
  let A1 : Finset (Fin n) := Im.filter (fun k => cutProb p eps w' k ≤ cutProb p eps w k)
  let A2 : Finset (Fin n) := Im.filter (fun k => cutProb p eps w k ≤ cutProb p eps w' k)
  have hunion : Im = A1 ∪ A2 := by
    ext k
    simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hk
      rcases le_total (cutProb p eps w' k) (cutProb p eps w k) with h | h
      · left; exact ⟨hk, h⟩
      · right; exact ⟨hk, h⟩
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
  have hcard_sum : m ≤ A1.card + A2.card := by
    rw [← hIm_card, hunion]
    exact Finset.card_union_le A1 A2
  rcases le_or_gt m (2 * A1.card) with hA1 | hA1
  · have hsand := cylinder_comparison_sandwich hp0 (le_of_lt hp1) he0 he1 hagree A1
      (fun k hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2)
      (fun k hk => (Finset.mem_filter.mp hk).2)
    have hmiss := theorem4_missing_cuts_explicit hp hp1 he0 he1 w' A1
    have hA1_R : (m : ℝ) / 2 ≤ (A1.card : ℝ) := by
      have : (m : ℝ) ≤ 2 * (A1.card : ℝ) := by exact_mod_cast hA1
      linarith
    calc |g_n p eps w - g_n p eps w'|
        ≤ missingCutsProb p eps w' A1 := hsand.2
      _ ≤ Real.exp (-kappa_const p eps * (A1.card : ℝ)) := hmiss
      _ ≤ Real.exp (-(kappa_const p eps / 2) * (m : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
  · have hA2 : m ≤ 2 * A2.card := by omega
    have hagree' : ∀ i : Fin n, i.val < m → w' i = w i := fun i hi => (hagree i hi).symm
    have hsand := cylinder_comparison_sandwich hp0 (le_of_lt hp1) he0 he1 hagree' A2
      (fun k hk => (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2)
      (fun k hk => (Finset.mem_filter.mp hk).2)
    have hmiss := theorem4_missing_cuts_explicit hp hp1 he0 he1 w A2
    have hA2_R : (m : ℝ) / 2 ≤ (A2.card : ℝ) := by
      have : (m : ℝ) ≤ 2 * (A2.card : ℝ) := by exact_mod_cast hA2
      linarith
    rw [abs_sub_comm]
    calc |g_n p eps w' - g_n p eps w|
        ≤ missingCutsProb p eps w A2 := hsand.2
      _ ≤ Real.exp (-kappa_const p eps * (A2.card : ℝ)) := hmiss
      _ ≤ Real.exp (-(kappa_const p eps / 2) * (m : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)

/-- **Theorem 1 (Main Theorem, Blachère-den Hollander-Steif Conjecture 1.4 & `(EG2)`)**:
For every `4/5 < p ≤ 1` and `0 ≤ ε < 1`, there exists `c > 0` depending only on `p` and `ε`
such that for all `1 ≤ m ≤ n` and any two words `w, w' : Fin n → Bool` agreeing on their
first `m` symbols, `|g_n(w) - g_n(w')| ≤ exp(-c * m)`. -/
theorem theorem1_cylinder_continuity :
    ∀ (p eps : ℝ), (4 / 5 : ℝ) < p → p ≤ 1 → 0 ≤ eps → eps < 1 →
      ∃ c > 0, ∀ (n m : ℕ) (w w' : Fin n → Bool), 1 ≤ m → m ≤ n →
        (∀ i : Fin n, i.val < m → w i = w' i) →
        |g_n p eps w - g_n p eps w'| ≤ Real.exp (-c * (m : ℝ)) := by
  intro p eps hp hp1 he0 he1
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · refine ⟨1, by norm_num, fun n m w w' hm hmn hagree => ?_⟩
    have hn : 1 ≤ n := le_trans hm hmn
    rw [g_n_one_eq he0 he1 hn w, g_n_one_eq he0 he1 hn w']
    have h0 : w ⟨0, hn⟩ = w' ⟨0, hn⟩ := hagree ⟨0, hn⟩ (by dsimp; omega)
    rw [h0, sub_self, abs_zero]
    exact le_of_lt (Real.exp_pos _)
  · exact ⟨kappa_const p eps / 2, half_pos (kappa_const_pos hp hp_lt he1),
      fun n m w w' _ hmn hagree => theorem1_lt_one hp hp_lt he0 he1 hmn w w' hagree⟩

/-! ## 4. Absence of Bad Configurations (BHS 2011 Definition 1.1) and Continuous Version -/

/-- The finite prefix of length `n` of an infinite color record `η : ℕ → Bool`. -/
def prefixWord (η : ℕ → Bool) (n : ℕ) : Fin n → Bool :=
  fun i => η i.val

/-- Definition 1.1 of Blachère, den Hollander, and Steif (2011):
a future color record `η : ℕ → Bool` is **bad** if finite-cylinder conditional probabilities
can oscillate by at least some `δ > 0` across arbitrarily long matching prefixes. -/
def IsBadConfiguration (p eps : ℝ) (η : ℕ → Bool) : Prop :=
  ∃ δ > 0, ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, m ≤ n ∧ ∃ ζ : ℕ → Bool,
    (∀ i : ℕ, i < m → ζ i = η i) ∧
    δ ≤ |g_n p eps (prefixWord η n) - g_n p eps (prefixWord ζ n)|

/-- **Conjecture 1.4 & `(EG2)` of Blachère, den Hollander, and Steif (2011)**:
Every configuration `η : ℕ → Bool` is good (`¬ IsBadConfiguration p eps η`) for all
`4/5 < p ≤ 1` and `0 ≤ ε < 1`. -/
theorem theorem1_no_bad_configurations {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) :
    ∀ η : ℕ → Bool, ¬ IsBadConfiguration p eps η := by
  obtain ⟨c, hc, hbound⟩ := theorem1_cylinder_continuity p eps hp hp1 he0 he1
  intro η ⟨δ, hδ, hbad⟩
  obtain ⟨m0, hm0⟩ := exists_nat_gt (-Real.log δ / c)
  let m : ℕ := max 1 m0
  have hm1 : 1 ≤ m := le_max_left 1 m0
  have hm_gt : -Real.log δ / c < (m : ℝ) :=
    lt_of_lt_of_le hm0 (by exact_mod_cast le_max_right 1 m0)
  obtain ⟨n, hmn, ζ, hagree, hδle⟩ := hbad m hm1
  have hcyl := hbound n m (prefixWord η n) (prefixWord ζ n) hm1 hmn
    (fun i hi => (hagree i.val hi).symm)
  have hexp_lt : Real.exp (-c * (m : ℝ)) < δ := by
    rw [← Real.exp_log hδ]
    apply Real.exp_lt_exp.mpr
    have hmul : -Real.log δ < c * (m : ℝ) := by
      have := (div_lt_iff₀ hc).mp hm_gt
      linarith
    linarith
  linarith

/-- Tower averaging bound (`RESULT.md` line 170):
for `1 ≤ m ≤ n` and any record `η`, `g_m(η_{1:m})` is a conditional average of `g_n(w)`
over all extensions `w` of `η_{1:m}`, so `|g_m(η_{1:m}) - g_n(η_{1:n})| ≤ exp(-c * m)`. -/
lemma g_n_tower_bound {p eps c : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (he0 : 0 ≤ eps) (he1 : eps < 1)
    (hbound : ∀ (n m : ℕ) (w w' : Fin n → Bool), 1 ≤ m → m ≤ n →
      (∀ i : Fin n, i.val < m → w i = w' i) →
      |g_n p eps w - g_n p eps w'| ≤ Real.exp (-c * (m : ℝ)))
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (η : ℕ → Bool) :
    |g_n p eps (prefixWord η m) - g_n p eps (prefixWord η n)| ≤ Real.exp (-c * (m : ℝ)) := by
  set v : Fin m → Bool := prefixWord η m
  set w0 : Fin n → Bool := prefixWord η n
  set S : Finset (Fin n → Bool) := Finset.univ.filter (fun w : Fin n → Bool => wordPrefix hmn w = v)
  have hZv : 0 < cylinderProb p eps v := cylinderProb_pos hp0 hp1 he0 he1 v
  have hsum_den : (∑ w ∈ S, cylinderProb p eps w) = cylinderProb p eps v :=
    sum_cylinderProb_extensions p eps hmn v
  have hsum_num : (∑ w ∈ S, cylinderProb p eps w * g_n p eps w) = cylinderProb0 p eps v true := by
    rw [← sum_cylinderProb0_extensions p eps hmn v true]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold g_n
    exact mul_div_cancel₀ _ (ne_of_gt (cylinderProb_pos hp0 hp1 he0 he1 w))
  have hdiff_eq :
      g_n p eps v - g_n p eps w0 =
        (∑ w ∈ S, cylinderProb p eps w * (g_n p eps w - g_n p eps w0)) / cylinderProb p eps v := by
    have hexpand :
        (∑ w ∈ S, cylinderProb p eps w * (g_n p eps w - g_n p eps w0)) =
          cylinderProb0 p eps v true - cylinderProb p eps v * g_n p eps w0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_den, hsum_num]
    rw [hexpand, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hZv)]
    rfl
  rw [hdiff_eq, abs_div, abs_of_pos hZv, div_le_iff₀ hZv]
  calc |∑ w ∈ S, cylinderProb p eps w * (g_n p eps w - g_n p eps w0)|
      ≤ ∑ w ∈ S, |cylinderProb p eps w * (g_n p eps w - g_n p eps w0)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w ∈ S, cylinderProb p eps w * |g_n p eps w - g_n p eps w0| := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [abs_mul, abs_of_pos (cylinderProb_pos hp0 hp1 he0 he1 w)]
    _ ≤ ∑ w ∈ S, cylinderProb p eps w * Real.exp (-c * (m : ℝ)) := by
        refine Finset.sum_le_sum fun w hw => ?_
        have hwp : wordPrefix hmn w = v := (Finset.mem_filter.mp hw).2
        have hagree : ∀ i : Fin n, i.val < m → w i = w0 i := by
          intro i hi
          have := congrFun hwp ⟨i.val, hi⟩
          simpa [wordPrefix, v, w0, prefixWord] using this
        exact mul_le_mul_of_nonneg_left (hbound n m w w0 hm hmn hagree)
          (le_of_lt (cylinderProb_pos hp0 hp1 he0 he1 w))
    _ = Real.exp (-c * (m : ℝ)) * cylinderProb p eps v := by
        rw [← Finset.sum_mul, hsum_den, mul_comm]

/-- **Continuous Version on `{0, 1}^ℕ` (`RESULT.md` lines 37 and 170)**:
For `4/5 < p ≤ 1` and `0 ≤ ε < 1`, the finite-horizon conditional probabilities
`η ↦ g_n(η_{1:n})` converge uniformly at exponential rate `exp(-c * m)` to a globally
continuous limit function `g_inf : (ℕ → Bool) → ℝ` (in the product topology on `ℕ → Bool`)
with exponential modulus of continuity. -/
theorem theorem1_continuous_version {p eps : ℝ} (hp : (4 / 5 : ℝ) < p) (hp1 : p ≤ 1)
    (he0 : 0 ≤ eps) (he1 : eps < 1) :
    ∃ (c : ℝ) (g_inf : (ℕ → Bool) → ℝ),
      0 < c ∧
      Continuous g_inf ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ η : ℕ → Bool,
        |g_n p eps (prefixWord η m) - g_inf η| ≤ Real.exp (-c * (m : ℝ))) ∧
      (∀ (m : ℕ), 1 ≤ m → ∀ η ζ : ℕ → Bool,
        (∀ i : ℕ, i < m → η i = ζ i) →
        |g_inf η - g_inf ζ| ≤ Real.exp (-c * (m : ℝ))) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc, hbound⟩ := theorem1_cylinder_continuity p eps hp hp1 he0 he1
  have htower : ∀ (m n : ℕ) (η : ℕ → Bool), 1 ≤ m → m ≤ n →
      |g_n p eps (prefixWord η m) - g_n p eps (prefixWord η n)| ≤ Real.exp (-c * (m : ℝ)) :=
    fun m n η hm hmn => g_n_tower_bound hp0 hp1 he0 he1 hbound hm hmn η
  -- Every sequence `n ↦ g_n(η_{1:n})` is Cauchy in `ℝ`, hence convergent
  have hcauchy : ∀ η : ℕ → Bool, CauchySeq (fun n => g_n p eps (prefixWord η n)) := by
    intro η
    rw [Metric.cauchySeq_iff]
    intro ε' hε'
    obtain ⟨N0, hN0⟩ := exists_nat_gt (-Real.log (ε' / 2) / c)
    let N : ℕ := max 1 N0
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hN1 : 1 ≤ N := le_max_left 1 N0
    have hN_gt : -Real.log (ε' / 2) / c < (N : ℝ) :=
      lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 1 N0)
    have hexp_lt : Real.exp (-c * (N : ℝ)) < ε' / 2 := by
      rw [← Real.exp_log (half_pos hε')]
      apply Real.exp_lt_exp.mpr
      have := (div_lt_iff₀ hc).mp hN_gt
      linarith
    have h1 := htower N m η hN1 hm
    have h2 := htower N n η hN1 hn
    calc |g_n p eps (prefixWord η m) - g_n p eps (prefixWord η n)|
        = |(g_n p eps (prefixWord η m) - g_n p eps (prefixWord η N)) +
            (g_n p eps (prefixWord η N) - g_n p eps (prefixWord η n))| := by ring_nf
      _ ≤ |g_n p eps (prefixWord η m) - g_n p eps (prefixWord η N)| +
            |g_n p eps (prefixWord η N) - g_n p eps (prefixWord η n)| := abs_add_le _ _
      _ = |g_n p eps (prefixWord η N) - g_n p eps (prefixWord η m)| +
            |g_n p eps (prefixWord η N) - g_n p eps (prefixWord η n)| := by rw [abs_sub_comm]
      _ ≤ Real.exp (-c * (N : ℝ)) + Real.exp (-c * (N : ℝ)) := add_le_add h1 h2
      _ < ε' := by linarith
  have hex_lim : ∀ η : ℕ → Bool, ∃ L : ℝ,
      Filter.Tendsto (fun n => g_n p eps (prefixWord η n)) Filter.atTop (nhds L) :=
    fun η => cauchySeq_tendsto_of_complete (hcauchy η)
  choose g_inf hg_lim using hex_lim
  have hunif : ∀ (m : ℕ), 1 ≤ m → ∀ η : ℕ → Bool,
      |g_n p eps (prefixWord η m) - g_inf η| ≤ Real.exp (-c * (m : ℝ)) := by
    intro m hm η
    have htend : Filter.Tendsto (fun n => |g_n p eps (prefixWord η m) - g_n p eps (prefixWord η n)|)
        Filter.atTop (nhds |g_n p eps (prefixWord η m) - g_inf η|) :=
      ((tendsto_const_nhds.sub (hg_lim η)).abs)
    refine le_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    exact ⟨m, fun n hmn => htower m n η hm hmn⟩
  have hmod : ∀ (m : ℕ), 1 ≤ m → ∀ η ζ : ℕ → Bool,
      (∀ i : ℕ, i < m → η i = ζ i) →
      |g_inf η - g_inf ζ| ≤ Real.exp (-c * (m : ℝ)) := by
    intro m hm η ζ hagree
    have htend : Filter.Tendsto (fun n => |g_n p eps (prefixWord η n) - g_n p eps (prefixWord ζ n)|)
        Filter.atTop (nhds |g_inf η - g_inf ζ|) :=
      ((hg_lim η).sub (hg_lim ζ)).abs
    refine le_of_tendsto htend ?_
    rw [Filter.eventually_atTop]
    exact ⟨m, fun n hmn => hbound n m (prefixWord η n) (prefixWord ζ n) hm hmn
      (fun i hi => hagree i.val hi)⟩
  have hcont : Continuous g_inf := by
    rw [continuous_iff_continuousAt]
    intro η
    rw [Metric.continuousAt_iff']
    intro ε' hε'
    obtain ⟨m0, hm0⟩ := exists_nat_gt (-Real.log ε' / c)
    let m : ℕ := max 1 m0
    have hm1 : 1 ≤ m := le_max_left 1 m0
    have hm_gt : -Real.log ε' / c < (m : ℝ) :=
      lt_of_lt_of_le hm0 (by exact_mod_cast le_max_right 1 m0)
    have hexp_lt : Real.exp (-c * (m : ℝ)) < ε' := by
      rw [← Real.exp_log hε']
      apply Real.exp_lt_exp.mpr
      have := (div_lt_iff₀ hc).mp hm_gt
      linarith
    let U : Set (ℕ → Bool) := ⋂ i : Fin m, (fun ζ : ℕ → Bool => ζ i.val) ⁻¹' {η i.val}
    have hU_open : IsOpen U :=
      isOpen_iInter_of_finite fun i => (isOpen_discrete {η i.val}).preimage (continuous_apply i.val)
    have hηU : η ∈ U := by
      simp [U]
    filter_upwards [hU_open.mem_nhds hηU] with ζ hζ
    have hagree : ∀ i : ℕ, i < m → η i = ζ i := by
      intro i hi
      have hmem := Set.mem_iInter.mp hζ ⟨i, hi⟩
      exact hmem.symm
    rw [Real.dist_eq, abs_sub_comm]
    exact lt_of_le_of_lt (hmod m hm1 η ζ hagree) hexp_lt
  exact ⟨c, g_inf, hc, hcont, hunif, hmod⟩

end

end BlachereScenery
