module

public import BlachereScenery.Model

/-!
# Lemma 2: Hammersley-Welsh Alternating Extremal Unfolding `U(x)`

This file formalizes Section "Unfolding at the first minimum" (Lemma 2) of `RESULT.md` verbatim:
- Given a lattice path `x : Path N` with `x_0 = 0` and minimum `-d = min_i x_i`:
  - If `d = 0`, `U(x) = x` and `spans = []`.
  - If `d > 0`, let `τ` be the first time at `-d`, reverse the prefix via `u_j = x_{τ - j} + d`,
    perform the alternating last-extremum decomposition `reflectFrom u 0 true` producing `v`
    and strictly decreasing positive integer spans `(h_1, ..., h_r)` with sum `L ≥ d`, and set
    `U(x)_j = L - v_{τ - j}` for `j ≤ τ` and `U(x)_j = L + x_j + d` for `j ≥ τ`.
- Proves all properties of Lemma 2:
  1. Nonnegativity `0 ≤ U(x)_j` and `minVal (U(x)) = 0`.
  2. Start at `0`, same length, and exact hold preservation (`countHold (U(x)) = countHold x`,
     and in fact identical hold times).
  3. Compatibility preservation (`U(x)_i = U(x)_j → x_i = x_j`).
  4. Spans are positive, strictly decreasing (`List.Chain' (· > ·)`), each `≤ N`, with `L ≥ d`.
  5. Explicit inverse `undoUnfoldVal` recovering `x` from `(U(x), spans)` (hence injectivity).
  6. Displacement gain `U(x)_N = x_N + L + d`.
  7. Width bound `H(U(x)) ≤ H(x) + L`.
  8. Exact prefix/suffix localization formulas used in Lemma 3's cut-count analysis.
-/

@[expose] public section

namespace BlachereScenery

/-! ## 1. Alternating Extremal Reflection on `[start, τ]` -/

/-- Sign `+1` for `true` (seeking maximum) and `-1` for `false` (seeking minimum). -/
def dirSign (dir : Bool) : ℤ :=
  if dir then 1 else -1

@[simp]
lemma dirSign_not (dir : Bool) : dirSign (!dir) = -dirSign dir := by
  cases dir <;> rfl

@[simp]
lemma dirSign_mul_self (dir : Bool) : dirSign dir * dirSign dir = 1 := by
  cases dir <;> rfl

lemma dirSign_mul_mul (dir : Bool) (z : ℤ) : dirSign dir * (dirSign dir * z) = z := by
  rw [← mul_assoc, dirSign_mul_self, one_mul]

/-- The invariant for alternating extremal decomposition: every position strictly after `start`
lies strictly on the `dirSign dir` side of `u start`. -/
def StrictTail {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool) : Prop :=
  ∀ j : Fin (τ + 1), start < j → 0 < dirSign dir * (u j - u start)

/-- Set of times `j ≥ start` in `Fin (τ + 1)`. -/
def tailFinset {τ : ℕ} (start : Fin (τ + 1)) : Finset (Fin (τ + 1)) :=
  Finset.univ.filter (fun j => start ≤ j)

lemma mem_tailFinset {τ : ℕ} {start j : Fin (τ + 1)} : j ∈ tailFinset start ↔ start ≤ j := by
  simp [tailFinset]

lemma tailFinset_nonempty {τ : ℕ} (start : Fin (τ + 1)) : (tailFinset start).Nonempty :=
  ⟨start, mem_tailFinset.mpr le_rfl⟩

/-- Maximum signed displacement `max_{j ≥ start} dirSign dir * (u j - u start)`. -/
def tailMaxDisp {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool) : ℤ :=
  ((tailFinset start).image (fun j => dirSign dir * (u j - u start))).max'
    (Finset.image_nonempty.mpr (tailFinset_nonempty start))

lemma le_tailMaxDisp {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool)
    {j : Fin (τ + 1)} (hj : start ≤ j) :
    dirSign dir * (u j - u start) ≤ tailMaxDisp u start dir := by
  unfold tailMaxDisp
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun t : Fin (τ + 1) => dirSign dir * (u t - u start))
      (mem_tailFinset.mpr hj))

lemma zero_le_tailMaxDisp {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool) :
    0 ≤ tailMaxDisp u start dir := by
  have h := le_tailMaxDisp u start dir (j := start) le_rfl
  simpa using h

lemma tailMaxDisp_pos {τ : ℕ} {u : Fin (τ + 1) → ℤ} {start : Fin (τ + 1)} {dir : Bool}
    (hinv : StrictTail u start dir) (hlt : start.val < τ) :
    0 < tailMaxDisp u start dir := by
  have hlast : start < Fin.last τ := by
    change start.val < τ; exact hlt
  exact lt_of_lt_of_le (hinv (Fin.last τ) hlast) (le_tailMaxDisp u start dir (le_of_lt hlast))

/-- Set of times `j ≥ start` attaining `tailMaxDisp u start dir`. -/
def tailMaxSet {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool) :
    Finset (Fin (τ + 1)) :=
  (tailFinset start).filter (fun j => dirSign dir * (u j - u start) = tailMaxDisp u start dir)

lemma tailMaxSet_nonempty {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool) :
    (tailMaxSet u start dir).Nonempty := by
  have hmem := Finset.max'_mem
    ((tailFinset start).image (fun j => dirSign dir * (u j - u start)))
    (Finset.image_nonempty.mpr (tailFinset_nonempty start))
  rcases Finset.mem_image.mp hmem with ⟨j, hj, hjeq⟩
  exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjeq⟩⟩

/-- Last time `j ≥ start` attaining the signed extremum `tailMaxDisp u start dir`. -/
def tailLastMax {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool) :
    Fin (τ + 1) :=
  (tailMaxSet u start dir).max' (tailMaxSet_nonempty u start dir)

lemma tailLastMax_ge {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool) :
    start ≤ tailLastMax u start dir := by
  have hmem := Finset.max'_mem (tailMaxSet u start dir) (tailMaxSet_nonempty u start dir)
  exact mem_tailFinset.mp (Finset.mem_filter.mp hmem).1

lemma tailLastMax_eq {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool) :
    dirSign dir * (u (tailLastMax u start dir) - u start) = tailMaxDisp u start dir := by
  have hmem := Finset.max'_mem (tailMaxSet u start dir) (tailMaxSet_nonempty u start dir)
  exact (Finset.mem_filter.mp hmem).2

lemma tailLastMax_gt {τ : ℕ} {u : Fin (τ + 1) → ℤ} {start : Fin (τ + 1)} {dir : Bool}
    (hinv : StrictTail u start dir) (hlt : start.val < τ) :
    start < tailLastMax u start dir := by
  have hge := tailLastMax_ge u start dir
  have hpos := tailMaxDisp_pos hinv hlt
  have hne : tailLastMax u start dir ≠ start := by
    intro heq
    have hval := tailLastMax_eq u start dir
    rw [heq, sub_self, mul_zero] at hval
    omega
  exact lt_of_le_of_ne hge hne.symm

lemma strictTail_next {τ : ℕ} {u : Fin (τ + 1) → ℤ} {start : Fin (τ + 1)} {dir : Bool} :
    StrictTail u (tailLastMax u start dir) (!dir) := by
  intro j hj
  have hj_start : start ≤ j := le_trans (tailLastMax_ge u start dir) (le_of_lt hj)
  have hle := le_tailMaxDisp u start dir hj_start
  have hne : dirSign dir * (u j - u start) ≠ tailMaxDisp u start dir := by
    intro heq
    have hmem : j ∈ tailMaxSet u start dir :=
      Finset.mem_filter.mpr ⟨mem_tailFinset.mpr hj_start, heq⟩
    have hle_last : j ≤ tailLastMax u start dir := Finset.le_max' _ _ hmem
    exact not_lt_of_ge hle_last hj
  have hlt : dirSign dir * (u j - u start) < tailMaxDisp u start dir := lt_of_le_of_ne hle hne
  rw [← tailLastMax_eq u start dir] at hlt
  rw [dirSign_not]
  have halg : -dirSign dir * (u j - u (tailLastMax u start dir)) =
      dirSign dir * (u (tailLastMax u start dir) - u start) -
      dirSign dir * (u j - u start) := by ring
  linarith

/-- Recursive Hammersley-Welsh alternating extremal reflection of `u` on `[start, τ]`.
Returns `(v, spans)` where `v start = 0` and `v (Fin.last τ) = spans.sum`. -/
def reflectFrom {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool) :
    (Fin (τ + 1) → ℤ) × List ℕ :=
  if _hlt : start.val < τ then
    let h := tailMaxDisp u start dir
    let next := tailLastMax u start dir
    if _hgt : start.val < next.val then
      let res := reflectFrom u next (!dir)
      (fun j => if j ≤ next then dirSign dir * (u j - u start) else h + res.1 j,
       h.toNat :: res.2)
    else
      (fun _ => 0, [])
  else
    (fun _ => 0, [])
termination_by τ - start.val
decreasing_by omega

/-- Explicit structural inverse of `reflectFrom`, recovering `u` on `[start, τ]`
from the reflected path `v'` (shifted by `offset`), starting value `uStart`, and `spans`. -/
def undoReflect {τ : ℕ} (v' : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool)
    (offset uStart : ℤ) : List ℕ → (Fin (τ + 1) → ℤ)
  | [] => fun _ => uStart
  | h :: rest =>
    let target : ℤ := offset + (h : ℤ)
    let S := Finset.univ.filter (fun j : Fin (τ + 1) => start ≤ j ∧ v' j = target)
    let next : Fin (τ + 1) := if hS : S.Nonempty then S.max' hS else Fin.last τ
    let uNext : ℤ := uStart + dirSign dir * (h : ℤ)
    let uRest := undoReflect v' next (!dir) target uNext rest
    fun j => if j ≤ next then uStart + dirSign dir * (v' j - offset) else uRest j

/-- Master structural theorem bundling all invariants of `reflectFrom` proved simultaneously
by strong induction on `τ - start.val`. -/
structure ReflectSpec {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool)
    (v : Fin (τ + 1) → ℤ) (spans : List ℕ) : Prop where
  val_start : v start = 0
  val_last : v (Fin.last τ) = (spans.sum : ℤ)
  val_pos : ∀ j : Fin (τ + 1), start < j → 0 < v j
  val_le_sum : ∀ j : Fin (τ + 1), start ≤ j → v j ≤ (spans.sum : ℤ)
  spans_pos : ∀ s ∈ spans, 0 < s
  spans_chain : spans.IsChain (· > ·)
  head_eq : ∀ _hlt : start.val < τ,
    ∃ rest, spans = (tailMaxDisp u start dir).toNat :: rest
  disp_le_sum : ∀ j : Fin (τ + 1), start ≤ j → dirSign dir * (u j - u start) ≤ (spans.sum : ℤ)
  compat : ∀ i j : Fin (τ + 1), start ≤ i → start ≤ j → v i = v j → u i = u j
  step_pm : ∀ i : Fin τ, start.val ≤ i.val →
    v i.succ - v i.castSucc = u i.succ - u i.castSucc ∨
    v i.succ - v i.castSucc = -(u i.succ - u i.castSucc)
  undo : ∀ (v' : Fin (τ + 1) → ℤ) (offset : ℤ),
    (∀ j : Fin (τ + 1), start ≤ j → v' j = offset + v j) →
    ∀ j : Fin (τ + 1), start ≤ j → undoReflect v' start dir offset (u start) spans j = u j

lemma reflectFrom_spec {τ : ℕ} (u : Fin (τ + 1) → ℤ) (start : Fin (τ + 1)) (dir : Bool)
    (hinv : StrictTail u start dir) :
    ReflectSpec u start dir (reflectFrom u start dir).1 (reflectFrom u start dir).2 := by
  induction hk : τ - start.val using Nat.strong_induction_on generalizing start dir with
  | ind k ih =>
    by_cases hlt : start.val < τ
    · have hgt : start.val < (tailLastMax u start dir).val := tailLastMax_gt hinv hlt
      have hpos : 0 < tailMaxDisp u start dir := tailMaxDisp_pos hinv hlt
      set h : ℤ := tailMaxDisp u start dir
      set next : Fin (τ + 1) := tailLastMax u start dir
      have hNat_cast : ((h.toNat : ℕ) : ℤ) = h := Int.toNat_of_nonneg (le_of_lt hpos)
      have hNat_pos : 0 < h.toNat := by omega
      have hspec_rest : ReflectSpec u next (!dir)
          (reflectFrom u next (!dir)).1 (reflectFrom u next (!dir)).2 :=
        ih (τ - next.val) (by omega) next (!dir) strictTail_next rfl
      set v_rest := (reflectFrom u next (!dir)).1
      set spans_rest := (reflectFrom u next (!dir)).2
      have hrefl : reflectFrom u start dir =
          (fun j => if j ≤ next then dirSign dir * (u j - u start) else h + v_rest j,
           h.toNat :: spans_rest) := by
        rw [reflectFrom, dite_eq_left hlt, dite_eq_left hgt]
      rw [hrefl]
      dsimp only
      have hsum_eq : (((h.toNat :: spans_rest).sum : ℕ) : ℤ) = h + (spans_rest.sum : ℤ) := by
        simp only [List.sum_cons, Nat.cast_add, hNat_cast]
      have hnext_val : dirSign dir * (u next - u start) = h := tailLastMax_eq u start dir
      refine
        { val_start := by
            have hle : start ≤ next := le_of_lt hgt
            simp [hle]
          val_last := by
            by_cases hlast : Fin.last τ ≤ next
            · have hnext_eq : next = Fin.last τ := le_antisymm (Fin.le_last next) hlast
              have hrest_nil : spans_rest = [] := by
                have hnotlt : ¬ next.val < τ := by rw [hnext_eq]; simp
                have : reflectFrom u next (!dir) = (fun _ => 0, []) := by
                  rw [reflectFrom, dite_eq_right hnotlt]
                exact congrArg Prod.snd this
              rw [ite_eq_left hlast, ← hnext_eq, hnext_val, hsum_eq, hrest_nil]
              simp
            · rw [ite_eq_right hlast, hspec_rest.val_last, hsum_eq]
          val_pos := fun j hj => by
            by_cases hjn : j ≤ next
            · rw [ite_eq_left hjn]; exact hinv j hj
            · rw [ite_eq_right hjn]
              have hnj : next < j := not_le.mp hjn
              linarith [hspec_rest.val_pos j hnj]
          val_le_sum := fun j hj => by
            rw [hsum_eq]
            by_cases hjn : j ≤ next
            · rw [ite_eq_left hjn]
              have hle := le_tailMaxDisp u start dir hj
              have hnonneg : (0 : ℤ) ≤ (spans_rest.sum : ℤ) := Nat.cast_nonneg _
              linarith
            · rw [ite_eq_right hjn]
              have hnj : next ≤ j := le_of_lt (not_le.mp hjn)
              linarith [hspec_rest.val_le_sum j hnj]
          spans_pos := fun s hs => by
            rcases List.mem_cons.mp hs with rfl | hs'
            · exact hNat_pos
            · exact hspec_rest.spans_pos s hs'
          spans_chain := by
            cases hsr : spans_rest with
            | nil => exact List.isChain_singleton _
            | cons h2 rest2 =>
              rw [List.isChain_cons_cons]
              refine ⟨?_, ?_⟩
              · have hnext_lt : next.val < τ := by
                  by_contra hnot
                  have : reflectFrom u next (!dir) = (fun _ => 0, []) := by
                    rw [reflectFrom, dite_eq_right hnot]
                  have hnil : spans_rest = [] := congrArg Prod.snd this
                  rw [hsr] at hnil
                  exact List.cons_ne_nil _ _ hnil
                obtain ⟨rest2', hhead⟩ := hspec_rest.head_eq hnext_lt
                rw [hsr] at hhead
                injection hhead with hh2 _
                have hnext2_gt : next < tailLastMax u next (!dir) :=
                  tailLastMax_gt strictTail_next hnext_lt
                have hnext2_gt_start : start < tailLastMax u next (!dir) :=
                  lt_trans hgt hnext2_gt
                have hinv2 : 0 < dirSign dir * (u (tailLastMax u next (!dir)) - u start) :=
                  hinv _ hnext2_gt_start
                have hdisp2 : tailMaxDisp u next (!dir) =
                    h - dirSign dir * (u (tailLastMax u next (!dir)) - u start) := by
                  rw [← tailLastMax_eq u next (!dir), dirSign_not, ← hnext_val]
                  ring
                have h2_pos : 0 < tailMaxDisp u next (!dir) :=
                  tailMaxDisp_pos strictTail_next hnext_lt
                have h2_lt : tailMaxDisp u next (!dir) < h := by linarith
                omega
              · rw [← hsr]; exact hspec_rest.spans_chain
          head_eq := fun _ => ⟨spans_rest, rfl⟩
          disp_le_sum := fun j hj => by
            rw [hsum_eq]
            have hle := le_tailMaxDisp u start dir hj
            have hnonneg : (0 : ℤ) ≤ (spans_rest.sum : ℤ) := Nat.cast_nonneg _
            linarith
          compat := fun i j hi hj heq => by
            by_cases hin : i ≤ next <;> by_cases hjn : j ≤ next
            · rw [ite_eq_left hin, ite_eq_left hjn] at heq
              have h1 := congrArg (fun z => dirSign dir * z) heq
              simp only [dirSign_mul_mul] at h1
              omega
            · rw [ite_eq_left hin, ite_eq_right hjn] at heq
              have hle : dirSign dir * (u i - u start) ≤ h := le_tailMaxDisp u start dir hi
              have hpos_j : 0 < v_rest j := hspec_rest.val_pos j (not_le.mp hjn)
              omega
            · rw [ite_eq_right hin, ite_eq_left hjn] at heq
              have hle : dirSign dir * (u j - u start) ≤ h := le_tailMaxDisp u start dir hj
              have hpos_i : 0 < v_rest i := hspec_rest.val_pos i (not_le.mp hin)
              omega
            · rw [ite_eq_right hin, ite_eq_right hjn] at heq
              have hrest_eq : v_rest i = v_rest j := by omega
              exact hspec_rest.compat i j (le_of_lt (not_le.mp hin))
                (le_of_lt (not_le.mp hjn)) hrest_eq
          step_pm := fun i hi => by
            by_cases hin : i.succ ≤ next
            · have hic : i.castSucc ≤ next := le_trans (Fin.le_of_lt i.castSucc_lt_succ) hin
              rw [ite_eq_left hin, ite_eq_left hic]
              have hdiff : dirSign dir * (u i.succ - u start) -
                  dirSign dir * (u i.castSucc - u start) =
                  dirSign dir * (u i.succ - u i.castSucc) := by ring
              rw [hdiff]
              cases dir <;> simp [dirSign]
            · by_cases hic : i.castSucc ≤ next
              · have heq_next : i.castSucc = next := by
                  have h1 : i.val ≤ next.val := hic
                  have h2 : next.val < i.val + 1 := not_le.mp hin
                  exact Fin.ext (by simp [Fin.val_castSucc]; omega)
                rw [ite_eq_right hin, ite_eq_left hic]
                have hv_c : dirSign dir * (u i.castSucc - u start) = h := by
                  rw [heq_next, hnext_val]
                rw [hv_c]
                have hsub : h + v_rest i.succ - h = v_rest i.succ - v_rest i.castSucc := by
                  rw [heq_next, hspec_rest.val_start]; ring
                rw [hsub]
                exact hspec_rest.step_pm i (by
                  have : next.val = i.val := congrArg Fin.val heq_next.symm
                  omega)
              · rw [ite_eq_right hin, ite_eq_right hic]
                have hsub : (h + v_rest i.succ) - (h + v_rest i.castSucc) =
                    v_rest i.succ - v_rest i.castSucc := by ring
                rw [hsub]
                have hgt_next : next.val ≤ i.val := by
                  have : next.val < i.val := not_le.mp hic
                  omega
                exact hspec_rest.step_pm i hgt_next
          undo := fun v' offset hv' j hj => by
            unfold undoReflect
            dsimp only
            set S := Finset.univ.filter (fun t : Fin (τ + 1) => start ≤ t ∧ v' t = offset + (h.toNat : ℤ))
            have hnext_mem : next ∈ S := by
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ _, le_of_lt hgt, ?_⟩
              rw [hv' next (le_of_lt hgt), ite_eq_left le_rfl, hnext_val, hNat_cast]
            have hS_ne : S.Nonempty := ⟨next, hnext_mem⟩
            have hS_max : S.max' hS_ne = next := by
              apply le_antisymm
              · refine Finset.max'_le S hS_ne next fun t ht => ?_
                rcases (Finset.mem_filter.mp ht).2 with ⟨hstart_t, hvt⟩
                by_contra hnot
                have hnt : next < t := not_le.mp hnot
                rw [hv' t hstart_t, ite_eq_right hnot] at hvt
                have hpos_t : 0 < v_rest t := hspec_rest.val_pos t hnt
                omega
              · exact Finset.le_max' S next hnext_mem
            rw [dite_eq_left hS_ne, hS_max]
            have huNext : u start + dirSign dir * (h.toNat : ℤ) = u next := by
              rw [hNat_cast, ← hnext_val, dirSign_mul_mul]
              ring
            by_cases hjn : j ≤ next
            · rw [ite_eq_left hjn, hv' j hj, ite_eq_left hjn]
              have halg : offset + dirSign dir * (u j - u start) - offset =
                  dirSign dir * (u j - u start) := by ring
              rw [halg, dirSign_mul_mul]
              ring
            · rw [ite_eq_right hjn, huNext]
              have hv'_rest : ∀ t : Fin (τ + 1), next ≤ t →
                  v' t = (offset + (h.toNat : ℤ)) + v_rest t := by
                intro t ht
                rw [hv' t (le_trans (le_of_lt hgt) ht)]
                by_cases htn : t ≤ next
                · have hteq : t = next := le_antisymm htn ht
                  rw [ite_eq_left htn, hteq, hnext_val, hspec_rest.val_start, hNat_cast, add_zero]
                · rw [ite_eq_right htn, hNat_cast]; ring
              exact hspec_rest.undo v' (offset + (h.toNat : ℤ)) hv'_rest j (le_of_lt (not_le.mp hjn)) }
    · -- Base case: `start = Fin.last τ`
      have hstart_eq : start = Fin.last τ := Fin.ext (by simp [Fin.val_last]; omega)
      have hrefl : reflectFrom u start dir = (fun _ => 0, []) := by
        rw [reflectFrom, dite_eq_right hlt]
      rw [hrefl]
      dsimp only
      refine
        { val_start := rfl
          val_last := rfl
          val_pos := fun j hj => by
            exfalso
            have : j.val ≤ τ := Nat.lt_succ_iff.mp j.isLt
            have : start.val < j.val := hj
            omega
          val_le_sum := fun _ _ => le_rfl
          spans_pos := fun s hs => by simp at hs
          spans_chain := List.isChain_nil
          head_eq := fun hlt' => absurd hlt' hlt
          disp_le_sum := fun j hj => by
            have hjeq : j = start := le_antisymm (by rw [hstart_eq]; exact Fin.le_last j) hj
            simp [hjeq]
          compat := fun i j hi hj _ => by
            have hieq : i = start := le_antisymm (by rw [hstart_eq]; exact Fin.le_last i) hi
            have hjeq : j = start := le_antisymm (by rw [hstart_eq]; exact Fin.le_last j) hj
            rw [hieq, hjeq]
          step_pm := fun i hi => by
            exfalso
            have : i.val < τ := i.isLt
            omega
          undo := fun _ _ _ j hj => by
            have hjeq : j = start := le_antisymm (by rw [hstart_eq]; exact Fin.le_last j) hj
            rw [hjeq]
            rfl }

lemma reflectFrom_spans_le {τ : ℕ} (u : Fin (τ + 1) → ℤ)
    (hstep : ∀ i : Fin τ, |u i.succ - u i.castSucc| ≤ 1)
    (start : Fin (τ + 1)) (dir : Bool) (hinv : StrictTail u start dir) :
    ∀ s ∈ (reflectFrom u start dir).2, s ≤ τ := by
  have hbound_diff : ∀ a b : Fin (τ + 1), |u b - u a| ≤ (τ : ℤ) := by
    let p : Path τ :=
      { val := fun i => u i - u 0
        start := sub_self (u 0)
        step_bound := fun i => by
          have : (u i.succ - u 0) - (u i.castSucc - u 0) = u i.succ - u i.castSucc := by ring
          rw [this]; exact hstep i }
    intro a b
    have h1 := p.abs_sub_le a b
    have h2 : p b - p a = u b - u a := by simp [p]
    rw [h2] at h1
    have h3 : |(b.val : ℤ) - (a.val : ℤ)| ≤ (τ : ℤ) := by
      rw [abs_le]
      omega
    exact h1.trans h3
  induction hk : τ - start.val using Nat.strong_induction_on generalizing start dir with
  | ind k ih =>
    by_cases hlt : start.val < τ
    · have hgt : start.val < (tailLastMax u start dir).val := tailLastMax_gt hinv hlt
      have hpos : 0 < tailMaxDisp u start dir := tailMaxDisp_pos hinv hlt
      have hrefl : reflectFrom u start dir =
          (fun j => if j ≤ tailLastMax u start dir then dirSign dir * (u j - u start)
                    else tailMaxDisp u start dir + (reflectFrom u (tailLastMax u start dir) (!dir)).1 j,
           (tailMaxDisp u start dir).toNat :: (reflectFrom u (tailLastMax u start dir) (!dir)).2) := by
        rw [reflectFrom, dite_eq_left hlt, dite_eq_left hgt]
      rw [hrefl]
      dsimp only
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs'
      · have heq := tailLastMax_eq u start dir
        have habs : |tailMaxDisp u start dir| = |u (tailLastMax u start dir) - u start| := by
          rw [← heq, abs_mul]
          have hds : |dirSign dir| = 1 := by cases dir <;> decide
          rw [hds, one_mul]
        have hle := hbound_diff start (tailLastMax u start dir)
        rw [← habs, abs_of_pos hpos] at hle
        omega
      · exact ih (τ - (tailLastMax u start dir).val) (by omega)
          (tailLastMax u start dir) (!dir) strictTail_next rfl s hs'
    · have hrefl : reflectFrom u start dir = (fun _ => 0, []) := by
        rw [reflectFrom, dite_eq_right hlt]
      rw [hrefl]
      intro s hs
      simp at hs

/-! ## 2. First-Minimum Unfolding `U(x)` and Exact Inverse -/

/-- First time `τ ∈ Fin (N + 1)` where `x` attains its minimum `-d = min_i x_i`. -/
def firstMinTime {N : ℕ} (x : Path N) : Fin (N + 1) :=
  (Finset.univ.filter (fun i : Fin (N + 1) => x i = x.minVal)).min'
    (by
      obtain ⟨i, hi⟩ := x.exists_eq_minVal
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)

lemma firstMinTime_val {N : ℕ} (x : Path N) : x (firstMinTime x) = x.minVal := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun i : Fin (N + 1) => x i = x.minVal))
    (by obtain ⟨i, hi⟩ := x.exists_eq_minVal
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

lemma firstMinTime_val_eq_neg_deficit {N : ℕ} (x : Path N) :
    x (firstMinTime x) = -(x.deficit : ℤ) := by
  rw [firstMinTime_val, x.neg_deficit_eq_minVal]

lemma firstMinTime_lt_gt {N : ℕ} (x : Path N) {j : Fin (N + 1)} (hj : j < firstMinTime x) :
    x.minVal < x j := by
  have hle := x.minVal_le j
  have hne : x j ≠ x.minVal := by
    intro heq
    have hmem : j ∈ Finset.univ.filter (fun i : Fin (N + 1) => x i = x.minVal) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩
    have hle' : firstMinTime x ≤ j := Finset.min'_le _ _ hmem
    exact not_lt_of_ge hle' hj
  exact lt_of_le_of_ne hle hne.symm

lemma firstMinTime_eq_zero_of_deficit_zero {N : ℕ} {x : Path N} (hd : x.deficit = 0) :
    firstMinTime x = 0 := by
  apply le_antisymm
  · refine Finset.min'_le _ 0 ?_
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ 0, ?_⟩
    rw [x.start, ← x.neg_deficit_eq_minVal, hd]
    rfl
  · exact Fin.zero_le _

lemma firstMinTime_pos_of_deficit_pos {N : ℕ} {x : Path N} (hd : 0 < x.deficit) :
    0 < (firstMinTime x).val := by
  by_contra hnot
  have h0 : firstMinTime x = 0 := Fin.ext (by change (firstMinTime x).val = 0; omega)
  have hval := firstMinTime_val_eq_neg_deficit x
  rw [h0, x.start] at hval
  omega

/-- Reversed shifted prefix `u_j = x_{τ - j} + d` for `0 ≤ j ≤ τ`. -/
def revPrefix {N : ℕ} (x : Path N) : Fin ((firstMinTime x).val + 1) → ℤ :=
  fun j => x ⟨(firstMinTime x).val - j.val, by omega⟩ + (x.deficit : ℤ)

lemma revPrefix_zero {N : ℕ} (x : Path N) : revPrefix x 0 = 0 := by
  unfold revPrefix
  have hidx : (⟨(firstMinTime x).val - (0 : Fin ((firstMinTime x).val + 1)).val, by omega⟩ :
      Fin (N + 1)) = firstMinTime x :=
    Fin.ext (by simp)
  rw [hidx, firstMinTime_val_eq_neg_deficit]
  omega

lemma revPrefix_last {N : ℕ} (x : Path N) :
    revPrefix x (Fin.last (firstMinTime x).val) = (x.deficit : ℤ) := by
  unfold revPrefix
  have hidx : (⟨(firstMinTime x).val - (Fin.last (firstMinTime x).val).val, by omega⟩ : Fin (N + 1)) = 0 :=
    Fin.ext (by simp)
  rw [hidx, x.start, zero_add]

lemma revPrefix_strictTail {N : ℕ} (x : Path N) : StrictTail (revPrefix x) 0 true := by
  intro j hj
  rw [revPrefix_zero, sub_zero]
  simp only [dirSign, ↓reduceIte, one_mul]
  unfold revPrefix
  have hlt : (⟨(firstMinTime x).val - j.val, by omega⟩ : Fin (N + 1)) < firstMinTime x := by
    change (firstMinTime x).val - j.val < (firstMinTime x).val
    have hj0 : 0 < j.val := hj
    have hjle : j.val ≤ (firstMinTime x).val := Nat.lt_succ_iff.mp j.isLt
    omega
  have hgt := firstMinTime_lt_gt x hlt
  rw [← x.neg_deficit_eq_minVal] at hgt
  omega

lemma revPrefix_step_bound {N : ℕ} (x : Path N) (i : Fin (firstMinTime x).val) :
    |revPrefix x i.succ - revPrefix x i.castSucc| ≤ 1 := by
  unfold revPrefix
  let k : Fin N := ⟨(firstMinTime x).val - i.val - 1, by omega⟩
  have h1 : (⟨(firstMinTime x).val - i.succ.val, by omega⟩ : Fin (N + 1)) = k.castSucc :=
    Fin.ext (by simp [k]; omega)
  have h2 : (⟨(firstMinTime x).val - i.castSucc.val, by omega⟩ : Fin (N + 1)) = k.succ :=
    Fin.ext (by simp [k]; omega)
  rw [h1, h2]
  have halg : (x k.castSucc + (x.deficit : ℤ)) - (x k.succ + (x.deficit : ℤ)) =
      -(x k.succ - x k.castSucc) := by ring
  rw [halg, abs_neg]
  exact x.step_bound k

/-- The raw unfolded position function of `x : Path N`. -/
def unfoldVal {N : ℕ} (x : Path N) : Fin (N + 1) → ℤ :=
  if x.deficit = 0 then x.val
  else
    let τ := firstMinTime x
    let res := reflectFrom (revPrefix x) 0 true
    let L : ℤ := (res.2.sum : ℤ)
    fun j =>
      if hj : j.val ≤ τ.val then L - res.1 ⟨τ.val - j.val, by omega⟩
      else L + x j + (x.deficit : ℤ)

/-- The span list of the unfolding `U(x)`. -/
def unfoldSpans {N : ℕ} (x : Path N) : List ℕ :=
  if x.deficit = 0 then []
  else (reflectFrom (revPrefix x) 0 true).2

lemma unfoldVal_eq_formula_le {N : ℕ} (x : Path N) {j : Fin (N + 1)} (hj : j ≤ firstMinTime x) :
    unfoldVal x j =
      ((unfoldSpans x).sum : ℤ) -
        (reflectFrom (revPrefix x) 0 true).1 ⟨(firstMinTime x).val - j.val, by omega⟩ := by
  unfold unfoldVal unfoldSpans
  by_cases hd : x.deficit = 0
  · rw [ite_eq_left hd, ite_eq_left hd]
    have hτ : firstMinTime x = 0 := firstMinTime_eq_zero_of_deficit_zero hd
    have hj0 : j = 0 := le_antisymm (by rw [← hτ]; exact hj) (Fin.zero_le j)
    have hτv : (firstMinTime x).val = 0 := congrArg Fin.val hτ
    have hjv : j.val = 0 := congrArg Fin.val hj0
    have hspec := reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)
    have hidx : (⟨(firstMinTime x).val - j.val, by omega⟩ : Fin ((firstMinTime x).val + 1)) = 0 :=
      Fin.ext (by simp [hτv, hjv])
    have hx0 : x j = 0 := by rw [hj0, x.start]
    rw [hidx, hspec.val_start]
    change x j = _
    rw [hx0]
    simp
  · rw [ite_eq_right hd, ite_eq_right hd]
    have hle : j.val ≤ (firstMinTime x).val := hj
    simp only [hle, ↓reduceDIte]

lemma unfoldVal_eq_formula_ge {N : ℕ} (x : Path N) {j : Fin (N + 1)} (hj : firstMinTime x ≤ j) :
    unfoldVal x j = ((unfoldSpans x).sum : ℤ) + x j + (x.deficit : ℤ) := by
  unfold unfoldVal unfoldSpans
  by_cases hd : x.deficit = 0
  · rw [ite_eq_left hd, ite_eq_left hd, hd]
    simp
  · rw [ite_eq_right hd, ite_eq_right hd]
    by_cases hle : j.val ≤ (firstMinTime x).val
    · simp only [hle, ↓reduceDIte]
      have hjeq : j = firstMinTime x := le_antisymm hle hj
      have hjv : j.val = (firstMinTime x).val := congrArg Fin.val hjeq
      have hidx : (⟨(firstMinTime x).val - j.val, by omega⟩ : Fin ((firstMinTime x).val + 1)) = 0 :=
        Fin.ext (by simp [hjv])
      have hspec := reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)
      rw [hidx, hspec.val_start, hjeq, firstMinTime_val_eq_neg_deficit]
      ring
    · simp only [hle, ↓reduceDIte]

lemma unfoldVal_start {N : ℕ} (x : Path N) : unfoldVal x 0 = 0 := by
  rw [unfoldVal_eq_formula_le x (Fin.zero_le _)]
  have hspec := reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)
  have hidx : (⟨(firstMinTime x).val - (0 : Fin (N + 1)).val, by omega⟩ :
      Fin ((firstMinTime x).val + 1)) = Fin.last (firstMinTime x).val :=
    Fin.ext (by simp)
  rw [hidx, hspec.val_last]
  unfold unfoldSpans
  by_cases hd : x.deficit = 0
  · rw [ite_eq_left hd]
    have hτ : firstMinTime x = 0 := firstMinTime_eq_zero_of_deficit_zero hd
    have hnotlt : ¬ (0 : Fin ((firstMinTime x).val + 1)).val < (firstMinTime x).val := by
      rw [hτ]; simp
    have hnil : (reflectFrom (revPrefix x) 0 true).2 = [] := by
      rw [reflectFrom, dite_eq_right hnotlt]
    rw [hnil]
    simp
  · rw [ite_eq_right hd]
    ring

lemma unfoldVal_step_pm {N : ℕ} (x : Path N) (i : Fin N) :
    unfoldVal x i.succ - unfoldVal x i.castSucc = x i.succ - x i.castSucc ∨
    unfoldVal x i.succ - unfoldVal x i.castSucc = -(x i.succ - x i.castSucc) := by
  by_cases hi : i.succ ≤ firstMinTime x
  · have hic : i.castSucc ≤ firstMinTime x := le_trans (Fin.le_of_lt i.castSucc_lt_succ) hi
    rw [unfoldVal_eq_formula_le x hi, unfoldVal_eq_formula_le x hic]
    set τ := firstMinTime x
    have hlt_i : i.val + 1 ≤ τ.val := hi
    let m : Fin τ.val := ⟨τ.val - i.val - 1, by omega⟩
    have hm1 : (⟨τ.val - i.succ.val, by omega⟩ : Fin (τ.val + 1)) = m.castSucc :=
      Fin.ext (by simp [m, Fin.val_succ]; omega)
    have hm2 : (⟨τ.val - i.castSucc.val, by omega⟩ : Fin (τ.val + 1)) = m.succ :=
      Fin.ext (by simp [m, Fin.val_castSucc]; omega)
    rw [hm1, hm2]
    have hsub :
        (((unfoldSpans x).sum : ℤ) - (reflectFrom (revPrefix x) 0 true).1 m.castSucc) -
          (((unfoldSpans x).sum : ℤ) - (reflectFrom (revPrefix x) 0 true).1 m.succ) =
          (reflectFrom (revPrefix x) 0 true).1 m.succ -
          (reflectFrom (revPrefix x) 0 true).1 m.castSucc := by ring
    rw [hsub]
    have hspec := reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)
    have hpm := hspec.step_pm m (Nat.zero_le m.val)
    have hrev : revPrefix x m.succ - revPrefix x m.castSucc = -(x i.succ - x i.castSucc) := by
      unfold revPrefix
      have ha : (⟨τ.val - m.succ.val, by omega⟩ : Fin (N + 1)) = i.castSucc :=
        Fin.ext (by simp [m, Fin.val_castSucc]; omega)
      have hb : (⟨τ.val - m.castSucc.val, by omega⟩ : Fin (N + 1)) = i.succ :=
        Fin.ext (by simp [m, Fin.val_succ]; omega)
      rw [ha, hb]
      ring
    rw [hrev] at hpm
    rcases hpm with h1 | h2
    · right; exact h1
    · left; linarith
  · have hge_c : firstMinTime x ≤ i.castSucc := by
      have : (firstMinTime x).val < i.val + 1 := not_le.mp hi
      change (firstMinTime x).val ≤ i.val
      omega
    have hge_s : firstMinTime x ≤ i.succ := le_trans hge_c (Fin.le_of_lt i.castSucc_lt_succ)
    rw [unfoldVal_eq_formula_ge x hge_s, unfoldVal_eq_formula_ge x hge_c]
    left
    ring

/-- Lemma 2 unfolding path `U(x) : Path N`. -/
def unfoldPath {N : ℕ} (x : Path N) : Path N where
  val := unfoldVal x
  start := unfoldVal_start x
  step_bound i := by
    rcases unfoldVal_step_pm x i with h | h
    · rw [h]; exact x.step_bound i
    · rw [h, abs_neg]; exact x.step_bound i

/-- Combined unfolding returning `(U(x), spans)`. -/
def unfold {N : ℕ} (x : Path N) : Path N × List ℕ :=
  (unfoldPath x, unfoldSpans x)

/-- Helper for `undoUnfoldVal` with explicit join time `τ`. -/
def undoUnfoldAt {N : ℕ} (y : Path N) (spans : List ℕ) (τ : Fin (N + 1)) : Fin (N + 1) → ℤ :=
  let L : ℤ := (spans.sum : ℤ)
  let v : Fin (τ.val + 1) → ℤ := fun j => L - y ⟨τ.val - j.val, by omega⟩
  let u := undoReflect v 0 true 0 0 spans
  let d : ℤ := u (Fin.last τ.val)
  fun j =>
    if hj : j.val ≤ τ.val then u ⟨τ.val - j.val, by omega⟩ - d
    else y j - L - d

/-- Explicit inverse recovering `x.val` from `(y, spans)`. -/
def undoUnfoldVal {N : ℕ} (y : Path N) (spans : List ℕ) : Fin (N + 1) → ℤ :=
  match spans with
  | [] => y.val
  | _ :: _ =>
    let L : ℤ := (spans.sum : ℤ)
    let S := Finset.univ.filter (fun j : Fin (N + 1) => y j = L)
    let τ : Fin (N + 1) := if hS : S.Nonempty then S.min' hS else 0
    undoUnfoldAt y spans τ

/-! ## 3. Complete Verification of Lemma 2 Properties -/

lemma unfoldSpans_eq_reflectFrom_snd {N : ℕ} (x : Path N) :
    unfoldSpans x = (reflectFrom (revPrefix x) 0 true).2 := by
  unfold unfoldSpans
  by_cases hd : x.deficit = 0
  · rw [ite_eq_left hd]
    have hτ : firstMinTime x = 0 := firstMinTime_eq_zero_of_deficit_zero hd
    have hnotlt : ¬ (0 : Fin ((firstMinTime x).val + 1)).val < (firstMinTime x).val := by
      rw [hτ]; simp
    rw [reflectFrom, dite_eq_right hnotlt]
  · rw [ite_eq_right hd]

lemma unfoldPath_lt_L {N : ℕ} (x : Path N) {j : Fin (N + 1)} (hj : j < firstMinTime x) :
    unfoldPath x j < ((unfoldSpans x).sum : ℤ) := by
  change unfoldVal x j < _
  rw [unfoldVal_eq_formula_le x (le_of_lt hj)]
  have hspec := reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)
  have hpos_idx : (0 : Fin ((firstMinTime x).val + 1)) < ⟨(firstMinTime x).val - j.val, by omega⟩ := by
    change 0 < (firstMinTime x).val - j.val
    have : j.val < (firstMinTime x).val := hj
    omega
  have hvpos := hspec.val_pos _ hpos_idx
  omega

lemma unfoldPath_ge_L {N : ℕ} (x : Path N) {j : Fin (N + 1)} (hj : firstMinTime x ≤ j) :
    ((unfoldSpans x).sum : ℤ) ≤ unfoldPath x j := by
  change _ ≤ unfoldVal x j
  rw [unfoldVal_eq_formula_ge x hj]
  have hmin := x.minVal_le j
  rw [← x.neg_deficit_eq_minVal] at hmin
  omega

lemma unfoldPath_at_firstMinTime {N : ℕ} (x : Path N) :
    unfoldPath x (firstMinTime x) = ((unfoldSpans x).sum : ℤ) := by
  change unfoldVal x (firstMinTime x) = _
  rw [unfoldVal_eq_formula_ge x le_rfl, firstMinTime_val_eq_neg_deficit]
  ring

lemma unfoldPath_nonneg {N : ℕ} (x : Path N) (j : Fin (N + 1)) : 0 ≤ unfoldPath x j := by
  by_cases hj : j ≤ firstMinTime x
  · change 0 ≤ unfoldVal x j
    rw [unfoldVal_eq_formula_le x hj, unfoldSpans_eq_reflectFrom_snd]
    have hspec := reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)
    have hle := hspec.val_le_sum ⟨(firstMinTime x).val - j.val, by omega⟩ (Fin.zero_le _)
    omega
  · have hge := unfoldPath_ge_L x (le_of_lt (not_le.mp hj))
    have h0 : (0 : ℤ) ≤ ((unfoldSpans x).sum : ℤ) := Nat.cast_nonneg _
    omega

lemma unfoldPath_minVal_eq_zero {N : ℕ} (x : Path N) : (unfoldPath x).minVal = 0 := by
  apply le_antisymm (unfoldPath x).minVal_le_zero
  obtain ⟨i, hi⟩ := (unfoldPath x).exists_eq_minVal
  rw [← hi]
  exact unfoldPath_nonneg x i

lemma unfoldPath_le_L_of_le_firstMinTime {N : ℕ} (x : Path N) {j : Fin (N + 1)}
    (hj : j ≤ firstMinTime x) :
    unfoldPath x j ≤ ((unfoldSpans x).sum : ℤ) := by
  by_cases hlt : j < firstMinTime x
  · exact le_of_lt (unfoldPath_lt_L x hlt)
  · have heq : j = firstMinTime x := le_antisymm hj (not_lt.mp hlt)
    rw [heq, unfoldPath_at_firstMinTime]

lemma unfold_orig_prefix_bounds {N : ℕ} (x : Path N) {j : Fin (N + 1)}
    (hj : j ≤ firstMinTime x) :
    -(x.deficit : ℤ) ≤ x j ∧ x j ≤ -(x.deficit : ℤ) + ((unfoldSpans x).sum : ℤ) := by
  refine ⟨?_, ?_⟩
  · rw [x.neg_deficit_eq_minVal]; exact x.minVal_le j
  · have hspec := reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)
    have hdisp := hspec.disp_le_sum ⟨(firstMinTime x).val - j.val, by omega⟩ (Fin.zero_le _)
    rw [revPrefix_zero, sub_zero, ← unfoldSpans_eq_reflectFrom_snd] at hdisp
    simp only [dirSign, ↓reduceIte, one_mul] at hdisp
    unfold revPrefix at hdisp
    have hidx : (⟨(firstMinTime x).val - (⟨(firstMinTime x).val - j.val, by omega⟩ :
        Fin ((firstMinTime x).val + 1)).val, by omega⟩ : Fin (N + 1)) = j :=
      Fin.ext (by
        dsimp
        have : j.val ≤ (firstMinTime x).val := hj
        omega)
    rw [hidx] at hdisp
    omega

lemma unfold_sum_ge_deficit {N : ℕ} (x : Path N) : x.deficit ≤ (unfoldSpans x).sum := by
  have h := unfold_orig_prefix_bounds x (Fin.zero_le (firstMinTime x))
  rw [x.start] at h
  omega

lemma unfoldSpans_pos {N : ℕ} (x : Path N) : ∀ s ∈ unfoldSpans x, 0 < s := by
  rw [unfoldSpans_eq_reflectFrom_snd]
  exact (reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)).spans_pos

lemma unfoldSpans_strictly_decreasing {N : ℕ} (x : Path N) :
    (unfoldSpans x).IsChain (· > ·) := by
  rw [unfoldSpans_eq_reflectFrom_snd]
  exact (reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)).spans_chain

lemma unfoldSpans_le_length {N : ℕ} (x : Path N) : ∀ s ∈ unfoldSpans x, s ≤ N := by
  rw [unfoldSpans_eq_reflectFrom_snd]
  intro s hs
  have hle := reflectFrom_spans_le (revPrefix x) (revPrefix_step_bound x) 0 true
    (revPrefix_strictTail x) s hs
  have hτ : (firstMinTime x).val ≤ N := Nat.lt_succ_iff.mp (firstMinTime x).isLt
  omega

lemma unfoldPath_step_hold_iff {N : ℕ} (x : Path N) (i : Fin N) :
    (unfoldPath x).step i = .hold ↔ x.step i = .hold := by
  have hpm := unfoldVal_step_pm x i
  have h1 := (unfoldPath x).step_toInt i
  have h2 := x.step_toInt i
  have hhold_iff : ∀ st : Step, st = .hold ↔ st.toInt = 0 := by
    intro st; cases st <;> decide
  rw [hhold_iff, hhold_iff, h1, h2]
  change (unfoldVal x i.succ - unfoldVal x i.castSucc = 0) ↔ (x i.succ - x i.castSucc = 0)
  rcases hpm with h | h
  · rw [h]
  · rw [h]; omega

lemma unfoldPath_countHold {N : ℕ} (x : Path N) :
    (unfoldPath x).countHold = x.countHold := by
  unfold Path.countHold Path.countStep
  congr 1
  ext i
  simp [unfoldPath_step_hold_iff]

lemma unfoldPath_preservesCompat {N : ℕ} (x : Path N) : PreservesCompat x (unfoldPath x) := by
  intro i j hij
  by_cases hi : i < firstMinTime x <;> by_cases hj : j < firstMinTime x
  · change unfoldVal x i = unfoldVal x j at hij
    rw [unfoldVal_eq_formula_le x (le_of_lt hi), unfoldVal_eq_formula_le x (le_of_lt hj)] at hij
    have hv : (reflectFrom (revPrefix x) 0 true).1 ⟨(firstMinTime x).val - i.val, by omega⟩ =
        (reflectFrom (revPrefix x) 0 true).1 ⟨(firstMinTime x).val - j.val, by omega⟩ := by omega
    have hspec := reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)
    have hu := hspec.compat _ _ (Fin.zero_le _) (Fin.zero_le _) hv
    unfold revPrefix at hu
    have hi_idx : (⟨(firstMinTime x).val - (⟨(firstMinTime x).val - i.val, by omega⟩ :
        Fin ((firstMinTime x).val + 1)).val, by omega⟩ : Fin (N + 1)) = i :=
      Fin.ext (by dsimp; have : i.val < (firstMinTime x).val := hi; omega)
    have hj_idx : (⟨(firstMinTime x).val - (⟨(firstMinTime x).val - j.val, by omega⟩ :
        Fin ((firstMinTime x).val + 1)).val, by omega⟩ : Fin (N + 1)) = j :=
      Fin.ext (by dsimp; have : j.val < (firstMinTime x).val := hj; omega)
    rw [hi_idx, hj_idx] at hu
    omega
  · have hlt := unfoldPath_lt_L x hi
    have hge := unfoldPath_ge_L x (not_lt.mp hj)
    omega
  · have hlt := unfoldPath_lt_L x hj
    have hge := unfoldPath_ge_L x (not_lt.mp hi)
    omega
  · change unfoldVal x i = unfoldVal x j at hij
    rw [unfoldVal_eq_formula_ge x (not_lt.mp hi), unfoldVal_eq_formula_ge x (not_lt.mp hj)] at hij
    omega

lemma unfoldPath_displacement_gain {N : ℕ} (x : Path N) :
    unfoldPath x (Fin.last N) = x (Fin.last N) + ((unfoldSpans x).sum : ℤ) + (x.deficit : ℤ) := by
  change unfoldVal x (Fin.last N) = _
  rw [unfoldVal_eq_formula_ge x (Fin.le_last _)]
  ring

lemma unfoldPath_height_le {N : ℕ} (x : Path N) :
    (unfoldPath x).height ≤ x.height + ((unfoldSpans x).sum : ℤ) := by
  unfold Path.height
  rw [unfoldPath_minVal_eq_zero, sub_zero]
  obtain ⟨j, hj⟩ := (unfoldPath x).exists_eq_maxVal
  rw [← hj]
  by_cases hle : j ≤ firstMinTime x
  · have h1 := unfoldPath_le_L_of_le_firstMinTime x hle
    have h2 : 0 ≤ x.maxVal - x.minVal := x.height_nonneg
    linarith
  · change unfoldVal x j ≤ x.maxVal - x.minVal + ((unfoldSpans x).sum : ℤ)
    rw [unfoldVal_eq_formula_ge x (le_of_lt (not_le.mp hle)), x.deficit_eq_neg_minVal]
    have hmax := x.le_maxVal j
    linarith

/-- Exact inverse recovery of `x` from `(U(x), unfoldSpans x)`. -/
lemma undoUnfoldVal_unfold {N : ℕ} (x : Path N) :
    undoUnfoldVal (unfoldPath x) (unfoldSpans x) = x.val := by
  by_cases hd : x.deficit = 0
  · have hnil : unfoldSpans x = [] := by unfold unfoldSpans; rw [ite_eq_left hd]
    rw [hnil]
    change (unfoldPath x).val = x.val
    change unfoldVal x = x.val
    unfold unfoldVal
    rw [ite_eq_left hd]
  · have hpos_d : 0 < x.deficit := Nat.pos_of_ne_zero hd
    have hsum_pos : 0 < (unfoldSpans x).sum := lt_of_lt_of_le hpos_d (unfold_sum_ge_deficit x)
    cases hsp : unfoldSpans x with
    | nil =>
      rw [hsp] at hsum_pos
      simp at hsum_pos
    | cons h1 rest =>
      unfold undoUnfoldVal
      dsimp only
      set L : ℤ := (((h1 :: rest).sum : ℕ) : ℤ)
      set S := Finset.univ.filter (fun j : Fin (N + 1) => unfoldPath x j = L)
      have hL_eq : L = ((unfoldSpans x).sum : ℤ) := by rw [hsp]
      have hτ_mem : firstMinTime x ∈ S := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [unfoldPath_at_firstMinTime, ← hL_eq]⟩
      have hS_ne : S.Nonempty := ⟨firstMinTime x, hτ_mem⟩
      have hS_min : S.min' hS_ne = firstMinTime x := by
        apply le_antisymm
        · exact Finset.min'_le S (firstMinTime x) hτ_mem
        · refine Finset.le_min' S hS_ne (firstMinTime x) fun j hj => ?_
          have hjeq : unfoldPath x j = L := (Finset.mem_filter.mp hj).2
          by_contra hnot
          have hlt := unfoldPath_lt_L x (not_le.mp hnot)
          omega
      rw [dite_eq_left hS_ne, hS_min]
      unfold undoUnfoldAt
      dsimp only
      set τ := firstMinTime x
      set v : Fin (τ.val + 1) → ℤ := fun j => L - unfoldPath x ⟨τ.val - j.val, by omega⟩
      have hv_eq : ∀ j : Fin (τ.val + 1), 0 ≤ j →
          v j = 0 + (reflectFrom (revPrefix x) 0 true).1 j := by
        intro j _
        rw [zero_add]
        dsimp only [v]
        change L - unfoldVal x ⟨τ.val - j.val, by omega⟩ = _
        have hle : (⟨τ.val - j.val, by omega⟩ : Fin (N + 1)) ≤ τ := by
          change τ.val - j.val ≤ τ.val; omega
        rw [unfoldVal_eq_formula_le x hle, ← hL_eq]
        have hidx : (⟨τ.val - (⟨τ.val - j.val, by omega⟩ : Fin (N + 1)).val, by omega⟩ :
            Fin (τ.val + 1)) = j :=
          Fin.ext (by
            dsimp
            have hjle : j.val ≤ τ.val := Nat.lt_succ_iff.mp j.isLt
            omega)
        rw [hidx]
        ring
      have hspec := reflectFrom_spec (revPrefix x) 0 true (revPrefix_strictTail x)
      have hsp_eq : (reflectFrom (revPrefix x) 0 true).2 = h1 :: rest := by
        rw [← unfoldSpans_eq_reflectFrom_snd, hsp]
      have hundo : ∀ j : Fin (τ.val + 1),
          undoReflect v 0 true 0 0 (h1 :: rest) j = revPrefix x j := by
        intro j
        have h := hspec.undo v 0 hv_eq j (Fin.zero_le j)
        rw [revPrefix_zero, hsp_eq] at h
        exact h
      have hd_eq : undoReflect v 0 true 0 0 (h1 :: rest) (Fin.last τ.val) = (x.deficit : ℤ) := by
        rw [hundo, revPrefix_last]
      funext j
      rw [hd_eq]
      by_cases hle : j.val ≤ τ.val
      · rw [dite_eq_left hle, hundo]
        unfold revPrefix
        have hidx : (⟨τ.val - (⟨τ.val - j.val, by omega⟩ : Fin (τ.val + 1)).val, by omega⟩ :
            Fin (N + 1)) = j :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        ring
      · rw [dite_eq_right hle]
        change unfoldVal x j - L - (x.deficit : ℤ) = x j
        have hge : τ ≤ j := by
          change τ.val ≤ j.val; omega
        rw [unfoldVal_eq_formula_ge x hge, ← hL_eq]
        ring

lemma unfold_injective {N : ℕ} : Function.Injective (@unfold N) := by
  intro x₁ x₂ heq
  have h1 : unfoldPath x₁ = unfoldPath x₂ := congrArg Prod.fst heq
  have h2 : unfoldSpans x₁ = unfoldSpans x₂ := congrArg Prod.snd heq
  apply Path.ext
  calc x₁.val = undoUnfoldVal (unfoldPath x₁) (unfoldSpans x₁) := (undoUnfoldVal_unfold x₁).symm
    _ = undoUnfoldVal (unfoldPath x₂) (unfoldSpans x₂) := by rw [h1, h2]
    _ = x₂.val := undoUnfoldVal_unfold x₂

/-- **Lemma 2 (`RESULT.md`, Section "Unfolding at the first minimum")**:
Complete bundled statement of the Hammersley-Welsh unfolding at the first minimum. -/
theorem lemma2_unfolding {N : ℕ} (x : Path N) :
    let y := (unfold x).1
    let spans := (unfold x).2
    (∀ j : Fin (N + 1), 0 ≤ y j) ∧
    y.countHold = x.countHold ∧
    PreservesCompat x y ∧
    (∀ s ∈ spans, 0 < s) ∧
    spans.IsChain (· > ·) ∧
    x.deficit ≤ spans.sum ∧
    undoUnfoldVal y spans = x.val ∧
    y (Fin.last N) = x (Fin.last N) + (spans.sum : ℤ) + (x.deficit : ℤ) ∧
    y.height ≤ x.height + (spans.sum : ℤ) :=
  ⟨unfoldPath_nonneg x,
   unfoldPath_countHold x,
   unfoldPath_preservesCompat x,
   unfoldSpans_pos x,
   unfoldSpans_strictly_decreasing x,
   unfold_sum_ge_deficit x,
   undoUnfoldVal_unfold x,
   unfoldPath_displacement_gain x,
   unfoldPath_height_le x⟩

end BlachereScenery
