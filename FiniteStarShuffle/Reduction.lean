module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
The finite-star shuffle reduction for Amarilli and Paperman, Conjecture 3.10.
AI assistance: OpenAI Codex (GPT-6), December 2026.
-/
@[expose] public section

namespace FiniteStarShuffle

open scoped BigOperators

variable {α ι : Type*}

def copies (w : List α) (n : ℕ) : List α := (List.replicate n w).flatten

@[simp] theorem copies_zero (w : List α) : copies w 0 = [] := rfl
@[simp] theorem copies_succ (w : List α) (n : ℕ) :
    copies w (n + 1) = w ++ copies w n := by simp [copies, List.replicate_succ]

theorem copies_add (w : List α) (m n : ℕ) :
    copies w (m + n) = copies w m ++ copies w n := by
  induction m with
  | zero => simp
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega, copies_succ, ih, copies_succ,
      List.append_assoc]

@[simp] theorem copies_length (w : List α) (n : ℕ) :
    (copies w n).length = n * w.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.add_mul, Nat.add_comm]

@[simp] theorem copies_map (f : α → ι) (w : List α) (n : ℕ) :
    (copies w n).map f = copies (w.map f) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

def Star (F : Finset (List α)) (w : List α) : Prop :=
  ∃ ws : List (List α), (∀ u ∈ ws, u ∈ F) ∧ ws.flatten = w

theorem star_nil (F : Finset (List α)) : Star F [] := ⟨[], by simp, rfl⟩

theorem star_append {F : Finset (List α)} {s t : List α} (hs : Star F s) (ht : Star F t) :
    Star F (s ++ t) := by
  obtain ⟨ss, hs, rfl⟩ := hs
  obtain ⟨ts, ht, rfl⟩ := ht
  exact ⟨ss ++ ts, by intro u hu; simp only [List.mem_append] at hu; exact hu.elim (hs u) (ht u),
    by simp⟩

theorem star_copies {F : Finset (List α)} {u : List α} (hu : u ∈ F) (n : ℕ) :
    Star F (copies u n) :=
  ⟨List.replicate n u, by
    intro w hw
    rw [(List.mem_replicate.mp hw).2]
    exact hu, rfl⟩

def score (weight : α → ℤ) (w : List α) : ℤ := (w.map weight).sum

@[simp] theorem score_nil (weight : α → ℤ) : score weight [] = 0 := rfl
@[simp] theorem score_cons (weight : α → ℤ) (a : α) (w : List α) :
    score weight (a :: w) = weight a + score weight w := rfl
@[simp] theorem score_append (weight : α → ℤ) (s t : List α) :
    score weight (s ++ t) = score weight s + score weight t := by simp [score]
@[simp] theorem score_copies (weight : α → ℤ) (w : List α) (n : ℕ) :
    score weight (copies w n) = (n : ℤ) * score weight w := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, add_mul, add_comm]

theorem score_eq_length {weight : α → ℤ} {w : List α} {c : ℤ}
    (h : ∀ l ∈ w, weight l = c) : score weight w = w.length * c := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [score_cons, h a (by simp), ih (fun l hl => h l (by simp [hl]))]
    simp [add_mul, add_comm]

theorem bounded_prefix {F : Finset (List α)} {weight : α → ℤ} {M : ℤ}
    (hM : 0 ≤ M) (hgen : ∀ u ∈ F, score weight u ≤ 0)
    (hpre : ∀ u ∈ F, score weight u = 0 → ∀ t, t <+: u → |score weight t| ≤ M)
    {w : List α} (hw : Star F w) (hz : score weight w = 0) {t : List α} (ht : t <+: w) :
    |score weight t| ≤ M := by
  have nonpos (ws : List (List α)) (h : ∀ z ∈ ws, z ∈ F) : score weight ws.flatten ≤ 0 := by
    induction ws with
    | nil => simp
    | cons u us ih =>
      have hu := hgen u (h u (by simp))
      have hs := ih (fun z hz => h z (by simp [hz]))
      simp only [List.flatten_cons, score_append]
      omega
  obtain ⟨ws, hws, rfl⟩ := hw
  induction ws generalizing t with
  | nil =>
    have : t = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ht.length_le)
    simpa [this] using hM
  | cons u us ih =>
    have hu := hws u (by simp)
    have hs : ∀ z ∈ us, z ∈ F := fun z hz => hws z (by simp [hz])
    have hn := hgen u hu
    have hn' := nonpos us hs
    simp only [List.flatten_cons, score_append] at hz
    have hu0 : score weight u = 0 := by omega
    have hs0 : score weight us.flatten = 0 := by omega
    change t <+: u ++ us.flatten at ht
    by_cases hlen : t.length ≤ u.length
    · exact hpre u hu hu0 t (List.prefix_of_prefix_length_le ht (List.prefix_append _ _) hlen)
    · have hp : u <+: t := List.prefix_of_prefix_length_le (List.prefix_append _ _) ht (by omega)
      obtain ⟨r, hr⟩ := hp
      subst t
      have hr' : r <+: us.flatten := (List.prefix_append_right_inj u).mp ht
      simpa [hu0] using ih hs hs0 hr'

section Trace
variable [DecidableEq ι]

def row (j : ι) (t : List (ι × α)) : List α :=
  t.filterMap (fun x => if x.1 = j then some x.2 else none)

def output (t : List (ι × α)) : List α := t.map Prod.snd

omit [DecidableEq ι] in
@[simp] theorem output_append (s t : List (ι × α)) :
    output (s ++ t) = output s ++ output t := by simp [output]

omit [DecidableEq ι] in
@[simp] theorem output_copies (t : List (ι × α)) (n : ℕ) :
    output (copies t n) = copies (output t) n := copies_map Prod.snd t n

def CSh (F : Finset (List α)) (words : ι → List α) : Prop :=
  ∃ t : List (ι × α), (∀ j, row j t = words j) ∧ Star F (output t)

@[simp] theorem row_nil (j : ι) : row j ([] : List (ι × α)) = [] := rfl
@[simp] theorem row_append (j : ι) (s t : List (ι × α)) :
    row j (s ++ t) = row j s ++ row j t := by simp [row]

theorem row_prefix (j : ι) {s t : List (ι × α)} (h : s <+: t) : row j s <+: row j t := by
  obtain ⟨r, rfl⟩ := h
  simp

@[simp] theorem row_copies (j : ι) (s : List (ι × α)) (n : ℕ) :
    row j (copies s n) = copies (row j s) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

theorem row_cons (j : ι) (z : ι × α) (t : List (ι × α)) :
    row j (z :: t) = if z.1 = j then z.2 :: row j t else row j t := by
  by_cases h : z.1 = j <;> simp [row, h]

theorem row_take_mono (j : ι) (t : List (ι × α)) :
    Monotone (fun k => (row j (t.take k)).length) :=
  fun _ _ h => (row_prefix j (List.take_prefix_take_left h)).length_le

theorem take_row (j : ι) (t : List (ι × α)) (k : ℕ) :
    row j (t.take k) = (row j t).take (row j (t.take k)).length :=
  List.prefix_iff_eq_take.mp (row_prefix j (List.take_prefix _ _))

theorem exists_row_cut (j : ι) (t : List (ι × α)) (n : ℕ)
    (hn : n ≤ (row j t).length) : ∃ k, (row j (t.take k)).length = n := by
  induction t generalizing n with
  | nil => exact ⟨0, by simpa using (Nat.eq_zero_of_le_zero hn).symm⟩
  | cons z t ih =>
    cases n with
    | zero => exact ⟨0, rfl⟩
    | succ n =>
      by_cases hj : z.1 = j
      · simp [row_cons, hj] at hn
        obtain ⟨k, hk⟩ := ih n hn
        exact ⟨k + 1, by simp [List.take_succ_cons, row_cons, hj, hk]⟩
      · simp [row_cons, hj] at hn
        obtain ⟨k, hk⟩ := ih (n + 1) hn
        exact ⟨k + 1, by simp [List.take_succ_cons, row_cons, hj, hk]⟩

theorem score_output_sum [Fintype ι] (weight : α → ℤ) (t : List (ι × α)) :
    score weight (output t) = ∑ j : ι, score weight (row j t) := by
  induction t with
  | nil => simp [output]
  | cons z t ih =>
    change weight z.2 + score weight (output t) = _
    rw [ih]
    simp only [row_cons]
    have h (j : ι) :
        score weight (if z.1 = j then z.2 :: row j t else row j t) =
          (if z.1 = j then weight z.2 else 0) + score weight (row j t) := by
      by_cases hj : z.1 = j <;> simp [hj]
    simp only [h, Finset.sum_add_distrib]
    congr 1
    simp [eq_comm]

end Trace

section Partition
variable [Fintype ι]

def Packs (x : ι → ℕ) (m T : ℕ) : Prop :=
  ∃ bin : ι → Fin m, ∀ k, (∑ j with bin j = k, x j) = T

theorem packs_of_disjoint_lower (x : ι → ℕ) (m T : ℕ)
    (hx : ∀ j, 0 < x j) (htotal : ∑ j, x j = m * T)
    (good : Fin m → ι → Prop) [DecidableRel good]
    (disjoint : ∀ j k l, good k j → good l j → k = l)
    (lower : ∀ k, T ≤ ∑ j with good k j, x j) : Packs x m T := by
  let slot (k : Fin m) (j : ι) := if good k j then x j else 0
  have slotSum (k : Fin m) : (∑ j, slot k j) = ∑ j with good k j, x j := by
    simp [slot, Finset.sum_filter]
  have atMost (j : ι) : (∑ k, slot k j) ≤ x j := by
    by_cases h : ∃ k, good k j
    · obtain ⟨k, hk⟩ := h
      rw [Finset.sum_eq_single k]
      · simp [slot, hk]
      · intro l _ hl
        simp [slot, show ¬ good l j from fun h' => hl (disjoint j l k h' hk)]
      · simp
    · simp [slot, show ∀ k, ¬ good k j from fun k hk => h ⟨k, hk⟩]
  have across : m * T ≤ ∑ k, ∑ j, slot k j := by
    calc
      m * T = ∑ _ : Fin m, T := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => by simpa only [slotSum] using lower k
  have down : (∑ k, ∑ j, slot k j) ≤ m * T := by
    rw [Finset.sum_comm, ← htotal]
    exact Finset.sum_le_sum fun j _ => atMost j
  have existsLabel (j : ι) : ∃ k, good k j := by
    classical
    by_contra h
    have hz : (∑ k, slot k j) = 0 := by
      simp [slot, show ∀ k, ¬ good k j from fun k hk => h ⟨k, hk⟩]
    have hlt : (∑ j, ∑ k, slot k j) < ∑ j, x j := by
      exact Finset.sum_lt_sum (fun j _ => atMost j) ⟨j, Finset.mem_univ _, hz ▸ hx j⟩
    rw [← Finset.sum_comm, htotal] at hlt
    omega
  choose bin hb using existsLabel
  have bin_iff (k : Fin m) (j : ι) : bin j = k ↔ good k j :=
    ⟨fun h => h ▸ hb j, fun h => disjoint j (bin j) k (hb j) h⟩
  refine ⟨bin, fun k => ?_⟩
  simp only [bin_iff, ← slotSum]
  by_contra! h
  have hl (k : Fin m) : T ≤ ∑ j, slot k j := by rw [slotSum]; exact lower k
  have hlt : (∑ _ : Fin m, T) < ∑ k, ∑ j, slot k j :=
    Finset.sum_lt_sum (fun k _ => hl k) ⟨k, Finset.mem_univ _, by have := hl k; omega⟩
  simp at hlt
  omega

theorem bin_lower (x : ι → ℕ) (active : ι → Prop) [DecidablePred active]
    (T : ℕ) (M C : ℤ) (hM : 0 ≤ M) (hC : (Fintype.card ι + 1 : ℤ) * M < C)
    (z : ι → ℤ) (mid : C * T - M ≤ ∑ j, z j)
    (on : ∀ j, active j → z j ≤ C * x j)
    (off : ∀ j, ¬ active j → z j ≤ M) :
    T ≤ ∑ j with active j, x j := by
  have hpos : 0 < C := lt_of_le_of_lt (by positivity) hC
  have bound : (∑ j, z j) ≤ C * (∑ j with active j, x j : ℕ) + Fintype.card ι * M := by
    push_cast
    rw [Finset.mul_sum]
    calc
      (∑ j, z j) ≤ ∑ j, ((if active j then C * (x j : ℤ) else 0) + M) := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : active j
        · simp only [hj, ite_true]
          have := on j hj
          omega
        · simp only [hj, ite_false, zero_add]
          exact off j hj
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_filter]
  let n := ∑ j with active j, x j
  by_contra! hn
  have hstep : C * (n + 1 : ℤ) ≤ C * T := by
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hpos.le
  rw [mul_add, mul_one] at hstep
  have hbig : (Fintype.card ι : ℤ) * M + M < C := by simpa [add_mul] using hC
  change _ ≤ C * (n : ℤ) + _ at bound
  omega

end Partition

section Words
variable [DecidableEq α]

def aPart (a : α) (w : List α) : List α := w.filter (· == a)
def other (a : α) (w : List α) : List α := w.filter (· != a)

theorem aPart_replicate (a : α) (u : List α) :
    aPart a u = List.replicate (aPart a u).length a := by
  induction u with
  | nil => simp [aPart]
  | cons b u ih =>
    by_cases h : b = a
    · subst b
      simp only [aPart, List.filter_cons, beq_self_eq_true, List.length_cons, ite_true] at ih ⊢
      rw [List.replicate_succ]
      exact congrArg (List.cons a) ih
    · simpa [aPart, h] using ih

omit [DecidableEq α] in
theorem copies_replicate (a : α) (m n : ℕ) :
    copies (List.replicate n a) m = List.replicate (m * n) a := by simp [copies]

def weight (a : α) (P Q : ℕ) (b : α) : ℤ := if b = a then Q else -(P : ℤ)

theorem score_aPart (a : α) (P Q : ℕ) (u : List α) :
    score (weight a P Q) (aPart a u) = (aPart a u).length * Q := by
  apply score_eq_length
  intro b hb
  have : b = a := by simpa [aPart] using (List.mem_filter.mp hb).2
  simp [weight, this]

theorem score_other (a : α) (P Q : ℕ) (u : List α) :
    score (weight a P Q) (other a u) = (other a u).length * -(P : ℤ) := by
  apply score_eq_length
  intro b hb
  have : b ≠ a := by simpa [other] using (List.mem_filter.mp hb).2
  simp [weight, this]

theorem score_split (a : α) (P Q : ℕ) (u : List α) :
    score (weight a P Q) u = (aPart a u).length * (Q : ℤ) - (other a u).length * P := by
  have split : score (weight a P Q) u =
      score (weight a P Q) (aPart a u) + score (weight a P Q) (other a u) := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      by_cases h : b = a <;> simp [aPart, other, h, ih, add_left_comm, add_assoc]
  rw [split, score_aPart, score_other, mul_neg, sub_eq_add_neg]

def firstHalf (a : α) (u : List α) (n : ℕ) : List α := copies (other a u) n
def secondHalf (a : α) (u : List α) (n : ℕ) : List α := copies (aPart a u) n

def filler (a : α) (u : List α) (S m T : ℕ) : List α :=
  copies (firstHalf a u (S*T) ++ secondHalf a u (S*T)) m

def job (a : α) (u : List α) (S x : ℕ) : List α :=
  secondHalf a u (S*x) ++ firstHalf a u (S*x)

def instanceWords (a : α) (u : List α) (S m T : ℕ) (x : ι → ℕ) :
    Option ι → List α
  | none => filler a u S m T
  | some j => job a u S (x j)

variable [DecidableEq ι] [Fintype ι]

def route (a : α) (u : List α) (first second : Option ι) : List (Option ι × α) :=
  u.map fun b => (if b = a then first else second, b)

omit [DecidableEq ι] [Fintype ι] in
@[simp] theorem output_route (a : α) (u : List α) (first second : Option ι) :
    output (route a u first second) = u := by simp [output, route, Function.comp_def]

omit [Fintype ι] in
theorem row_route (a : α) (u : List α) (first second key : Option ι) (h : first ≠ second) :
    row key (route a u first second) =
      if first = key then aPart a u else if second = key then other a u else [] := by
  induction u with
  | nil => simp only [route, List.map_nil, row_nil, aPart, other, List.filter_nil]; split <;> simp
  | cons b u ih =>
    by_cases h1 : first = key <;> by_cases h2 : second = key <;> by_cases hab : b = a
    all_goals first
      | exact (h (h1.trans h2.symm)).elim
      | change row key ((if b = a then first else second, b) :: route a u first second) = _
        simp [row_cons, aPart, other, hab, h1, h2] at ih ⊢
        assumption

def phase (a : α) (u : List α) (S : ℕ) (x : ι → ℕ) (second : Bool) (items : List ι) :
    List (Option ι × α) :=
  items.flatMap fun i =>
    copies (if second then route a u none (some i) else route a u (some i) none) (S*x i)

omit [DecidableEq ι] [Fintype ι] in
theorem phase_cons (a : α) (u : List α) (S : ℕ) (x : ι → ℕ)
    (second : Bool) (i : ι) (items : List ι) :
    phase a u S x second (i :: items) =
      copies (if second then route a u none (some i) else route a u (some i) none) (S*x i) ++
        phase a u S x second items := rfl

omit [Fintype ι] in
theorem phase_filler (a : α) (u : List α) (S : ℕ) (x : ι → ℕ) (second : Bool) (items : List ι) :
    row none (phase a u S x second items) =
      copies (if second then aPart a u else other a u) (S * (items.map x).sum) := by
  induction items with
  | nil => simp [phase]
  | cons i items ih =>
    cases second <;> simp [phase_cons, row_route, ih, Nat.mul_add, copies_add]

omit [DecidableEq α] in
theorem copies_nil_word (n : ℕ) : copies ([] : List α) n = [] := by simp [copies]

omit [Fintype ι] in
theorem phase_job (a : α) (u : List α) (S : ℕ) (x : ι → ℕ) (second : Bool)
    (items : List ι) (hn : items.Nodup) (j : ι) :
    row (some j) (phase a u S x second items) =
      if j ∈ items then copies (if second then other a u else aPart a u) (S*x j) else [] := by
  induction items with
  | nil => simp [phase]
  | cons i items ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hj : i = j
    · subst i
      cases second <;> simp [phase_cons, row_route, ih hn'.2, hn'.1]
    · cases second <;>
        simp [phase_cons, row_route, ih hn'.2, hj, Ne.symm hj, copies_nil_word]

omit [DecidableEq ι] [Fintype ι] in
theorem phase_star {F : Finset (List α)} (a : α) {u : List α} (hu : u ∈ F) (S : ℕ)
    (x : ι → ℕ) (second : Bool) (items : List ι) : Star F (output (phase a u S x second items)) := by
  induction items with
  | nil => simpa [phase, output] using star_nil F
  | cons i items ih =>
    rw [phase_cons, output_append, output_copies]
    apply star_append _ ih
    cases second <;> simpa only [Bool.false_eq_true, ite_false, ite_true, output_route] using
      star_copies hu (S*x i)

theorem reduction_complete {F : Finset (List α)} (a : α) {u : List α} (hu : u ∈ F)
    (S m T : ℕ) (x : ι → ℕ) (hp : Packs x m T) :
    CSh F (instanceWords a u S m T x) := by
  obtain ⟨bin, hs⟩ := hp
  let bag (k : Fin m) := (Finset.univ.filter fun j => bin j = k).toList
  let block (k : Fin m) := phase a u S x false (bag k) ++ phase a u S x true (bag k)
  have bagMem (k : Fin m) (j : ι) : j ∈ bag k ↔ bin j = k := by simp [bag]
  have bagSum (k : Fin m) : ((bag k).map x).sum = T := by
    simpa [bag, Finset.sum_toList] using hs k
  have blockFiller (k : Fin m) :
      row none (block k) = firstHalf a u (S*T) ++ secondHalf a u (S*T) := by
    simp [block, phase_filler, bagSum, firstHalf, secondHalf]
  have blockJob (k : Fin m) (j : ι) :
      row (some j) (block k) = if bin j = k then job a u S (x j) else [] := by
    by_cases h : bin j = k <;>
      simp [block, phase_job, show (bag k).Nodup from Finset.nodup_toList _, bagMem, h,
        job, firstHalf, secondHalf]
  have allFiller (ks : List (Fin m)) :
      row none (ks.flatMap block) =
        copies (firstHalf a u (S*T) ++ secondHalf a u (S*T)) ks.length := by
    induction ks with
    | nil => simp
    | cons k ks ih => simp [blockFiller, ih]
  have allJob (ks : List (Fin m)) (h : ks.Nodup) (j : ι) :
      row (some j) (ks.flatMap block) = if bin j ∈ ks then job a u S (x j) else [] := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      have hn := List.nodup_cons.mp h
      by_cases hj : bin j = k
      · simp [hj, hn.1, blockJob, ih hn.2]
      · simp [hj, blockJob, ih hn.2]
  have allStar (ks : List (Fin m)) : Star F (output (ks.flatMap block)) := by
    induction ks with
    | nil => exact star_nil F
    | cons k ks ih =>
      rw [List.flatMap_cons, output_append, show block k = _ from rfl, output_append]
      exact star_append (star_append (phase_star a hu S x false _) (phase_star a hu S x true _)) ih
  refine ⟨(List.finRange m).flatMap block, ?_, allStar _⟩
  intro j
  cases j with
  | none => simpa [instanceWords, filler] using allFiller (List.finRange m)
  | some j => simpa [instanceWords] using allJob (List.finRange m) (List.nodup_finRange m) j

end Words

section Soundness
variable [DecidableEq α]

def letterWeight (a : α) (u : List α) : α → ℤ :=
  weight a (aPart a u).length (other a u).length

def capacity (a : α) (u : List α) (S : ℕ) : ℤ :=
  (aPart a u).length * ((other a u).length : ℤ) * S

@[simp] theorem score_first (a : α) (u : List α) (S n : ℕ) :
    score (letterWeight a u) (firstHalf a u (S*n)) = - (capacity a u S * n) := by
  simp [letterWeight, capacity, firstHalf, score_other, Nat.cast_mul]
  ring

@[simp] theorem score_second (a : α) (u : List α) (S n : ℕ) :
    score (letterWeight a u) (secondHalf a u (S*n)) = capacity a u S * n := by
  simp [letterWeight, capacity, secondHalf, score_aPart, Nat.cast_mul]
  ring

theorem member_first {a : α} {u : List α} {n : ℕ} {b : α}
    (h : b ∈ firstHalf a u n) : b ≠ a := by
  simp only [firstHalf, copies, List.mem_flatten] at h
  obtain ⟨v, hv, hb⟩ := h
  rw [(List.mem_replicate.mp hv).2] at hb
  simpa [other] using (List.mem_filter.mp hb).2

theorem member_second {a : α} {u : List α} {n : ℕ} {b : α}
    (h : b ∈ secondHalf a u n) : b = a := by
  simp only [secondHalf, copies, List.mem_flatten] at h
  obtain ⟨v, hv, hb⟩ := h
  rw [(List.mem_replicate.mp hv).2] at hb
  simpa [aPart] using (List.mem_filter.mp hb).2

theorem job_prefix_score (a : α) (u : List α) (S x n : ℕ) (hn : n ≤ (job a u S x).length) :
    let k := (secondHalf a u (S*x)).length
    score (letterWeight a u) ((job a u S x).take n) =
      (min n k : ℕ) * ((other a u).length : ℤ) -
      (n-k : ℕ) * ((aPart a u).length : ℤ) := by
  dsimp only
  unfold job
  rw [List.take_append, score_append,
    score_eq_length (c := (other a u).length),
    score_eq_length (c := -((aPart a u).length : ℤ))]
  · have htail :
        n - (secondHalf a u (S*x)).length ≤ (firstHalf a u (S*x)).length := by
      simp only [job, List.length_append] at hn
      omega
    simp [List.length_take, min_eq_left htail]
    ring
  · intro b hb
    simp [letterWeight, weight, member_first (List.mem_of_mem_take hb)]
  · intro b hb
    simp [letterWeight, weight, member_second (List.mem_of_mem_take hb)]

theorem job_profile (a : α) (u : List α) (S x : ℕ) :
    let k := (secondHalf a u (S*x)).length
    let N := (job a u S x).length
    let z := fun n => score (letterWeight a u) ((job a u S x).take n)
    (∀ n ≤ N, 0 ≤ z n ∧ z n ≤ capacity a u S * x) ∧
    (∀ i j, i ≤ j → j ≤ k → j ≤ N → z i ≤ z j) ∧
    (∀ i j, k ≤ i → i ≤ j → j ≤ N → z j ≤ z i) := by
  dsimp only
  let k := (secondHalf a u (S*x)).length
  let N := (job a u S x).length
  let P := (aPart a u).length
  let Q := (other a u).length
  let z := fun n => score (letterWeight a u) ((job a u S x).take n)
  have f (i : ℕ) (hi : i ≤ N) : z i = (min i k : ℕ) * (Q : ℤ) - (i-k : ℕ) * (P : ℤ) :=
    job_prefix_score a u S x i hi
  have peak : (k : ℤ) * Q = capacity a u S * x := by
    simp [k, Q, secondHalf, capacity, Nat.cast_mul]
    ring
  have final : (N - k : ℕ) * (P : ℤ) = capacity a u S * x := by
    have hh : N - k = (firstHalf a u (S*x)).length := by simp [N, job, k]
    simp [hh, P, firstHalf, capacity, Nat.cast_mul]
    ring
  have monoTail (i j : ℕ) (h : i ≤ j) :
      (i-k : ℕ) * (P : ℤ) ≤ (j-k : ℕ) * (P : ℤ) := by
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le_sub_right h k) (by positivity)
  have monoHead (i j : ℕ) (h : i ≤ j) :
      (i : ℤ) * Q ≤ (j : ℤ) * Q :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  change (∀ n ≤ N, 0 ≤ z n ∧ z n ≤ capacity a u S * x) ∧
    (∀ i j, i ≤ j → j ≤ k → j ≤ N → z i ≤ z j) ∧
    (∀ i j, k ≤ i → i ≤ j → j ≤ N → z j ≤ z i)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [f n hn]
    by_cases h : n ≤ k
    · have hle := monoHead n k h
      rw [peak] at hle
      simpa [min_eq_left h, Nat.sub_eq_zero_of_le h] using
        (show 0 ≤ (n : ℤ) * Q ∧ (n : ℤ) * Q ≤ capacity a u S * x from ⟨by positivity, hle⟩)
    · have hle := monoTail n N hn
      rw [final] at hle
      rw [min_eq_right (by omega), peak]
      have hnon : 0 ≤ (n-k : ℕ) * (P : ℤ) := by positivity
      omega
  · intro i j hij hjk hj
    rw [f i (hij.trans hj), f j hj]
    have hik := hij.trans hjk
    simpa [min_eq_left hik, min_eq_left hjk, Nat.sub_eq_zero_of_le hik, Nat.sub_eq_zero_of_le hjk]
      using monoHead i j hij
  · intro i j hki hij hj
    rw [f i (hij.trans hj), f j hj, min_eq_right hki, min_eq_right (hki.trans hij)]
    have := monoTail i j hij
    omega

end Soundness

section ShuffleSoundness
variable [DecidableEq α] [DecidableEq ι] [Fintype ι]

theorem reduction_sound {F : Finset (List α)} (a : α) (u : List α)
    (S m T : ℕ) (x : ι → ℕ) (hT : 0 < T)
    (hP : 0 < (aPart a u).length) (hQ : 0 < (other a u).length)
    (hx : ∀ j, 0 < x j) (htotal : ∑ j, x j = m * T)
    (M : ℤ) (hM : 0 ≤ M) (hC : (Fintype.card ι + 1 : ℤ) * M < capacity a u S)
    (hgen : ∀ v ∈ F, score (letterWeight a u) v ≤ 0)
    (hpre : ∀ v ∈ F, score (letterWeight a u) v = 0 →
      ∀ p, p <+: v → |score (letterWeight a u) p| ≤ M)
    (hp : CSh F (instanceWords a u S m T x)) : Packs x m T := by
  obtain ⟨t, hrows, hstar⟩ := hp
  let L := firstHalf a u (S*T)
  let R := secondHalf a u (S*T)
  let W := letterWeight a u
  let C := capacity a u S
  have Cpos : 0 < C := lt_of_le_of_lt (by positivity) hC
  have Spos : 0 < S := by
    by_contra! h
    have hz : S = 0 := by omega
    simp [C, capacity, hz] at Cpos
  have full : row none t = copies (L ++ R) m := hrows none
  have jobRow (j : ι) : row (some j) t = job a u S (x j) := hrows (some j)
  let used (j : Option ι) (k : ℕ) := (row j (t.take k)).length
  have usedMono (j : Option ι) : Monotone (used j) := row_take_mono j t
  have cut (w : List α) (hw : w <+: row none t) : ∃ k, row none (t.take k) = w := by
    obtain ⟨k, hk⟩ := exists_row_cut none t w.length hw.length_le
    exact ⟨k, by rw [take_row, hk, ← List.prefix_iff_eq_take.mp hw]⟩
  have bounds (k : Fin (m+1)) : ∃ s, row none (t.take s) = copies (L ++ R) k := by
    apply cut
    have he : copies (L ++ R) m =
        copies (L ++ R) k ++ copies (L ++ R) (m-k.val) := by
      conv_lhs => rw [← Nat.add_sub_of_le (show k.val ≤ m by omega), copies_add]
    rw [full, he]
    exact List.prefix_append _ _
  have mids (k : Fin m) : ∃ s, row none (t.take s) = copies (L ++ R) k ++ L := by
    apply cut
    have he : copies (L ++ R) m =
        copies (L ++ R) k ++ L ++ (R ++ copies (L ++ R) (m-(k+1))) := by
      conv_lhs => rw [← Nat.add_sub_of_le (show k.val+1 ≤ m by omega), copies_add, copies_add]
      simp [List.append_assoc]
    rw [full, he]
    exact List.prefix_append _ _
  choose boundary hb using bounds
  choose middle hm using mids
  let start (k : Fin m) := boundary ⟨k.val, by omega⟩
  let stop (k : Fin m) := boundary ⟨k.val+1, by omega⟩
  have strictBefore (i j : ℕ) (h : used none i < used none j) : i < j := by
    by_contra! hn
    have := usedMono none hn
    omega
  have Lpos : 0 < L.length := by simpa [L, firstHalf] using Nat.mul_pos (Nat.mul_pos Spos hT) hQ
  have Rpos : 0 < R.length := by simpa [R, secondHalf] using Nat.mul_pos (Nat.mul_pos Spos hT) hP
  have adjacent (k : Fin m) : start k ≤ middle k ∧ middle k ≤ stop k := by
    have Hs := hb ⟨k.val, by omega⟩
    have He := hb ⟨k.val+1, by omega⟩
    have hs : used none (start k) < used none (middle k) := by
      unfold used start
      rw [Hs, hm]
      simpa using Lpos
    have he : used none (middle k) < used none (stop k) := by
      unfold used stop
      rw [hm, He]
      simp only [copies_length, List.length_append, Nat.add_mul, Nat.one_mul]
      omega
    exact ⟨(strictBefore _ _ hs).le, (strictBefore _ _ he).le⟩
  have blockOrder (i j : Fin m) (h : i < j) : stop i ≤ start j := by
    have hle : i.val + 1 ≤ j.val := h
    by_cases he : i.val + 1 = j.val
    · have hkeys : (⟨i.val + 1, by omega⟩ : Fin (m+1)) = ⟨j.val, by omega⟩ := Fin.ext he
      simp only [stop, start, hkeys, le_refl]
    · apply (strictBefore _ _ ?_).le
      unfold used stop start
      rw [hb, hb]
      simp only [copies_length]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by simp; omega)
  let pivot (j : ι) := (secondHalf a u (S * x j)).length
  let z (j : ι) (k : ℕ) := score W (row (some j) (t.take k))
  let active (k : Fin m) (j : ι) := used (some j) (start k) < pivot j ∧
    pivot j ≤ used (some j) (stop k)
  have disjoint (j : ι) (k l : Fin m) (hk : active k j) (hl : active l j) : k = l := by
    rcases lt_trichotomy k l with h | h | h
    · have hn := usedMono (some j) (blockOrder k l h)
      have := hk.2
      have := hl.1
      omega
    · exact h
    · have hn := usedMono (some j) (blockOrder l k h)
      have := hl.2
      have := hk.1
      omega
  have profile (j : ι) (k : ℕ) :
      z j k = score W ((job a u S (x j)).take (used (some j) k)) :=
    congrArg (score W) ((take_row (some j) t k).trans
      (congrArg (fun w => w.take (used (some j) k)) (jobRow j)))
  have useBound (j : ι) (k : ℕ) : used (some j) k ≤ (job a u S (x j)).length := by
    rw [← jobRow]
    exact (row_prefix (some j) (List.take_prefix k t)).length_le
  have peakBound (j : ι) (k : ℕ) : 0 ≤ z j k ∧ z j k ≤ C * x j := by
    rw [profile]
    exact (job_profile a u S (x j)).1 _ (useBound j k)
  have before (j : ι) (i k : ℕ) (hik : i ≤ k) (hk : used (some j) k ≤ pivot j) : z j i ≤ z j k := by
    rw [profile, profile]
    exact (job_profile a u S (x j)).2.1 _ _ (usedMono _ hik) hk (useBound j k)
  have after (j : ι) (i k : ℕ) (hik : i ≤ k) (hi : pivot j ≤ used (some j) i) : z j k ≤ z j i := by
    rw [profile, profile]
    exact (job_profile a u S (x j)).2.2 _ _ hi (usedMono _ hik) (useBound j k)
  have blockZero : score W (L ++ R) = 0 := by simp [W, L, R]
  have finalZero : score W (output t) = 0 := by
    rw [score_output_sum, Fintype.sum_option, full]
    have jobsZero (j : ι) : score W (row (some j) t) = 0 := by simp [jobRow, W, job]
    simp [jobsZero, blockZero]
  have prefixScore (k : ℕ) : |score W (row none (t.take k)) + ∑ j, z j k| ≤ M := by
    have pre : output (t.take k) <+: output t := by
      obtain ⟨r, hr⟩ := List.take_prefix k t
      exact ⟨output r, (output_append _ _).symm.trans (congrArg output hr)⟩
    have h := bounded_prefix hM hgen hpre hstar finalZero pre
    rwa [score_output_sum, Fintype.sum_option] at h
  have atBound (k : Fin (m+1)) (j : ι) : z j (boundary k) ≤ M := by
    have h := prefixScore (boundary k)
    rw [hb, score_copies, blockZero, mul_zero, zero_add] at h
    have hi : z j (boundary k) ≤ ∑ j', z j' (boundary k) :=
      Finset.single_le_sum (f := fun j' => z j' (boundary k))
        (fun j' _ => (peakBound j' _).1) (Finset.mem_univ _)
    exact hi.trans (le_abs_self _ |>.trans h)
  apply packs_of_disjoint_lower x m T hx htotal active disjoint
  intro k
  have hm' := prefixScore (middle k)
  rw [hm, score_append, score_copies, blockZero, mul_zero, zero_add] at hm'
  have hL : score W L = -(C * T) := score_first a u S T
  rw [hL] at hm'
  have hmid : C * T - M ≤ ∑ j, z j (middle k) := by
    have := (abs_le.mp hm').1
    omega
  refine bin_lower x (active k) T M C hM hC _ hmid (fun j _ => (peakBound j _).2) ?_
  intro j hj
  simp only [active, not_and_or, not_lt, not_le] at hj
  rcases hj with hj | hj
  · exact (after j _ _ (adjacent k).1 hj).trans (atBound _ j)
  · exact (before j _ _ (adjacent k).2 hj.le).trans (atBound _ j)

end ShuffleSoundness

section Exact
variable [DecidableEq α]

def Admissible (F : Finset (List α)) (a : α) : Prop :=
  (∃ u ∈ F, a ∈ u) ∧ ∀ n : ℕ, 0 < n → List.replicate n a ∉ F

theorem other_pos {F : Finset (List α)} {a : α} (ha : Admissible F a)
    {u : List α} (hu : u ∈ F) (hn : u ≠ []) : 0 < (other a u).length := by
  by_contra! h
  have he : other a u = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hall : ∀ b ∈ u, b = a := by
    intro b hb
    by_contra hba
    have hm : b ∈ other a u := List.mem_filter.mpr ⟨hb, by simpa using hba⟩
    simp [he] at hm
  have replicate_of_letters (v : List α) (h : ∀ b ∈ v, b = a) :
      v = List.replicate v.length a := by
    induction v with
    | nil => simp
    | cons b vs ih =>
      rw [List.length_cons, List.replicate_succ, h b (by simp)]
      exact congrArg (List.cons a) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))
  exact ha.2 u.length (List.length_pos_iff.mpr hn) (replicate_of_letters u hall ▸ hu)

theorem extremal_generator {F : Finset (List α)} {a : α} (ha : Admissible F a) :
    ∃ u ∈ F, 0 < (aPart a u).length ∧ 0 < (other a u).length ∧
      ∀ v ∈ F, score (letterWeight a u) v ≤ 0 := by
  obtain ⟨w, hw, hwa⟩ := ha.1
  let ratio (v : List α) := ((aPart a v).length : ℚ) / (other a v).length
  have wnei : w ≠ [] := by intro e; simp [e] at hwa
  have wOther := other_pos ha hw wnei
  have wPart : 0 < (aPart a w).length := by
    apply List.length_pos_of_mem (a := a)
    simp [aPart, hwa]
  have wpos : 0 < ratio w := div_pos (by exact_mod_cast wPart) (by exact_mod_cast wOther)
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image F ratio ⟨w, hw⟩
  have upos : 0 < ratio u := wpos.trans_le (hmax w hw)
  have unei : u ≠ [] := by intro e; simp [e, ratio, aPart, other] at upos
  have uOther := other_pos ha hu unei
  have uPart : 0 < (aPart a u).length := by
    by_contra! h
    have hz : (aPart a u).length = 0 := by omega
    simp [ratio, hz] at upos
  refine ⟨u, hu, uPart, uOther, ?_⟩
  intro v hv
  by_cases he : v = []
  · simp [he]
  have vOther := other_pos ha hv he
  have cross := (div_le_div_iff₀
    (show (0 : ℚ) < (other a v).length by exact_mod_cast vOther)
    (show (0 : ℚ) < (other a u).length by exact_mod_cast uOther)).mp (hmax v hv)
  have crossInt : ((aPart a v).length : ℤ) * (other a u).length ≤
      ((aPart a u).length : ℤ) * (other a v).length := by exact_mod_cast cross
  unfold letterWeight
  rw [score_split]
  simpa only [sub_nonpos, mul_comm ((other a v).length : ℤ)] using crossInt

def prefixBound (F : Finset (List α)) (W : α → ℤ) : ℕ :=
  (F.filter fun u => score W u = 0).sup fun u =>
    (Finset.range (u.length + 1)).sup fun n => (score W (u.take n)).natAbs

omit [DecidableEq α] in
theorem prefixBound_spec {F : Finset (List α)} {W : α → ℤ} {u t : List α}
    (hu : u ∈ F) (hz : score W u = 0) (ht : t <+: u) : |score W t| ≤ prefixBound F W := by
  have hb : (score W (u.take t.length)).natAbs ≤ prefixBound F W :=
    (Finset.le_sup (f := fun n => (score W (u.take n)).natAbs)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le ht.length_le))).trans
      (Finset.le_sup (f := fun v => (Finset.range (v.length + 1)).sup
        (fun n => (score W (v.take n)).natAbs)) (Finset.mem_filter.mpr ⟨hu, hz⟩))
  rw [← List.prefix_iff_eq_take.mp ht] at hb
  exact Int.natCast_natAbs _ ▸ (by exact_mod_cast hb)

def scaleFor (n M d : ℕ) : ℕ := ((n + 2)*M + d - 1)/d + 1

theorem scaleFor_spec (n M d : ℕ) (hd : 0 < d) :
    (n+1)*M < d * scaleFor n M d := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp
    (Nat.lt_succ_self (((n+2)*M + d - 1)/d))
  have hle : (n+1)*M ≤ (n+2)*M + d - 1 := by
    have h' := Nat.mul_le_mul_right M (show n+1 ≤ n+2 by omega)
    omega
  simpa [scaleFor, Nat.mul_comm d] using hle.trans_lt h

variable [DecidableEq ι] [Fintype ι]

def ThreePartition (x : ι → ℕ) (m T : ℕ) : Prop :=
  ∃ bin : ι → Fin m, ∀ k, let jobs := Finset.univ.filter (fun j => bin j = k)
    jobs.card = 3 ∧ ∑ j ∈ jobs, x j = T

omit [DecidableEq ι] in
theorem packs_eq_threePartition (x : ι → ℕ) (m T : ℕ) (hT : 0 < T)
    (small : ∀ j, 2*x j < T) (large : ∀ j, T < 4*x j) :
    Packs x m T ↔ ThreePartition x m T := by
  constructor
  · intro h
    obtain ⟨bin, hs⟩ := h
    refine ⟨bin, fun k => ?_⟩
    let s := Finset.univ.filter (fun j => bin j = k)
    have hsum : ∑ j ∈ s, x j = T := hs k
    change s.card = 3 ∧ _
    refine ⟨?_, hsum⟩
    have hne : s.Nonempty := by
      by_contra! he
      simp [he] at hsum
      omega
    have hlow : 2*T < s.card*T := by
      have hh := Finset.sum_lt_sum_of_nonempty hne (fun j _ => small j)
      simpa [← Finset.mul_sum, hsum] using hh
    have hhigh : s.card*T < 4*T := by
      have hh := Finset.sum_lt_sum_of_nonempty hne (fun j _ => large j)
      simpa [← Finset.mul_sum, hsum] using hh
    have nlow : 2 < s.card := by
      by_contra! h
      have := Nat.mul_le_mul_right T h
      omega
    have nhigh : s.card < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_right T h
      omega
    omega
  · rintro ⟨bin, h⟩
    exact ⟨bin, fun k => (h k).2⟩

omit [DecidableEq ι] [Fintype ι] in
/-- For every admissible finite language, one extremal generator works for
all unary 3-PARTITION inputs, including all tuple lengths. -/
theorem finite_star_three_partition (F : Finset (List α)) (a : α) (ha : Admissible F a) :
    ∃ u ∈ F, 0 < (aPart a u).length ∧ 0 < (other a u).length ∧
      (∀ v ∈ F, score (letterWeight a u) v ≤ 0) ∧
      ∀ (n m T : ℕ) (x : Fin n → ℕ), 0 < T → n = 3*m →
        (∀ j, 0 < x j) → (∀ j, 2*x j < T) → (∀ j, T < 4*x j) → (∑ j, x j = m*T) →
        let M := prefixBound F (letterWeight a u)
        let d := (aPart a u).length * (other a u).length
        let S := scaleFor n M d
        ThreePartition x m T ↔ CSh F (instanceWords a u S m T x) := by
  obtain ⟨u, hu, hP, hQ, hgen⟩ := extremal_generator ha
  refine ⟨u, hu, hP, hQ, hgen, fun n m T x hT _ hx small large htotal => ?_⟩
  let M := prefixBound F (letterWeight a u)
  let d := (aPart a u).length * (other a u).length
  let S := scaleFor n M d
  change ThreePartition x m T ↔ CSh F (instanceWords a u S m T x)
  rw [← packs_eq_threePartition x m T hT small large]
  refine ⟨reduction_complete a hu S m T x, ?_⟩
  have hScale := scaleFor_spec n M d (Nat.mul_pos hP hQ)
  have hC : (Fintype.card (Fin n) + 1 : ℤ) * M < capacity a u S := by
    change (Fintype.card (Fin n) + 1 : ℤ) * M <
      ((aPart a u).length : ℤ) * (other a u).length * S
    rw [Fintype.card_fin]
    exact_mod_cast hScale
  exact reduction_sound a u S m T x hT hP hQ hx htotal M (by positivity) hC hgen
    (fun _ hv hz _ pref => prefixBound_spec hv hz pref)

omit [DecidableEq ι] in
theorem emitted_size (a : α) (u : List α) (S m T : ℕ) (x : ι → ℕ)
    (htotal : ∑ j, x j = m*T) :
    (∑ j, (instanceWords a u S m T x j).length) =
      2 * ((aPart a u).length + (other a u).length) * S * m * T := by
  rw [Fintype.sum_option]
  simp only [instanceWords, filler, job, firstHalf, secondHalf, copies_length, List.length_append]
  let P := (aPart a u).length
  let Q := (other a u).length
  have jobsSize : (∑ j, (S * x j * P + S * x j * Q)) = (S*P + S*Q) * (m*T) := by
    rw [← htotal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change _ + (∑ j, (S * x j * P + S * x j * Q)) = _
  rw [jobsSize]
  ring

end Exact

end FiniteStarShuffle
