module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic

@[expose] public section

namespace RandomizedMakespan1913

open scoped Classical

/-!
# Online Makespan Minimization Model and Coordinated Algorithm

Defines non-preemptive online makespan scheduling on `m` identical machines,
deterministic and randomized online algorithms, the offline optimum `OPT`,
the optimal randomized competitive ratio `R_m`, order-statistics lemmas for
sorted machine load vectors, Yao's minimax principle, and the coordinated
`(11/20, 9/20)` two-schedule randomized algorithm `alg1913`.
-/

/-- A job sequence is valid if every job has strictly positive processing time. -/
def ValidJobs (σ : List ℝ) : Prop := ∀ p ∈ σ, (0 : ℝ) < p

/-- A deterministic online algorithm on `m` identical machines assigns each arriving
job irrevocably to a machine based solely on the prefix of previously arrived jobs
and the current job size. -/
structure DetAlg (m : ℕ) where
  assign : List ℝ → ℝ → Fin m

/-- Execute a deterministic online algorithm from a given prefix and load state. -/
def runDetAux {m : ℕ} (D : DetAlg m) : List ℝ → (Fin m → ℝ) → List ℝ → (Fin m → ℝ)
  | _, loads, [] => loads
  | hist, loads, p :: rest =>
    let j := D.assign hist p
    runDetAux D (hist ++ [p]) (Function.update loads j (loads j + p)) rest

/-- Final machine load vector of deterministic algorithm `D` on job sequence `σ`. -/
def loadsOf {m : ℕ} (D : DetAlg m) (σ : List ℝ) : Fin m → ℝ :=
  runDetAux D [] (fun _ => 0) σ

lemma runDetAux_append {m : ℕ} (D : DetAlg m) (hist : List ℝ) (loads : Fin m → ℝ)
    (τ₁ τ₂ : List ℝ) :
    runDetAux D hist loads (τ₁ ++ τ₂) =
      runDetAux D (hist ++ τ₁) (runDetAux D hist loads τ₁) τ₂ := by
  induction τ₁ generalizing hist loads with
  | nil => simp [runDetAux]
  | cons p rest ih =>
    simp only [List.cons_append, runDetAux, ih, List.append_assoc, List.nil_append]

lemma loadsOf_nil {m : ℕ} (D : DetAlg m) : loadsOf D [] = fun _ => 0 := rfl

lemma loadsOf_append_singleton {m : ℕ} (D : DetAlg m) (σ : List ℝ) (p : ℝ) :
    loadsOf D (σ ++ [p]) =
      Function.update (loadsOf D σ) (D.assign σ p) (loadsOf D σ (D.assign σ p) + p) := by
  unfold loadsOf
  rw [runDetAux_append]
  simp [runDetAux]

lemma loadsOf_sum {m : ℕ} (D : DetAlg m) (σ : List ℝ) :
    ∑ j : Fin m, loadsOf D σ j = σ.sum := by
  induction σ using List.reverseRecOn with
  | nil => simp [loadsOf_nil]
  | append_singleton τ p ih =>
    rw [loadsOf_append_singleton, List.sum_append, List.sum_singleton]
    rw [Finset.sum_update_of_mem (Finset.mem_univ _)]
    have h1 : ∑ x ∈ Finset.univ.erase (D.assign τ p), loadsOf D τ x +
        loadsOf D τ (D.assign τ p) = ∑ x : Fin m, loadsOf D τ x :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    rw [Finset.sdiff_singleton_eq_erase]
    linarith

lemma loadsOf_nonneg {m : ℕ} (D : DetAlg m) {σ : List ℝ} (hσ : ∀ p ∈ σ, (0 : ℝ) ≤ p)
    (j : Fin m) : 0 ≤ loadsOf D σ j := by
  induction σ using List.reverseRecOn with
  | nil => simp [loadsOf_nil]
  | append_singleton τ p ih =>
    have hτ : ∀ q ∈ τ, (0 : ℝ) ≤ q := fun q hq => hσ q (List.mem_append_left _ hq)
    have hp : 0 ≤ p := hσ p (List.mem_append_right _ (List.mem_singleton_self _))
    rw [loadsOf_append_singleton]
    by_cases h : j = D.assign τ p
    · subst h; simp only [Function.update_self]; linarith [ih hτ]
    · simp only [Function.update_of_ne h]; exact ih hτ

lemma loadsOf_mono_prefix {m : ℕ} (D : DetAlg m) {τ σ : List ℝ}
    (hpre : τ <+: σ) (hσ : ∀ p ∈ σ, (0 : ℝ) ≤ p) (j : Fin m) :
    loadsOf D τ j ≤ loadsOf D σ j := by
  rcases hpre with ⟨suf, rfl⟩
  induction suf using List.reverseRecOn with
  | nil => simp
  | append_singleton suf' p ih =>
    rw [← List.append_assoc] at hσ ⊢
    have h1 : ∀ q ∈ τ ++ suf', (0 : ℝ) ≤ q := fun q hq => hσ q (List.mem_append_left _ hq)
    have hp : 0 ≤ p := hσ p (List.mem_append_right _ (List.mem_singleton_self _))
    have hle := ih h1
    rw [loadsOf_append_singleton]
    by_cases h : j = D.assign (τ ++ suf') p
    · subst h; simp only [Function.update_self]; linarith
    · simp only [Function.update_of_ne h]; exact hle

/-- Makespan of a machine load vector (maximum load across `m` machines). -/
def vecMakespan {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) : ℝ :=
  Finset.sup' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ loads

/-- Minimum load of a machine load vector. -/
def vecMinLoad {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) : ℝ :=
  Finset.inf' Finset.univ ⟨⟨0, hm⟩, Finset.mem_univ _⟩ loads

/-- Makespan of deterministic algorithm `D` on job sequence `σ`. -/
def makespan {m : ℕ} (hm : 0 < m) (D : DetAlg m) (σ : List ℝ) : ℝ :=
  vecMakespan hm (loadsOf D σ)

lemma le_vecMakespan {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) (j : Fin m) :
    loads j ≤ vecMakespan hm loads :=
  Finset.le_sup' loads (Finset.mem_univ j)

lemma vecMakespan_le {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) {x : ℝ}
    (h : ∀ j : Fin m, loads j ≤ x) : vecMakespan hm loads ≤ x :=
  Finset.sup'_le _ _ (fun j _ => h j)

lemma exists_eq_vecMakespan {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) :
    ∃ j : Fin m, loads j = vecMakespan hm loads := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ loads
  exact ⟨j, hj.symm⟩

lemma vecMinLoad_le {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) (j : Fin m) :
    vecMinLoad hm loads ≤ loads j :=
  Finset.inf'_le loads (Finset.mem_univ j)

lemma le_vecMinLoad {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) {x : ℝ}
    (h : ∀ j : Fin m, x ≤ loads j) : x ≤ vecMinLoad hm loads :=
  Finset.le_inf' _ _ (fun j _ => h j)

lemma exists_eq_vecMinLoad {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) :
    ∃ j : Fin m, loads j = vecMinLoad hm loads := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ loads
  exact ⟨j, hj.symm⟩

lemma makespan_nil {m : ℕ} (hm : 0 < m) (D : DetAlg m) : makespan hm D [] = 0 := by
  apply le_antisymm
  · exact vecMakespan_le hm (loadsOf D []) (fun _ => le_rfl)
  · exact le_vecMakespan hm (loadsOf D []) ⟨0, hm⟩

lemma makespan_mono_prefix {m : ℕ} (hm : 0 < m) (D : DetAlg m) {τ σ : List ℝ}
    (hpre : τ <+: σ) (hσ : ∀ p ∈ σ, (0 : ℝ) ≤ p) :
    makespan hm D τ ≤ makespan hm D σ :=
  vecMakespan_le hm _ (fun j => (loadsOf_mono_prefix D hpre hσ j).trans (le_vecMakespan hm _ j))

/-- A randomized online algorithm against an oblivious adversary is a finite convex
combination of deterministic online algorithms. -/
structure RandAlg (m : ℕ) where
  numBranches : ℕ
  weights : Fin numBranches → ℝ
  algs : Fin numBranches → DetAlg m
  weights_nonneg : ∀ i, 0 ≤ weights i
  weights_sum : ∑ i, weights i = 1

/-- Expected makespan of randomized algorithm `A` on job sequence `σ`. -/
def expectedMakespan {m : ℕ} (hm : 0 < m) (A : RandAlg m) (σ : List ℝ) : ℝ :=
  ∑ i : Fin A.numBranches, A.weights i * makespan hm (A.algs i) σ

/-- Offline machine load under a full assignment `f : Fin σ.length → Fin m`. -/
def offlineLoad {m : ℕ} (σ : List ℝ) (f : Fin σ.length → Fin m) (j : Fin m) : ℝ :=
  ∑ i : Fin σ.length, if f i = j then σ.get i else 0

/-- Makespan of an offline assignment `f`. -/
def offlineMakespan {m : ℕ} (hm : 0 < m) (σ : List ℝ) (f : Fin σ.length → Fin m) : ℝ :=
  vecMakespan hm (offlineLoad σ f)

/-- Minimum offline makespan `OPT(σ)` on `m` identical machines. -/
noncomputable def OPT {m : ℕ} (hm : 0 < m) (σ : List ℝ) : ℝ :=
  Finset.inf' Finset.univ ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩ (offlineMakespan hm σ)

lemma sum_get_eq_list_sum (σ : List ℝ) : ∑ i : Fin σ.length, σ.get i = σ.sum := by
  induction σ with
  | nil => simp
  | cons p rest ih =>
    rw [List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (f := fun i : Fin (rest.length + 1) => (p :: rest).get i)

lemma OPT_le_offlineMakespan {m : ℕ} (hm : 0 < m) (σ : List ℝ) (f : Fin σ.length → Fin m) :
    OPT hm σ ≤ offlineMakespan hm σ f :=
  Finset.inf'_le (offlineMakespan hm σ) (Finset.mem_univ f)

lemma exists_optimal_assignment {m : ℕ} (hm : 0 < m) (σ : List ℝ) :
    ∃ f : Fin σ.length → Fin m, offlineMakespan hm σ f = OPT hm σ := by
  obtain ⟨f, _, hf⟩ :=
    Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset (Fin σ.length → Fin m)))
      ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩ (offlineMakespan hm σ)
  exact ⟨f, hf.symm⟩

lemma offlineLoad_sum {m : ℕ} (σ : List ℝ) (f : Fin σ.length → Fin m) :
    ∑ j : Fin m, offlineLoad σ f j = σ.sum := by
  unfold offlineLoad
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact sum_get_eq_list_sum σ

lemma offlineLoad_nonneg {m : ℕ} {σ : List ℝ} (hσ : ∀ p ∈ σ, (0 : ℝ) ≤ p)
    (f : Fin σ.length → Fin m) (j : Fin m) : 0 ≤ offlineLoad σ f j := by
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hσ _ (List.get_mem _ _)
  · exact le_rfl

lemma get_le_offlineLoad {m : ℕ} {σ : List ℝ} (hσ : ∀ p ∈ σ, (0 : ℝ) ≤ p)
    (f : Fin σ.length → Fin m) (i : Fin σ.length) :
    σ.get i ≤ offlineLoad σ f (f i) := by
  unfold offlineLoad
  calc σ.get i
      = (if f i = f i then σ.get i else 0) := by simp
    _ ≤ ∑ k : Fin σ.length, if f k = f i then σ.get k else 0 := by
        exact Finset.single_le_sum (f := fun k : Fin σ.length => if f k = f i then σ.get k else 0)
          (fun k _ => by split_ifs; exacts [hσ _ (List.get_mem _ _), le_rfl])
          (Finset.mem_univ i)

lemma mem_le_OPT {m : ℕ} (hm : 0 < m) {σ : List ℝ} (hσ : ∀ p ∈ σ, (0 : ℝ) ≤ p)
    {p : ℝ} (hp : p ∈ σ) : p ≤ OPT hm σ := by
  obtain ⟨f, hf⟩ := exists_optimal_assignment hm σ
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
  rw [← hf]
  exact (get_le_offlineLoad hσ f i).trans (le_vecMakespan hm _ (f i))

lemma sum_div_le_OPT {m : ℕ} (hm : 0 < m) (σ : List ℝ) :
    σ.sum / (m : ℝ) ≤ OPT hm σ := by
  obtain ⟨f, hf⟩ := exists_optimal_assignment hm σ
  rw [← hf, div_le_iff₀ (Nat.cast_pos.mpr hm)]
  calc σ.sum = ∑ j : Fin m, offlineLoad σ f j := (offlineLoad_sum σ f).symm
    _ ≤ ∑ _j : Fin m, offlineMakespan hm σ f :=
        Finset.sum_le_sum (fun j _ => le_vecMakespan hm _ j)
    _ = offlineMakespan hm σ f * (m : ℝ) := by simp [mul_comm]

lemma OPT_nil {m : ℕ} (hm : 0 < m) : OPT hm [] = 0 := by
  apply le_antisymm
  · refine (OPT_le_offlineMakespan hm [] (fun i => Fin.elim0 i)).trans ?_
    exact vecMakespan_le hm _ (fun _ => by simp [offlineLoad])
  · have h := sum_div_le_OPT hm []
    simpa using h

lemma OPT_pos {m : ℕ} (hm : 0 < m) {σ : List ℝ} (hσ : ValidJobs σ) (hne : σ ≠ []) :
    0 < OPT hm σ := by
  cases σ with
  | nil => exact absurd rfl hne
  | cons p rest =>
    have hp : 0 < p := hσ p (List.mem_cons_self ..)
    exact lt_of_lt_of_le hp (mem_le_OPT hm (fun q hq => le_of_lt (hσ q hq)) (List.mem_cons_self ..))

lemma OPT_singleton {m : ℕ} (hm : 0 < m) {p : ℝ} (hp : 0 ≤ p) : OPT hm [p] = p := by
  apply le_antisymm
  · refine (OPT_le_offlineMakespan hm [p] (fun _ => ⟨0, hm⟩)).trans ?_
    refine vecMakespan_le hm _ (fun j => ?_)
    unfold offlineLoad
    simp only [List.length_singleton, Fin.sum_univ_one]
    split_ifs <;> simp [hp]
  · exact mem_le_OPT hm (by intro q hq; simp at hq; subst hq; exact hp) (List.mem_singleton_self p)

lemma OPT_scale {m : ℕ} (hm : 0 < m) (σ : List ℝ) {c : ℝ} (hc : 0 < c) :
    OPT hm (σ.map (c * ·)) = c * OPT hm σ := by
  have hload : ∀ (f : Fin (σ.map (c * ·)).length → Fin m) (j : Fin m),
      offlineLoad (σ.map (c * ·)) f j =
        c * offlineLoad σ (fun i => f (Fin.cast (List.length_map _).symm i)) j := by
    intro f j
    unfold offlineLoad
    rw [Finset.mul_sum]
    refine Finset.sum_equiv (Fin.castOrderIso (List.length_map _)).toEquiv (by simp) ?_
    intro i _
    simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
      List.get_eq_getElem, List.getElem_map, Fin.val_cast]
    have hcast : Fin.cast (List.length_map _).symm (Fin.cast (List.length_map _) i) = i := by
      ext; simp
    rw [hcast]
    split_ifs <;> ring
  have hmk : ∀ (f : Fin (σ.map (c * ·)).length → Fin m),
      offlineMakespan hm (σ.map (c * ·)) f =
        c * offlineMakespan hm σ (fun i => f (Fin.cast (List.length_map _).symm i)) := by
    intro f
    apply le_antisymm
    · refine vecMakespan_le hm _ (fun j => ?_)
      rw [hload f j]
      exact mul_le_mul_of_nonneg_left (le_vecMakespan hm _ j) (le_of_lt hc)
    · obtain ⟨j, hj⟩ :=
        exists_eq_vecMakespan hm (offlineLoad σ (fun i => f (Fin.cast (List.length_map _).symm i)))
      change c * vecMakespan hm (offlineLoad σ (fun i => f (Fin.cast (List.length_map _).symm i))) ≤ _
      rw [← hj, ← hload f j]
      exact le_vecMakespan hm _ j
  apply le_antisymm
  · obtain ⟨f, hf⟩ := exists_optimal_assignment hm σ
    let g : Fin (σ.map (c * ·)).length → Fin m := fun i => f (Fin.cast (List.length_map _) i)
    calc OPT hm (σ.map (c * ·))
        ≤ offlineMakespan hm (σ.map (c * ·)) g := OPT_le_offlineMakespan hm _ g
      _ = c * offlineMakespan hm σ f := by
          rw [hmk g]
          congr 2
      _ = c * OPT hm σ := by rw [hf]
  · obtain ⟨g, hg⟩ := exists_optimal_assignment hm (σ.map (c * ·))
    rw [← hg, hmk g]
    exact mul_le_mul_of_nonneg_left (OPT_le_offlineMakespan hm σ _) (le_of_lt hc)

/-- Count of large jobs (`p > OPT / 2`) in a valid job sequence is at most `m`. -/
lemma large_jobs_card_le {m : ℕ} (hm : 0 < m) {σ : List ℝ} (hσ : ValidJobs σ) :
    (Finset.univ.filter (fun i : Fin σ.length => OPT hm σ / 2 < σ.get i)).card ≤ m := by
  obtain ⟨f, hf⟩ := exists_optimal_assignment hm σ
  have hinj : Set.InjOn f
      (Finset.univ.filter (fun i : Fin σ.length => OPT hm σ / 2 < σ.get i) : Set (Fin σ.length)) := by
    intro i hi j hj hfeq
    by_contra hne
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    have hnonneg : ∀ k : Fin σ.length, 0 ≤ if f k = f i then σ.get k else 0 := by
      intro k; split_ifs; exacts [le_of_lt (hσ _ (List.get_mem _ _)), le_rfl]
    have hpair : σ.get i + σ.get j ≤ offlineLoad σ f (f i) := by
      unfold offlineLoad
      have hsub : ({i, j} : Finset (Fin σ.length)) ⊆ Finset.univ := Finset.subset_univ _
      calc σ.get i + σ.get j
          = ∑ k ∈ ({i, j} : Finset (Fin σ.length)), if f k = f i then σ.get k else 0 := by
              rw [Finset.sum_pair hne]; simp [hfeq]
        _ ≤ ∑ k : Fin σ.length, if f k = f i then σ.get k else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hnonneg k)
    have hle : offlineLoad σ f (f i) ≤ OPT hm σ := by
      rw [← hf]; exact le_vecMakespan hm _ (f i)
    linarith
  calc (Finset.univ.filter (fun i : Fin σ.length => OPT hm σ / 2 < σ.get i)).card
      = ((Finset.univ.filter (fun i : Fin σ.length => OPT hm σ / 2 < σ.get i)).image f).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := by simp

/-- Competitive ratio predicate for a randomized algorithm. -/
def IsCompetitive {m : ℕ} (hm : 0 < m) (A : RandAlg m) (r : ℝ) : Prop :=
  ∀ σ : List ℝ, ValidJobs σ → expectedMakespan hm A σ ≤ r * OPT hm σ

/-- Optimal randomized competitive ratio `R_m` on `m` identical machines. -/
noncomputable def R_m (m : ℕ) : ℝ :=
  if hm : 0 < m then sInf { r : ℝ | ∃ A : RandAlg m, IsCompetitive hm A r } else 0

lemma one_le_of_isCompetitive {m : ℕ} (hm : 0 < m) {A : RandAlg m} {r : ℝ}
    (hA : IsCompetitive hm A r) : 1 ≤ r := by
  have hval : ValidJobs [1] := by intro p hp; simp at hp; subst hp; norm_num
  have h := hA [1] hval
  have hopt : OPT hm [1] = 1 := OPT_singleton hm (by norm_num)
  have hexp : expectedMakespan hm A [1] = 1 := by
    unfold expectedMakespan
    have hdet : ∀ D : DetAlg m, makespan hm D [1] = 1 := by
      intro D
      have hloads : loadsOf D [1] = Function.update (fun _ => 0) (D.assign [] 1) 1 := by
        simpa [loadsOf_nil] using loadsOf_append_singleton D [] 1
      apply le_antisymm
      · refine vecMakespan_le hm _ (fun j => ?_)
        rw [hloads]
        by_cases hj : j = D.assign [] 1
        · subst hj; simp
        · simp [hj]
      · unfold makespan
        have h1 := le_vecMakespan hm (loadsOf D [1]) (D.assign [] 1)
        rw [hloads, Function.update_self] at h1
        rw [hloads]; exact h1
    simp [hdet, A.weights_sum]
  rw [hopt, hexp, mul_one] at h
  exact h

noncomputable section

def greedyStep {m : ℕ} (hm : 0 < m) (loads : Fin m → ℝ) (p : ℝ) : Fin m × (Fin m → ℝ) :=
  let j := Tuple.sort loads ⟨0, hm⟩
  (j, Function.update loads j (loads j + p))

def greedyState {m : ℕ} (hm : 0 < m) (hist : List ℝ) : Fin m → ℝ :=
  hist.foldl (fun loads p => (greedyStep hm loads p).2) (fun _ => 0)

def grahamDetAlg (m : ℕ) (hm : 0 < m) : DetAlg m where
  assign hist p := (greedyStep hm (greedyState hm hist) p).1

lemma loadsOf_grahamDetAlg {m : ℕ} (hm : 0 < m) (σ : List ℝ) :
    loadsOf (grahamDetAlg m hm) σ = greedyState hm σ := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton τ p ih =>
    rw [loadsOf_append_singleton, ih]
    unfold greedyState
    rw [List.foldl_append]
    simp [grahamDetAlg, greedyStep, greedyState]

lemma graham_two_competitive {m : ℕ} (hm : 0 < m) :
    ∀ σ : List ℝ, ValidJobs σ → makespan hm (grahamDetAlg m hm) σ ≤ 2 * OPT hm σ := by
  intro σ hσ
  induction σ using List.reverseRecOn with
  | nil =>
    rw [makespan_nil, OPT_nil]; ring_nf; exact le_rfl
  | append_singleton τ p _ =>
    have hnonneg : ∀ q ∈ τ ++ [p], (0 : ℝ) ≤ q := fun q hq => le_of_lt (hσ q hq)
    have hbound : ∀ (pre : List ℝ), pre <+: τ ++ [p] →
        ∀ j : Fin m, loadsOf (grahamDetAlg m hm) pre j ≤ 2 * OPT hm (τ ++ [p]) := by
      intro pre
      induction pre using List.reverseRecOn with
      | nil =>
        intro _ j
        rw [loadsOf_nil]
        have hopt : 0 ≤ OPT hm (τ ++ [p]) := le_of_lt (OPT_pos hm hσ (by simp))
        linarith
      | append_singleton pre' q ih =>
        intro hpre j
        have hpre' : pre' <+: τ ++ [p] := List.IsPrefix.trans (List.prefix_append pre' [q]) hpre
        rw [loadsOf_append_singleton]
        by_cases hj : j = (grahamDetAlg m hm).assign pre' q
        · subst hj
          simp only [Function.update_self]
          have hmin : loadsOf (grahamDetAlg m hm) pre' ((grahamDetAlg m hm).assign pre' q) ≤
              pre'.sum / (m : ℝ) := by
            have hle_all : ∀ k : Fin m,
                loadsOf (grahamDetAlg m hm) pre' ((grahamDetAlg m hm).assign pre' q) ≤
                  loadsOf (grahamDetAlg m hm) pre' k := by
              intro k
              rw [loadsOf_grahamDetAlg]
              have hassign : (grahamDetAlg m hm).assign pre' q = Tuple.sort (greedyState hm pre') ⟨0, hm⟩ := rfl
              rw [hassign]
              let π := Tuple.sort (greedyState hm pre')
              have hmono := Tuple.monotone_sort (greedyState hm pre')
              have hk : (⟨0, hm⟩ : Fin m) ≤ π.symm k := Nat.zero_le _
              simpa [π] using hmono hk
            rw [le_div_iff₀ (Nat.cast_pos.mpr hm)]
            calc loadsOf (grahamDetAlg m hm) pre' ((grahamDetAlg m hm).assign pre' q) * (m : ℝ)
                = ∑ _k : Fin m, loadsOf (grahamDetAlg m hm) pre' ((grahamDetAlg m hm).assign pre' q) := by
                    simp [mul_comm]
              _ ≤ ∑ k : Fin m, loadsOf (grahamDetAlg m hm) pre' k :=
                    Finset.sum_le_sum (fun k _ => hle_all k)
              _ = pre'.sum := loadsOf_sum _ _
          have hsum_le : pre'.sum ≤ (τ ++ [p]).sum := by
            rcases hpre' with ⟨suf, hsuf⟩
            rw [← hsuf, List.sum_append]
            have hsuf_nonneg : 0 ≤ suf.sum := by
              apply List.sum_nonneg
              intro x hx
              exact hnonneg x (by rw [← hsuf]; exact List.mem_append_right _ hx)
            linarith
          have hq_mem : q ∈ τ ++ [p] := by
            rcases hpre with ⟨suf, hsuf⟩
            rw [← hsuf]
            exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))
          have hq_le : q ≤ OPT hm (τ ++ [p]) := mem_le_OPT hm hnonneg hq_mem
          have havg_le : pre'.sum / (m : ℝ) ≤ OPT hm (τ ++ [p]) :=
            (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg m)).trans (sum_div_le_OPT hm _)
          linarith
        · simp only [Function.update_of_ne hj]
          exact ih hpre' j
    exact vecMakespan_le hm _ (hbound (τ ++ [p]) (List.prefix_refl _))

def grahamRandAlg (m : ℕ) (hm : 0 < m) : RandAlg m where
  numBranches := 1
  weights := fun _ => 1
  algs := fun _ => grahamDetAlg m hm
  weights_nonneg := fun _ => by norm_num
  weights_sum := by simp

lemma competitive_set_nonempty {m : ℕ} (hm : 0 < m) :
    { r : ℝ | ∃ A : RandAlg m, IsCompetitive hm A r }.Nonempty := by
  refine ⟨2, grahamRandAlg m hm, fun σ hσ => ?_⟩
  unfold expectedMakespan grahamRandAlg
  simpa using graham_two_competitive hm σ hσ

lemma competitive_set_bddBelow {m : ℕ} (hm : 0 < m) :
    BddBelow { r : ℝ | ∃ A : RandAlg m, IsCompetitive hm A r } :=
  ⟨1, fun _ ⟨_, hA⟩ => one_le_of_isCompetitive hm hA⟩

lemma R_m_le_of_isCompetitive {m : ℕ} (hm : 0 < m) {A : RandAlg m} {r : ℝ}
    (hA : IsCompetitive hm A r) : R_m m ≤ r := by
  unfold R_m
  simp only [hm, ↓reduceDIte]
  exact csInf_le (competitive_set_bddBelow hm) ⟨A, hA⟩

lemma le_R_m_of_forall {m : ℕ} (hm : 0 < m) {B : ℝ}
    (h : ∀ (A : RandAlg m) (r : ℝ), IsCompetitive hm A r → B ≤ r) : B ≤ R_m m := by
  unfold R_m
  simp only [hm, ↓reduceDIte]
  exact le_csInf (competitive_set_nonempty hm) (fun r ⟨A, hA⟩ => h A r hA)

lemma one_le_R_m {m : ℕ} (hm : 0 < m) : 1 ≤ R_m m :=
  le_R_m_of_forall hm (fun _ _ hA => one_le_of_isCompetitive hm hA)

lemma R_m_le_two {m : ℕ} (hm : 0 < m) : R_m m ≤ 2 := by
  refine R_m_le_of_isCompetitive hm (A := grahamRandAlg m hm) (fun σ hσ => ?_)
  unfold expectedMakespan grahamRandAlg
  simpa using graham_two_competitive hm σ hσ

/-- Yao's minimax principle for a finite family of valid job sequences. -/
lemma yao_minimax {m N : ℕ} (hm : 0 < m) (seqs : Fin N → List ℝ)
    (hvalid : ∀ k, ValidJobs (seqs k))
    {B : ℝ}
    (hopt_pos : 0 < ∑ k : Fin N, OPT hm (seqs k))
    (hdet : ∀ D : DetAlg m,
      B * (∑ k : Fin N, OPT hm (seqs k)) ≤ ∑ k : Fin N, makespan hm D (seqs k)) :
    B ≤ R_m m := by
  refine le_R_m_of_forall hm (fun A r hA => ?_)
  have h1 : ∑ k : Fin N, expectedMakespan hm A (seqs k) ≤
      r * ∑ k : Fin N, OPT hm (seqs k) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hA (seqs k) (hvalid k))
  have h2 : B * ∑ k : Fin N, OPT hm (seqs k) ≤
      ∑ k : Fin N, expectedMakespan hm A (seqs k) := by
    unfold expectedMakespan
    rw [Finset.sum_comm]
    calc B * ∑ k : Fin N, OPT hm (seqs k)
        = (∑ i : Fin A.numBranches, A.weights i) * (B * ∑ k : Fin N, OPT hm (seqs k)) := by
            rw [A.weights_sum, one_mul]
      _ = ∑ i : Fin A.numBranches, A.weights i * (B * ∑ k : Fin N, OPT hm (seqs k)) :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ i : Fin A.numBranches, A.weights i * (∑ k : Fin N, makespan hm (A.algs i) (seqs k)) :=
            Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hdet (A.algs i)) (A.weights_nonneg i))
      _ = ∑ i : Fin A.numBranches, ∑ k : Fin N, A.weights i * makespan hm (A.algs i) (seqs k) := by
            congr 1; ext i; rw [Finset.mul_sum]
  have h3 : B * ∑ k : Fin N, OPT hm (seqs k) ≤ r * ∑ k : Fin N, OPT hm (seqs k) := h2.trans h1
  exact le_of_mul_le_mul_right h3 hopt_pos

/-! ## Order-Statistics Library for Machine Load Vectors -/

/-- Nondecreasingly sorted view of a load vector `a : Fin m → ℝ`. -/
def sortedLoads {m : ℕ} (a : Fin m → ℝ) : Fin m → ℝ :=
  a ∘ Tuple.sort a

lemma sortedLoads_monotone {m : ℕ} (a : Fin m → ℝ) : Monotone (sortedLoads a) :=
  Tuple.monotone_sort a

lemma sortedLoads_sum {m : ℕ} (a : Fin m → ℝ) :
    ∑ i : Fin m, sortedLoads a i = ∑ j : Fin m, a j :=
  Equiv.sum_comp (Tuple.sort a) a

lemma sortedLoads_zero_eq_vecMinLoad {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :
    sortedLoads a ⟨0, hm⟩ = vecMinLoad hm a := by
  apply le_antisymm
  · refine le_vecMinLoad hm a (fun j => ?_)
    have hmono := sortedLoads_monotone a
    have h0 : (⟨0, hm⟩ : Fin m) ≤ (Tuple.sort a).symm j := Nat.zero_le _
    simpa [sortedLoads] using hmono h0
  · exact vecMinLoad_le hm a (Tuple.sort a ⟨0, hm⟩)

lemma sortedLoads_last_eq_vecMakespan {m : ℕ} (hm : 0 < m) (a : Fin m → ℝ) :
    sortedLoads a ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ = vecMakespan hm a := by
  apply le_antisymm
  · exact le_vecMakespan hm a _
  · refine vecMakespan_le hm a (fun j => ?_)
    have hmono := sortedLoads_monotone a
    have hle : (Tuple.sort a).symm j ≤ ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ := by
      change ((Tuple.sort a).symm j).1 ≤ m - 1
      omega
    simpa [sortedLoads] using hmono hle

private lemma card_fin_lt (m k : ℕ) (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.1 < k)).card = k := by
  have : Finset.univ.filter (fun i : Fin m => i.1 < k) =
      (Finset.range k).attach.map ⟨fun ⟨n, hn⟩ => ⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hk⟩,
        fun ⟨x, _⟩ ⟨y, _⟩ h => by simp at h; exact Subtype.ext h⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro hi; exact ⟨i.1, hi, Fin.ext rfl⟩
    · rintro ⟨n, hn, hEq⟩; rw [← hEq]; exact hn
  rw [this, Finset.card_map, Finset.card_attach, Finset.card_range]

/-- If at least `k + 1` coordinates are `≤ x`, then the `k`-th sorted value (0-indexed) is `≤ x`. -/
lemma sortedLoads_le_of_card_le {m : ℕ} (a : Fin m → ℝ) (k : Fin m) (x : ℝ)
    (hcard : k.1 + 1 ≤ (Finset.univ.filter (fun j : Fin m => a j ≤ x)).card) :
    sortedLoads a k ≤ x := by
  by_contra hgt
  push Not at hgt
  have hsub : (Finset.univ.filter (fun j : Fin m => a j ≤ x)) ⊆
      (Finset.univ.filter (fun i : Fin m => i.1 < k.1)).image (Tuple.sort a) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(Tuple.sort a).symm j, ?_, Equiv.apply_symm_apply _ _⟩
    by_contra hge
    push Not at hge
    have hmono := sortedLoads_monotone a (show k ≤ (Tuple.sort a).symm j from hge)
    change sortedLoads a k ≤ a ((Tuple.sort a) ((Tuple.sort a).symm j)) at hmono
    rw [Equiv.apply_symm_apply] at hmono
    linarith
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Tuple.sort a).injective, card_fin_lt m k.1 (le_of_lt k.2)] at hle1
  omega

/-- If at least `m - k` coordinates are `≥ x`, then `x ≤ sortedLoads a k`. -/
lemma le_sortedLoads_of_card_ge {m : ℕ} (a : Fin m → ℝ) (k : Fin m) (x : ℝ)
    (hcard : m - k.1 ≤ (Finset.univ.filter (fun j : Fin m => x ≤ a j)).card) :
    x ≤ sortedLoads a k := by
  by_contra hlt
  push Not at hlt
  have hsub : (Finset.univ.filter (fun j : Fin m => x ≤ a j)) ⊆
      (Finset.univ.filter (fun i : Fin m => k.1 < i.1)).image (Tuple.sort a) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(Tuple.sort a).symm j, ?_, Equiv.apply_symm_apply _ _⟩
    by_contra hle
    push Not at hle
    have hmono := sortedLoads_monotone a (show (Tuple.sort a).symm j ≤ k from hle)
    change a ((Tuple.sort a) ((Tuple.sort a).symm j)) ≤ sortedLoads a k at hmono
    rw [Equiv.apply_symm_apply] at hmono
    linarith
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Tuple.sort a).injective] at hle1
  have hdisj := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun i : Fin m => i.1 < k.1 + 1)
  have hlt1 : (Finset.univ.filter (fun i : Fin m => i.1 < k.1 + 1)).card = k.1 + 1 :=
    card_fin_lt m (k.1 + 1) (by omega)
  have heq_f : Finset.univ.filter (fun i : Fin m => ¬ i.1 < k.1 + 1) =
      Finset.univ.filter (fun i : Fin m => k.1 < i.1) := by
    ext i; simp
  rw [heq_f, hlt1, Finset.card_univ, Fintype.card_fin] at hdisj
  omega

/-- Any subset `S` of size at least `k + 1` contains an element with load `≥ sortedLoads a k`. -/
lemma exists_mem_ge_sortedLoads {m : ℕ} (a : Fin m → ℝ) (k : Fin m) (S : Finset (Fin m))
    (hS : k.1 + 1 ≤ S.card) : ∃ j ∈ S, sortedLoads a k ≤ a j := by
  by_contra hall
  push Not at hall
  have hsub : S ⊆ (Finset.univ.filter (fun i : Fin m => i.1 < k.1)).image (Tuple.sort a) := by
    intro j hj
    have hlt := hall j hj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(Tuple.sort a).symm j, ?_, Equiv.apply_symm_apply _ _⟩
    by_contra hge
    push Not at hge
    have hmono := sortedLoads_monotone a (show k ≤ (Tuple.sort a).symm j from hge)
    change sortedLoads a k ≤ a ((Tuple.sort a) ((Tuple.sort a).symm j)) at hmono
    rw [Equiv.apply_symm_apply] at hmono
    linarith
  have hle1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Tuple.sort a).injective, card_fin_lt m k.1 (le_of_lt k.2)] at hle1
  omega

/-- Pointwise increase of a vector increases every order statistic. -/
lemma sortedLoads_mono_of_le {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ j, a j ≤ b j) (k : Fin m) :
    sortedLoads a k ≤ sortedLoads b k := by
  apply le_sortedLoads_of_card_ge b k (sortedLoads a k)
  have hsub : (Finset.univ.filter (fun i : Fin m => k.1 ≤ i.1)).image (Tuple.sort a) ⊆
      Finset.univ.filter (fun j : Fin m => sortedLoads a k ≤ b j) := by
    intro j hj
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rcases hj with ⟨i, hi, rfl⟩
    exact (sortedLoads_monotone a hi).trans (hab _)
  have hcard1 : m - k.1 ≤ ((Finset.univ.filter (fun i : Fin m => k.1 ≤ i.1)).image (Tuple.sort a)).card := by
    rw [Finset.card_image_of_injective _ (Tuple.sort a).injective]
    have hdisj := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m => i.1 < k.1)
    have hlt1 := card_fin_lt m k.1 (le_of_lt k.2)
    have heq_f : Finset.univ.filter (fun i : Fin m => ¬ i.1 < k.1) =
        Finset.univ.filter (fun i : Fin m => k.1 ≤ i.1) := by
      ext i; simp
    rw [heq_f, hlt1, Finset.card_univ, Fintype.card_fin] at hdisj
    omega
  exact hcard1.trans (Finset.card_le_card hsub)

/-- Single-entry update interlacing: increasing one coordinate satisfies `s'_i ≤ s_{i+1}`. -/
lemma sortedLoads_interlace {m : ℕ} (a : Fin m → ℝ) (idx : Fin m) (p : ℝ)
    (i : ℕ) (hi : i + 1 < m) :
    sortedLoads (Function.update a idx (a idx + p)) ⟨i, by omega⟩ ≤
      sortedLoads a ⟨i + 1, hi⟩ := by
  let a' := Function.update a idx (a idx + p)
  apply sortedLoads_le_of_card_le a' ⟨i, by omega⟩ (sortedLoads a ⟨i + 1, hi⟩)
  let T := (Finset.univ.filter (fun r : Fin m => r.1 < i + 2)).image (Tuple.sort a)
  have hTcard : T.card = i + 2 := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ (Tuple.sort a).injective]
    exact card_fin_lt m (i + 2) (by omega)
  have hsub : T.erase idx ⊆ Finset.univ.filter (fun j : Fin m => a' j ≤ sortedLoads a ⟨i + 1, hi⟩) := by
    intro j hj
    rw [Finset.mem_erase] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [a']
    rw [Function.update_of_ne hj.1]
    simp only [T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj.2 with ⟨r, hr, rfl⟩
    exact sortedLoads_monotone a (show r ≤ ⟨i + 1, hi⟩ by change r.1 ≤ i + 1; omega)
  have herase : i + 1 ≤ (T.erase idx).card := by
    have := Finset.pred_card_le_card_erase (s := T) (a := idx)
    omega
  exact herase.trans (Finset.card_le_card hsub)

/-- Strict lexicographic characterization of `Tuple.sort`. -/
lemma tuple_sort_lex_lt {m : ℕ} (f : Fin m → ℝ) {i j : Fin m} (hij : i < j) :
    f (Tuple.sort f i) < f (Tuple.sort f j) ∨
      (f (Tuple.sort f i) = f (Tuple.sort f j) ∧ Tuple.sort f i < Tuple.sort f j) := by
  have hlt : Tuple.graphEquiv₂ f i < Tuple.graphEquiv₂ f j := (Tuple.graphEquiv₂ f).strictMono hij
  rw [Tuple.graphEquiv₂_apply, Tuple.graphEquiv₂_apply] at hlt
  change Prod.Lex (· < ·) (· < ·) (f (Tuple.sort f i), Tuple.sort f i)
    (f (Tuple.sort f j), Tuple.sort f j) at hlt
  exact Prod.lex_def.mp hlt

/-- Positive scaling preserves the sorting permutation `Tuple.sort`. -/
lemma tuple_sort_const_mul {m : ℕ} (a : Fin m → ℝ) {c : ℝ} (hc : 0 < c) :
    Tuple.sort (fun j => c * a j) = Tuple.sort a := by
  let σ₁ := Tuple.sort (fun j => c * a j)
  let σ₂ := Tuple.sort a
  have hsm : StrictMono (fun i : Fin m => σ₁.symm (σ₂ i)) := by
    intro i j hij
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · have : σ₂ j = σ₂ i := σ₁.symm.injective heq
      exact absurd (σ₂.injective this.symm) (ne_of_lt hij)
    · have h1 := tuple_sort_lex_lt (fun k => c * a k) hlt
      have h2 := tuple_sort_lex_lt a hij
      simp only [σ₁, σ₂, Equiv.apply_symm_apply] at h1
      rcases h1 with h1a | ⟨h1b, h1c⟩
      · rcases h2 with h2a | ⟨h2b, _⟩
        · have : c * a (Tuple.sort a i) < c * a (Tuple.sort a j) := mul_lt_mul_of_pos_left h2a hc
          linarith
        · rw [h2b] at h1a; exact lt_irrefl _ h1a
      · have heq_a : a (Tuple.sort a j) = a (Tuple.sort a i) := mul_left_cancel₀ (ne_of_gt hc) h1b
        rcases h2 with h2a | ⟨_, h2c⟩
        · linarith
        · exact lt_asymm h1c h2c
  have hfix : ∀ i : Fin m, σ₁.symm (σ₂ i) = i := by
    have hge : ∀ i : Fin m, i ≤ σ₁.symm (σ₂ i) := fun i => hsm.id_le i
    intro i
    by_contra hne
    have hgt : i < σ₁.symm (σ₂ i) := lt_of_le_of_ne (hge i) (Ne.symm hne)
    have hsum_eq : ∑ k : Fin m, (σ₁.symm (σ₂ k)).1 = ∑ k : Fin m, k.1 :=
      Equiv.sum_comp (σ₂.trans σ₁.symm) (fun k : Fin m => k.1)
    have hsum_lt : ∑ k : Fin m, k.1 < ∑ k : Fin m, (σ₁.symm (σ₂ k)).1 :=
      Finset.sum_lt_sum (fun k _ => hge k) ⟨i, Finset.mem_univ i, hgt⟩
    omega
  ext i
  have h := congrArg σ₁ (hfix i)
  simp only [Equiv.apply_symm_apply] at h
  exact congrArg Fin.val h.symm

lemma sortedLoads_const_mul {m : ℕ} (a : Fin m → ℝ) {c : ℝ} (hc : 0 < c) (i : Fin m) :
    sortedLoads (fun j => c * a j) i = c * sortedLoads a i := by
  simp only [sortedLoads, Function.comp_apply, tuple_sort_const_mul a hc]

/-! ## Exact Parameters and Coordinated Two-Schedule Algorithm (Section 2) -/

def T_val : ℝ := 913 / 1000
def w_val : ℝ := 11 / 20
def c_val : ℝ := 361 / 200
def X_val : ℝ := 9533 / 10000
def K_val : ℝ := 3 / 10
def L_val : ℝ := 39 / 100
def eta_val : ℝ := 1 / 10000
def tA_val : ℝ := 53 / 50
def tB_val : ℝ := 453 / 500
def alpha_val : ℝ := 28 / 53
def beta_val : ℝ := 203 / 453
def C_val : ℝ := 409 / 200
def D_val : ℝ := 167737 / 90000
def xMin_val : ℝ := 463 / 550
def cut_val : ℝ := 911 / 1000
def gammaA_val : ℝ := 44 / 25
def reserve_val : ℝ := 195 / 1000

def km (m : ℕ) : ℕ := (3 * m) / 10
def lm (m : ℕ) : ℕ := (39 * m) / 100

lemma km_pos {m : ℕ} (hm : 10000 ≤ m) : 0 < km m := by unfold km; omega
lemma two_km_lt {m : ℕ} (hm : 10000 ≤ m) : 2 * km m < m := by unfold km; omega
lemma lm_pos {m : ℕ} (hm : 10000 ≤ m) : 0 < lm m := by unfold lm; omega
lemma two_lm_lt {m : ℕ} (hm : 10000 ≤ m) : 2 * lm m < m := by unfold lm; omega

lemma k_bounds {m : ℕ} (hm : 10000 ≤ m) :
    K_val - eta_val ≤ (km m : ℝ) / m ∧ (km m : ℝ) / m ≤ K_val := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have hkm_lo : 3 * m ≤ 10 * km m + 9 := by unfold km; omega
  have hkm_hi : 10 * km m ≤ 3 * m := by unfold km; omega
  have hkm_lo' : 3 * (m : ℝ) ≤ 10 * (km m : ℝ) + 9 := by exact_mod_cast hkm_lo
  have hkm_hi' : 10 * (km m : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hkm_hi
  unfold K_val eta_val
  constructor
  · rw [le_div_iff₀ hm_pos]; nlinarith
  · rw [div_le_iff₀ hm_pos]; linarith

lemma l_bounds {m : ℕ} (hm : 10000 ≤ m) :
    L_val - eta_val ≤ (lm m : ℝ) / m ∧ (lm m : ℝ) / m ≤ L_val := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : (10000 : ℝ) ≤ m := by exact_mod_cast hm
  have hlm_hi : 100 * lm m ≤ 39 * m := by unfold lm; omega
  have hlm_lo : 39 * m ≤ 100 * lm m + 99 := by unfold lm; omega
  have hlm_lo' : 39 * (m : ℝ) ≤ 100 * (lm m : ℝ) + 99 := by exact_mod_cast hlm_lo
  have hlm_hi' : 100 * (lm m : ℝ) ≤ 39 * (m : ℝ) := by exact_mod_cast hlm_hi
  unfold L_val eta_val
  constructor
  · rw [le_div_iff₀ hm_pos]; nlinarith
  · rw [div_le_iff₀ hm_pos]; linarith

/-- Bottom-`bm` mean of a load vector. -/
def bottomMean {m : ℕ} (bm : ℕ) (hbm : bm ≤ m) (loads : Fin m → ℝ) : ℝ :=
  (∑ i : Fin bm, sortedLoads loads ⟨i.1, lt_of_lt_of_le i.2 hbm⟩) / (bm : ℝ)

/-- Sum of the largest `m - bm` loads divided by `m`. -/
def topLambda {m : ℕ} (bm : ℕ) (hbm : bm ≤ m) (loads : Fin m → ℝ) : ℝ :=
  (∑ i : Fin (m - bm), sortedLoads loads ⟨bm + i.1, by omega⟩) / (m : ℝ)

/-- Criticality test `μ > ρ * a_{2bm+1}` (0-indexed rank `2 * bm`). -/
def isCritical {m : ℕ} (bm : ℕ) (h2bm : 2 * bm < m) (ρ : ℝ)
    (loads : Fin m → ℝ) : Prop :=
  bottomMean bm (by omega) loads > ρ * sortedLoads loads ⟨2 * bm, h2bm⟩

/-- Single-step machine selection for a schedule with parameters `(bm, ρ)` and cap `cap`. -/
def schedChoice {m : ℕ} (bm : ℕ) (h2bm : 2 * bm < m) (ρ : ℝ)
    (loads : Fin m → ℝ) (p cap : ℝ) : Fin m :=
  let π := Tuple.sort loads
  if isCritical bm h2bm ρ loads ∧ sortedLoads loads ⟨bm, by omega⟩ + p ≤ cap then
    π ⟨bm, by omega⟩
  else
    π ⟨0, by omega⟩

/-- Coupled cap for schedule `B`: `min(C v, max(D v, D λ / (1 - k X)))`. -/
def coupledCapB (m : ℕ) (hm : 10000 ≤ m) (loadsA' : Fin m → ℝ) (v : ℝ) : ℝ :=
  min (C_val * v)
    (max (D_val * v)
      (D_val * topLambda (km m) (by have := two_km_lt hm; omega) loadsA' /
        (1 - ((km m : ℝ) / (m : ℝ)) * X_val)))

/-- One coupled step updating both virtual deterministic schedules `(A, B)`. -/
def coupledStep (m : ℕ) (hm : 10000 ≤ m)
    (st : (Fin m → ℝ) × (Fin m → ℝ) × ℝ) (p : ℝ) :
    ((Fin m → ℝ) × (Fin m → ℝ) × ℝ) × Fin m × Fin m :=
  let (loadsA, loadsB, work) := st
  let work' := work + p
  let v := work' / (m : ℝ)
  let jA := schedChoice (km m) (two_km_lt hm) alpha_val loadsA p (c_val * v)
  let loadsA' := Function.update loadsA jA (loadsA jA + p)
  let capB := coupledCapB m hm loadsA' v
  let jB := schedChoice (lm m) (two_lm_lt hm) beta_val loadsB p capB
  let loadsB' := Function.update loadsB jB (loadsB jB + p)
  ((loadsA', loadsB', work'), jA, jB)

/-- Coupled state after processing a prefix `hist`. -/
def coupledState (m : ℕ) (hm : 10000 ≤ m) (hist : List ℝ) :
    (Fin m → ℝ) × (Fin m → ℝ) × ℝ :=
  hist.foldl (fun st p => (coupledStep m hm st p).1) (fun _ => 0, fun _ => 0, 0)

/-- Deterministic virtual schedule `A`. -/
def schedA (m : ℕ) (hm : 10000 ≤ m) : DetAlg m where
  assign hist p := (coupledStep m hm (coupledState m hm hist) p).2.1

/-- Deterministic virtual schedule `B`. -/
def schedB (m : ℕ) (hm : 10000 ≤ m) : DetAlg m where
  assign hist p := (coupledStep m hm (coupledState m hm hist) p).2.2

/-- The `(11/20, 9/20)` randomized mixture of `schedA` and `schedB`. -/
def alg1913 (m : ℕ) (hm : 10000 ≤ m) : RandAlg m where
  numBranches := 2
  weights := ![w_val, 1 - w_val]
  algs := ![schedA m hm, schedB m hm]
  weights_nonneg := by
    intro i; fin_cases i <;> simp [w_val] <;> norm_num
  weights_sum := by
    simp [Fin.sum_univ_two, w_val]

lemma coupledState_eq (m : ℕ) (hm : 10000 ≤ m) (σ : List ℝ) :
    coupledState m hm σ = (loadsOf (schedA m hm) σ, loadsOf (schedB m hm) σ, σ.sum) := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton τ p ih =>
    unfold coupledState
    rw [List.foldl_append]
    change (coupledStep m hm (coupledState m hm τ) p).1 = _
    rw [ih, loadsOf_append_singleton, loadsOf_append_singleton, List.sum_append, List.sum_singleton]
    have hA : (schedA m hm).assign τ p =
        (coupledStep m hm (loadsOf (schedA m hm) τ, loadsOf (schedB m hm) τ, τ.sum) p).2.1 := by
      show (coupledStep m hm (coupledState m hm τ) p).2.1 = _
      rw [ih]
    have hB : (schedB m hm).assign τ p =
        (coupledStep m hm (loadsOf (schedA m hm) τ, loadsOf (schedB m hm) τ, τ.sum) p).2.2 := by
      show (coupledStep m hm (coupledState m hm τ) p).2.2 = _
      rw [ih]
    rw [hA, hB]
    rfl

lemma expectedMakespan_alg1913 (m : ℕ) (hm : 10000 ≤ m) (σ : List ℝ) :
    expectedMakespan (by omega) (alg1913 m hm) σ =
      w_val * makespan (by omega) (schedA m hm) σ +
      (1 - w_val) * makespan (by omega) (schedB m hm) σ := by
  unfold expectedMakespan alg1913
  rw [Fin.sum_univ_two]
  rfl

/-! ## Positive Homogeneity of `schedA` and `schedB` -/

lemma bottomMean_const_mul {m : ℕ} (bm : ℕ) (hbm : bm ≤ m) (a : Fin m → ℝ)
    {s : ℝ} (hs : 0 < s) :
    bottomMean bm hbm (fun j => s * a j) = s * bottomMean bm hbm a := by
  unfold bottomMean
  simp_rw [sortedLoads_const_mul a hs, ← Finset.mul_sum, mul_div_assoc]

lemma topLambda_const_mul {m : ℕ} (bm : ℕ) (hbm : bm ≤ m) (a : Fin m → ℝ)
    {s : ℝ} (hs : 0 < s) :
    topLambda bm hbm (fun j => s * a j) = s * topLambda bm hbm a := by
  unfold topLambda
  simp_rw [sortedLoads_const_mul a hs, ← Finset.mul_sum, mul_div_assoc]

lemma isCritical_const_mul {m : ℕ} (bm : ℕ) (h2bm : 2 * bm < m) (ρ : ℝ)
    (a : Fin m → ℝ) {s : ℝ} (hs : 0 < s) :
    isCritical bm h2bm ρ (fun j => s * a j) ↔ isCritical bm h2bm ρ a := by
  unfold isCritical
  rw [bottomMean_const_mul bm (by omega) a hs, sortedLoads_const_mul a hs]
  have : ρ * (s * sortedLoads a ⟨2 * bm, h2bm⟩) = s * (ρ * sortedLoads a ⟨2 * bm, h2bm⟩) := by ring
  rw [this]
  exact mul_lt_mul_iff_right₀ hs

lemma schedChoice_const_mul {m : ℕ} (bm : ℕ) (h2bm : 2 * bm < m) (ρ : ℝ)
    (a : Fin m → ℝ) (p cap : ℝ) {s : ℝ} (hs : 0 < s) :
    schedChoice bm h2bm ρ (fun j => s * a j) (s * p) (s * cap) =
      schedChoice bm h2bm ρ a p cap := by
  unfold schedChoice
  have hle : s * sortedLoads a ⟨bm, by omega⟩ + s * p ≤ s * cap ↔
      sortedLoads a ⟨bm, by omega⟩ + p ≤ cap := by
    rw [← mul_add]
    exact mul_le_mul_iff_right₀ hs
  simp only [tuple_sort_const_mul a hs, isCritical_const_mul bm h2bm ρ a hs,
    sortedLoads_const_mul a hs, hle]

lemma coupledCapB_const_mul (m : ℕ) (hm : 10000 ≤ m) (a : Fin m → ℝ) (v : ℝ)
    {s : ℝ} (hs : 0 < s) :
    coupledCapB m hm (fun j => s * a j) (s * v) = s * coupledCapB m hm a v := by
  unfold coupledCapB
  rw [topLambda_const_mul (km m) _ a hs]
  have h1 : C_val * (s * v) = s * (C_val * v) := by ring
  have h2 : D_val * (s * v) = s * (D_val * v) := by ring
  have h3 : D_val * (s * topLambda (km m) (by have := two_km_lt hm; omega) a) /
      (1 - (km m : ℝ) / (m : ℝ) * X_val) =
      s * (D_val * topLambda (km m) (by have := two_km_lt hm; omega) a /
      (1 - (km m : ℝ) / (m : ℝ) * X_val)) := by ring
  rw [h1, h2, h3, ← mul_max_of_nonneg _ _ (le_of_lt hs), ← mul_min_of_nonneg _ _ (le_of_lt hs)]

lemma coupledState_map_mul (m : ℕ) (hm : 10000 ≤ m) (σ : List ℝ) {s : ℝ} (hs : 0 < s) :
    coupledState m hm (σ.map (s * ·)) =
      (fun j => s * loadsOf (schedA m hm) σ j,
       fun j => s * loadsOf (schedB m hm) σ j,
       s * σ.sum) := by
  induction σ using List.reverseRecOn with
  | nil =>
    simp [coupledState, loadsOf_nil]
  | append_singleton τ p ih =>
    rw [List.map_append, List.map_singleton]
    unfold coupledState
    rw [List.foldl_append]
    change (coupledStep m hm (coupledState m hm (τ.map (s * ·))) (s * p)).1 = _
    rw [ih]
    simp only [coupledStep, loadsOf_append_singleton, List.sum_append, List.sum_singleton]
    have hv : (s * τ.sum + s * p) / (m : ℝ) = s * ((τ.sum + p) / (m : ℝ)) := by ring
    have hc : c_val * (s * ((τ.sum + p) / (m : ℝ))) = s * (c_val * ((τ.sum + p) / (m : ℝ))) := by ring
    have hA_def : (schedA m hm).assign τ p =
        schedChoice (km m) (two_km_lt hm) alpha_val (loadsOf (schedA m hm) τ) p
          (c_val * ((τ.sum + p) / (m : ℝ))) := by
      show (coupledStep m hm (coupledState m hm τ) p).2.1 = _
      rw [coupledState_eq]
      rfl
    have hjA : schedChoice (km m) (two_km_lt hm) alpha_val
        (fun j => s * loadsOf (schedA m hm) τ j) (s * p)
        (c_val * ((s * τ.sum + s * p) / (m : ℝ))) = (schedA m hm).assign τ p := by
      rw [hv, hc, schedChoice_const_mul _ _ _ _ _ _ hs, hA_def]
    have hupdA : Function.update (fun j => s * loadsOf (schedA m hm) τ j)
        ((schedA m hm).assign τ p)
        (s * loadsOf (schedA m hm) τ ((schedA m hm).assign τ p) + s * p) =
        fun j => s * Function.update (loadsOf (schedA m hm) τ)
          ((schedA m hm).assign τ p) (loadsOf (schedA m hm) τ ((schedA m hm).assign τ p) + p) j := by
      ext j
      by_cases h : j = (schedA m hm).assign τ p
      · subst h; simp [mul_add]
      · simp [h]
    have hB_def : (schedB m hm).assign τ p =
        schedChoice (lm m) (two_lm_lt hm) beta_val (loadsOf (schedB m hm) τ) p
          (coupledCapB m hm
            (Function.update (loadsOf (schedA m hm) τ) ((schedA m hm).assign τ p)
              (loadsOf (schedA m hm) τ ((schedA m hm).assign τ p) + p))
            ((τ.sum + p) / (m : ℝ))) := by
      show (coupledStep m hm (coupledState m hm τ) p).2.2 = _
      rw [coupledState_eq]
      change schedChoice (lm m) (two_lm_lt hm) beta_val (loadsOf (schedB m hm) τ) p
        (coupledCapB m hm (Function.update (loadsOf (schedA m hm) τ) _ _) _) = _
      rw [← hA_def]
    have hjB : schedChoice (lm m) (two_lm_lt hm) beta_val
        (fun j => s * loadsOf (schedB m hm) τ j) (s * p)
        (coupledCapB m hm
          (Function.update (fun j => s * loadsOf (schedA m hm) τ j)
            (schedChoice (km m) (two_km_lt hm) alpha_val
              (fun j => s * loadsOf (schedA m hm) τ j) (s * p)
              (c_val * ((s * τ.sum + s * p) / (m : ℝ))))
            (s * loadsOf (schedA m hm) τ
              (schedChoice (km m) (two_km_lt hm) alpha_val
                (fun j => s * loadsOf (schedA m hm) τ j) (s * p)
                (c_val * ((s * τ.sum + s * p) / (m : ℝ)))) + s * p))
          ((s * τ.sum + s * p) / (m : ℝ))) = (schedB m hm).assign τ p := by
      rw [hjA, hupdA, hv, coupledCapB_const_mul m hm _ _ hs, schedChoice_const_mul _ _ _ _ _ _ hs, hB_def]
    refine Prod.ext ?_ (Prod.ext ?_ (by ring))
    · rw [hjA]; exact hupdA
    · rw [hjB]
      ext j
      by_cases h : j = (schedB m hm).assign τ p
      · subst h; simp [mul_add]
      · simp [h]

lemma expectedMakespan_alg1913_scale (m : ℕ) (hm : 10000 ≤ m) (σ : List ℝ)
    {s : ℝ} (hs : 0 < s) :
    expectedMakespan (by omega) (alg1913 m hm) (σ.map (s * ·)) =
      s * expectedMakespan (by omega) (alg1913 m hm) σ := by
  have hst := coupledState_map_mul m hm σ hs
  rw [coupledState_eq m hm (σ.map (s * ·))] at hst
  have hA : loadsOf (schedA m hm) (σ.map (s * ·)) = fun j => s * loadsOf (schedA m hm) σ j :=
    congrArg Prod.fst hst
  have hB : loadsOf (schedB m hm) (σ.map (s * ·)) = fun j => s * loadsOf (schedB m hm) σ j :=
    congrArg (fun x => x.2.1) hst
  have hvec : ∀ a : Fin m → ℝ, vecMakespan (by omega) (fun j => s * a j) = s * vecMakespan (by omega) a := by
    intro a
    rw [← sortedLoads_last_eq_vecMakespan (by omega) (fun j => s * a j),
      ← sortedLoads_last_eq_vecMakespan (by omega) a, sortedLoads_const_mul a hs]
  rw [expectedMakespan_alg1913, expectedMakespan_alg1913]
  unfold makespan
  rw [hA, hB, hvec, hvec]
  ring

end

end RandomizedMakespan1913
