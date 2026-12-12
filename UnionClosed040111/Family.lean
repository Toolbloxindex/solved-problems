module

public import UnionClosed040111.Entropy

@[expose] public section

namespace UnionClosed040111
open Finset
noncomputable section

universe u

abbrev Word (ι : Type u) := ι → Bool
abbrev Pair (ι : Type u) := Word ι × Word ι

variable {ι : Type u}

def join (ab : Pair ι) : Word ι := fun i => ab.1 i || ab.2 i
def arm (b : Bool) (ab : Pair ι) := if b then ab.1 else ab.2

variable [Fintype ι] [DecidableEq ι]

/-- Joint law of the two words, their union, and the shared label vector. -/
def shared (μ : Dist (Pair ι × Word ι)) : Dist (Pair ι × Pair ι) :=
  μ.map fun p => (p.1, join p.1, p.2)

/-- The arms are selected once for the entire word. -/
def returned (μ : Dist (Pair ι × Word ι)) (j k : Bool) : Dist (Word ι) :=
  (shared μ).condIndepCopy.map (fun p => join (arm j p.1.1, arm k p.1.2))

def labelledGain (X : Dist (Word ι)) : Prop :=
  ∃ μ : Dist (Pair ι × Word ι), μ.fst = X.prod X ∧
    (1 + 1 / 10000000) * H X ≤
      3 / 7 * H ((X.prod X).map join) +
      4 / 7 * ((∑ j : Bool, ∑ k : Bool, H (returned μ j k)) / 4)

def LabelledInequality (ι : Type u) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ X : Dist (Word ι), (∀ i : ι, 59889 / 100000 ≤ (X.map (fun x => x i)).p false) →
    labelledGain X

theorem map_preimage_pos {α β : Type*} [Fintype α] [Fintype β]
    (X : Dist α) (f : α → β) (y : β) (h : 0 < (X.map f).p y) :
    ∃ x, 0 < X.p x ∧ f x = y := by
  classical
  by_contra! h'
  rw [Dist.map_p] at h
  exact h.ne' (sum_eq_zero fun x hx => le_antisymm
    (le_of_not_gt fun hpos => h' x hpos (mem_filter.mp hx).2) (X.nonneg x))

theorem map_pos_at {α β : Type*} [Fintype α] [Fintype β]
    (X : Dist α) (f : α → β) (x : α) (hx : 0 < X.p x) :
    0 < (X.map f).p (f x) := by
  classical
  rw [Dist.map_p]
  exact hx.trans_le (single_le_sum (fun y _ => X.nonneg y)
    (mem_filter.mpr ⟨mem_univ _, rfl⟩))

theorem gain_impossible (S : Finset (Word ι)) (hne : S.Nonempty)
    (hcard : 1 < S.card) (hclosed : ∀ a ∈ S, ∀ b ∈ S, join (a,b) ∈ S) :
    ¬ labelledGain (Dist.uniform S hne) := by
  classical
  let X := Dist.uniform S hne
  rintro ⟨μ, hμ, hgain⟩
  have memX (x) (hx : 0 < X.p x) : x ∈ S := by
    by_contra h
    simp [X, Dist.uniform_p, h] at hx
  have memP (p : Pair ι) (hp : 0 < (X.prod X).p p) : p.1 ∈ S ∧ p.2 ∈ S := by
    exact ⟨memX _ (hp.trans_le (by simpa using (X.prod X).p_le_fst p.1 p.2)),
      memX _ (hp.trans_le (by simpa using (X.prod X).p_le_snd p.1 p.2))⟩
  have hZ : H ((X.prod X).map join) ≤ Real.logb 2 S.card := by
    apply H_le_log_supp _ hne
    intro w hw
    obtain ⟨p,hp,rfl⟩ := map_preimage_pos _ _ _ hw
    exact hclosed _ (memP p hp).1 _ (memP p hp).2
  have memArm (b) (p) (hp : 0 < (shared μ).p p) : arm b p.1 ∈ S := by
    obtain ⟨⟨a,l⟩,ha,rfl⟩ := map_preimage_pos μ _ _ hp
    have hpa := ha.trans_le (μ.p_le_fst a l)
    rw [hμ] at hpa
    cases b
    · exact (memP a hpa).2
    · exact (memP a hpa).1
  have hU (j k) : H (returned μ j k) ≤ Real.logb 2 S.card := by
    apply H_le_log_supp _ hne
    intro w hw
    obtain ⟨p,hp,rfl⟩ := map_preimage_pos (shared μ).condIndepCopy _ _ hw
    have h1 := map_pos_at _ (fun x => (x.1.1,x.2)) p hp
    have h2 := map_pos_at _ (fun x => (x.1.2,x.2)) p hp
    rw [Dist.condIndepCopy_map_fst] at h1
    rw [Dist.condIndepCopy_map_snd] at h2
    exact hclosed _ (memArm j _ h1) _ (memArm k _ h2)
  have hpos : 0 < Real.logb 2 S.card :=
    div_pos (Real.log_pos (by exact_mod_cast hcard)) (Real.log_pos (by norm_num))
  rw [H_uniform] at hgain
  simp only [Fintype.sum_bool] at hgain
  linarith [hU true true, hU true false, hU false true, hU false false]

theorem uniform_bit (S : Finset (Word ι)) (hne : S.Nonempty) (i : ι) :
    ((Dist.uniform S hne).map (fun x => x i)).p true =
      ((S.filter (fun x => x i = true)).card : ℝ) / S.card := by
  classical
  have h := (Dist.uniform S hne).sum_map (fun x => x i) (fun b => if b then 1 else 0)
  rw [Fintype.sum_bool] at h
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_zero, add_zero] at h
  rw [h]
  simp [Dist.uniform_p, ← ite_and, ← Finset.sum_filter, div_eq_mul_inv]
  left
  apply congrArg Finset.card
  ext x
  simp [and_comm]

variable {α : Type u} [DecidableEq α]

def code (F : Finset (Finset α)) (A : Finset α) : Word ↥(F.biUnion id) :=
  fun i => decide (i.val ∈ A)

theorem code_inj (F : Finset (Finset α)) : Set.InjOn (code F) ↑F := by
  intro A hA B hB h
  ext x
  constructor
  · intro hx
    let i : ↥(F.biUnion id) := ⟨x, mem_biUnion.mpr ⟨A,hA,hx⟩⟩
    have := congrFun h i
    simpa [code, i, hx, eq_comm] using this
  · intro hx
    let i : ↥(F.biUnion id) := ⟨x, mem_biUnion.mpr ⟨B,hB,hx⟩⟩
    have := congrFun h i
    simpa [code, i, hx] using this

/-- Family reduction, including nonempty singletons and arbitrary ambient types. -/
theorem frequency_of_labelled
    (gain : ∀ (ι : Type u) [Fintype ι] [DecidableEq ι], LabelledInequality ι)
    (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, 100000 * (F.filter (fun A => x ∈ A)).card > 40111 * F.card := by
  obtain ⟨A,hA,x,hx⟩ := hne
  have hF : F.Nonempty := ⟨A,hA⟩
  by_cases hn : F.card ≤ 1
  · have hpos := card_pos.mpr (show (F.filter (fun B => x ∈ B)).Nonempty from
      ⟨A,mem_filter.mpr ⟨hA,hx⟩⟩)
    exact ⟨x, by omega⟩
  let S := F.image (code F)
  have hc : S.card = F.card := card_image_of_injOn (code_inj F)
  have hs : S.Nonempty := hF.image _
  have hu : ∀ a ∈ S, ∀ b ∈ S, join (a,b) ∈ S := by
    intro a ha b hb
    obtain ⟨B,hB,rfl⟩ := mem_image.mp ha
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hb
    refine mem_image.mpr ⟨B ∪ C, hclosed B hB C hC, ?_⟩
    funext j
    simp [code,join]
  by_contra! h
  apply gain_impossible S hs (by omega) hu
  apply gain
  intro i
  have count : (S.filter (fun w => w i = true)).card =
      (F.filter (fun B => i.val ∈ B)).card := by
    unfold S
    rw [filter_image]
    simp only [code, decide_eq_true_eq]
    exact card_image_of_injOn ((code_inj F).mono (filter_subset _ _))
  have small := h i.val
  have total := ((Dist.uniform S hs).map (fun w => w i)).sum_eq_one
  rw [Fintype.sum_bool, uniform_bit, count, hc] at total
  have bound : ((F.filter (fun B => i.val ∈ B)).card : ℝ) / F.card ≤ 40111 / 100000 := by
    have hp : (0 : ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
    rw [div_le_div_iff₀ hp (by norm_num), mul_comm]
    exact_mod_cast small
  linarith

end
end UnionClosed040111
