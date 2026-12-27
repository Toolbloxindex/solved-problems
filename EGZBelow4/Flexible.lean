module

public import EGZBelow4.Asymptotics
public import Mathlib.Data.List.Sort
public import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace EGZBelow4

open Finset

/-!
# Flexible Unequal Subspaces, Degree-Splitting, Pruning, and Optimal Prime-Layer Chains (Theorem 2)

This module proves all remaining parts of **Theorem 2 (`thm:flex`)**:
- **(b) Degree-splitting and coordinate-capacity pruning (eq. (3.1))**:
  For a mixed `p`-group `G = Pi i : Fin n, ZMod (p^(e_i))` with `Q = p^k` divisible by `exp(G)`,
  `S = Q * D + r`, `h = Q - r`, `D >= 1`, `t < h`, and any coordinate subset `U`:
  `s_Q(G) + t * A(D) + (2Q - 2 - t) * E_U <= 1 + 2 * (Q - 1) * B(D)`.
  Specializes to `U = ∅, t = theta` (`s(G) <= 1 + 2 * (Q - 1) * B(D) - theta * A(D)`) and
  recovers Harborth's exact value `s(F_2^n) = 2^n + 1` (both upper and lower bounds) for all `n >= 1`.
- **(c) Optimal prime-layer chains for general finite abelian groups (eq. (3.2))**:
  Exact chain cost formula, adjacent-swap difference identity, global optimality of sorting layers
  in nonincreasing order of `C_t = 2 * b_q(r_{q, j})`, strict improvement whenever some invariant
  factor `m_i < m`, and concrete witnesses `s(C_2 ⊕ C_6 ⊕ C_12) <= 45` and
  `s(C_2^8 ⊕ C_64) <= 205`.
-/

section DegreeSplitAndPruning

/-- Capacity `c_U = sum_{i in U} (q_i - 1)` of a coordinate subset `U`. -/
def subsetCap {n : ℕ} (q : Fin n → ℕ) (U : Finset (Fin n)) : ℕ :=
  ∑ i ∈ U, (q i - 1)

/-- Number `E_U` of reduced monomials of exact degree `D` with `U`-degree at least `a`. -/
def prunedCount {n : ℕ} (q : Fin n → ℕ) (U : Finset (Fin n)) (D a : ℕ) : ℕ :=
  ((redExpBox q).filter (fun α => expDeg α = D ∧ a ≤ ∑ i ∈ U, α i)).card

lemma prunedCount_le_layerCount {n : ℕ} (q : Fin n → ℕ) (U : Finset (Fin n)) (D a : ℕ) :
    prunedCount q U D a ≤ layerCount q D :=
  Finset.card_le_card fun α hα => by
    rcases Finset.mem_filter.mp hα with ⟨hbox, hdeg, _⟩
    exact Finset.mem_filter.mpr ⟨hbox, hdeg⟩

lemma layerCount_le_boxCount {n : ℕ} (q : Fin n → ℕ) (D : ℕ) :
    layerCount q D ≤ boxCount q D :=
  Finset.card_le_card fun α hα => by
    rcases Finset.mem_filter.mp hα with ⟨hbox, hdeg⟩
    exact Finset.mem_filter.mpr ⟨hbox, hdeg.le⟩

/-- Multilinear vanishing helper: if every product of spanning generators vanishes, then every
product of elements from the spans vanishes. -/
lemma prod_eq_zero_of_span_generators {R ι : Type*} [CommRing R] {F : Type*} [Field F]
    [Algebra F R] (s : Finset ι) (S : ι → Set R)
    (hgen : ∀ f : ι → R, (∀ j ∈ s, f j ∈ S j) → ∏ j ∈ s, f j = 0) :
    ∀ y : ι → R, (∀ j ∈ s, y j ∈ Submodule.span F (S j)) → ∏ j ∈ s, y j = 0 := by
  classical
  suffices haux : ∀ (s : Finset ι) (y : ι → R) (rest : R),
      (∀ f : ι → R, (∀ j ∈ s, f j ∈ S j) → (∏ j ∈ s, f j) * rest = 0) →
      (∀ j ∈ s, y j ∈ Submodule.span F (S j)) →
      (∏ j ∈ s, y j) * rest = 0 by
    intro y hy
    simpa using haux s y 1 (fun f hf => by simpa using hgen f hf) hy
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro y rest hgen' _
    simpa using hgen' (fun _ => 0) (fun j hj => (Finset.notMem_empty j hj).elim)
  | @insert a s ha ih =>
    intro y rest hgen' hy
    rw [Finset.prod_insert ha, mul_assoc]
    have hya : y a ∈ Submodule.span F (S a) := hy a (Finset.mem_insert_self a s)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hya
    · intro g hg
      have hcomm : g * ((∏ j ∈ s, y j) * rest) = (∏ j ∈ s, y j) * (g * rest) := by ring
      rw [hcomm]
      refine ih y (g * rest) ?_ (fun j hj => hy j (Finset.mem_insert_of_mem hj))
      intro f hf
      have hf' := hgen' (Function.update f a g) (fun j hj => by
        rcases Finset.mem_insert.mp hj with rfl | hjs
        · simpa using hg
        · have hja : j ≠ a := fun h => ha (h ▸ hjs)
          simpa [Function.update_of_ne hja] using hf j hjs)
      rw [Finset.prod_insert ha, Function.update_self] at hf'
      have hcongr : ∏ j ∈ s, Function.update f a g j = ∏ j ∈ s, f j :=
        Finset.prod_congr rfl fun j hj =>
          Function.update_of_ne (fun (h : j = a) => ha (h ▸ hj)) g f
      rw [hcongr] at hf'
      calc
        (∏ j ∈ s, f j) * (g * rest) = g * (∏ j ∈ s, f j) * rest := by ring
        _ = 0 := hf'
    · simp
    · intro u v _ _ hu hv
      rw [add_mul, hu, hv, add_zero]
    · intro c u _ hu
      rw [smul_mul_assoc, hu, smul_zero]

/-- **Theorem 2(b) (`thm:flex`(b))**: Degree-splitting and coordinate-capacity pruning for any
mixed `p`-group `G = PGroup p e` and any `p`-power `Q = p^k` divisible by `exp(G)`.
Proves the additive form of eq. (3.1). -/
theorem sLenConst_cap_prune_add {p n k : ℕ} [Fact p.Prime] (e : Fin n → ℕ)
    (hek : ∀ i, e i ≤ k)
    (hD : 1 ≤ olsonCap (qOf p e) / p ^ k)
    (t : ℕ) (ht : t < p ^ k - olsonCap (qOf p e) % p ^ k)
    (U : Finset (Fin n)) :
    have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
    let Q := p ^ k
    let S := olsonCap (qOf p e)
    let D := S / Q
    let h := Q - S % Q
    let a := subsetCap (qOf p e) U / (h - t) + 1
    sLenConst (PGroup p e) Q + t * layerCount (qOf p e) D +
      (2 * Q - 2 - t) * prunedCount (qOf p e) U D a ≤
      1 + 2 * (Q - 1) * boxCount (qOf p e) D := by
  have hp : p.Prime := Fact.out
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp.pos (e i)).ne'⟩
  set Q := p ^ k with hQ_def
  set S := olsonCap (qOf p e) with hS_def
  set D := S / Q with hD_def
  set r := S % Q with hr_def
  set h := Q - r with hh_def
  set a := subsetCap (qOf p e) U / (h - t) + 1 with ha_def
  have hQpos : 1 ≤ Q := Nat.one_le_pow k p hp.pos
  have hr_lt : r < Q := Nat.mod_lt S hQpos
  have hS_eq : Q * D + r = S := Nat.div_add_mod S Q
  have hht_pos : 0 < h - t := by omega
  have ht_le_2Q : t ≤ 2 * Q - 2 := by omega
  let P_low : Finset (Fin n → ℕ) := (redExpBox (qOf p e)).filter (fun α => D ≤ expDeg α)
  let P_prune : Finset (Fin n → ℕ) :=
    (redExpBox (qOf p e)).filter (fun α => D + 1 ≤ expDeg α ∨ (expDeg α = D ∧ a ≤ ∑ i ∈ U, α i))
  let I_low : Submodule (ZMod p) (GroupRing p (PGroup p e)) :=
    Submodule.span (ZMod p) (Tmonom p e '' (P_low : Set (Fin n → ℕ)))
  let I_prune : Submodule (ZMod p) (GroupRing p (PGroup p e)) :=
    Submodule.span (ZMod p) (Tmonom p e '' (P_prune : Set (Fin n → ℕ)))
  have hfinrank_span : ∀ P : Finset (Fin n → ℕ), P ⊆ redExpBox (qOf p e) →
      Module.finrank (ZMod p) (Submodule.span (ZMod p) (Tmonom p e '' (P : Set (Fin n → ℕ)))) = P.card := by
    intro P hP
    let Psub : Finset {α // α ∈ redExpBox (qOf p e)} :=
      Finset.univ.filter (fun α => α.1 ∈ P)
    have hImg : Tmonom p e '' (P : Set (Fin n → ℕ)) = Set.range (fun α : Psub => Tmonom p e α.1.1) := by
      ext x
      simp only [Set.mem_image, Finset.mem_coe, Set.mem_range]
      constructor
      · rintro ⟨α, hα, rfl⟩
        exact ⟨⟨⟨α, hP hα⟩, by simp [Psub, hα]⟩, rfl⟩
      · rintro ⟨⟨⟨α, hαbox⟩, hmem⟩, rfl⟩
        simp only [Psub, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact ⟨α, hmem, rfl⟩
    rw [hImg]
    have hli : LinearIndependent (ZMod p) (fun α : Psub => Tmonom p e α.1.1) :=
      (linearIndependent_Tmonom (p := p) e).comp (fun α : Psub => α.1) Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe]
    rw [← Finset.card_image_of_injective Psub Subtype.val_injective]
    congr 1
    refine Finset.ext fun α => ?_
    simp only [Psub, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨β, _⟩, hβP, rfl⟩; exact hβP
    · intro hαP; exact ⟨⟨α, hP hαP⟩, hαP, rfl⟩
  have htot : Module.finrank (ZMod p) (GroupRing p (PGroup p e)) = (redExpBox (qOf p e)).card := by
    rw [finrank_groupRing, card_PGroup hp.pos e, card_redExpBox]
  have hquot_low : Module.finrank (ZMod p) (GroupRing p (PGroup p e) ⧸ I_low) =
      boxCount (qOf p e) D - layerCount (qOf p e) D := by
    have hadd := Submodule.finrank_quotient_add_finrank I_low
    have hfr : Module.finrank (ZMod p) I_low = P_low.card :=
      hfinrank_span P_low (Finset.filter_subset _ _)
    have hpart := Finset.card_filter_add_card_filter_not (s := redExpBox (qOf p e))
      (p := fun α => D ≤ expDeg α)
    change P_low.card + _ = _ at hpart
    have hcomp : ((redExpBox (qOf p e)).filter (fun α => ¬ D ≤ expDeg α)).card =
        boxCount (qOf p e) (D - 1) := by
      unfold boxCount
      congr 1
      refine Finset.ext fun α => ?_
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    have hsub : boxCount (qOf p e) D - layerCount (qOf p e) D = boxCount (qOf p e) (D - 1) := by
      have hlayer := layerCount_eq_boxCount_sub (qOf p e) hD
      have hmono := boxCount_mono (qOf p e) (Nat.sub_le D 1)
      omega
    omega
  have hquot_prune : Module.finrank (ZMod p) (GroupRing p (PGroup p e) ⧸ I_prune) =
      boxCount (qOf p e) D - prunedCount (qOf p e) U D a := by
    have hadd := Submodule.finrank_quotient_add_finrank I_prune
    have hfr : Module.finrank (ZMod p) I_prune = P_prune.card :=
      hfinrank_span P_prune (Finset.filter_subset _ _)
    have hpart := Finset.card_filter_add_card_filter_not (s := redExpBox (qOf p e))
      (p := fun α => D + 1 ≤ expDeg α ∨ (expDeg α = D ∧ a ≤ ∑ i ∈ U, α i))
    change P_prune.card + _ = _ at hpart
    let Bset := (redExpBox (qOf p e)).filter (fun α => expDeg α ≤ D)
    let Eset := (redExpBox (qOf p e)).filter (fun α => expDeg α = D ∧ a ≤ ∑ i ∈ U, α i)
    have hEsub : Eset ⊆ Bset := fun α hα => by
      rcases Finset.mem_filter.mp hα with ⟨h1, h2, _⟩
      exact Finset.mem_filter.mpr ⟨h1, h2.le⟩
    have hcomp_eq : (redExpBox (qOf p e)).filter
        (fun α => ¬ (D + 1 ≤ expDeg α ∨ (expDeg α = D ∧ a ≤ ∑ i ∈ U, α i))) = Bset \ Eset := by
      refine Finset.ext fun α => ?_
      simp only [Bset, Eset, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, hnot⟩
        push Not at hnot
        refine ⟨⟨h1, by omega⟩, fun ⟨_, hdeg, hU⟩ => ?_⟩
        have := hnot.2 hdeg
        omega
      · rintro ⟨⟨h1, hle⟩, hnot⟩
        refine ⟨h1, ?_⟩
        rintro (hgt | ⟨hdeg, hU⟩)
        · omega
        · exact hnot ⟨h1, hdeg, hU⟩
    have hdiff := Finset.card_sdiff_add_card_eq_card hEsub
    rw [hcomp_eq] at hpart
    have hB : Bset.card = boxCount (qOf p e) D := rfl
    have hE : Eset.card = prunedCount (qOf p e) U D a := rfl
    omega
  let I : Fin (2 * Q - 2) → Submodule (ZMod p) (GroupRing p (PGroup p e)) :=
    fun j => if j.1 < t then I_low else I_prune
  let b : Fin (2 * Q - 2) → ℕ :=
    fun j => if j.1 < t then boxCount (qOf p e) D - layerCount (qOf p e) D
      else boxCount (qOf p e) D - prunedCount (qOf p e) U D a
  have hI_prod : ∀ E : Finset (Fin (2 * Q - 2)), E.card = Q →
      ∀ y : Fin (2 * Q - 2) → GroupRing p (PGroup p e),
        (∀ j ∈ E, y j ∈ I j) → ∏ j ∈ E, y j = 0 := by
    intro E hEcard y hy
    let Sgen : Fin (2 * Q - 2) → Set (GroupRing p (PGroup p e)) := fun j =>
      if j.1 < t then Tmonom p e '' (P_low : Set (Fin n → ℕ))
      else Tmonom p e '' (P_prune : Set (Fin n → ℕ))
    have hy' : ∀ j ∈ E, y j ∈ Submodule.span (ZMod p) (Sgen j) := by
      intro j hj
      have hj' := hy j hj
      dsimp only [I, Sgen] at hj' ⊢
      split_ifs at hj' ⊢ <;> exact hj'
    refine prod_eq_zero_of_span_generators (F := ZMod p) E Sgen ?_ y hy'
    intro f hf
    have hex : ∀ j : Fin (2 * Q - 2), j ∈ E →
        ∃ α : Fin n → ℕ, α ∈ redExpBox (qOf p e) ∧ D ≤ expDeg α ∧
          (t ≤ j.1 → expDeg α = D → a ≤ ∑ i ∈ U, α i) ∧ f j = Tmonom p e α := by
      intro j hj
      have hfj := hf j hj
      dsimp only [Sgen] at hfj
      split_ifs at hfj with hjt
      · rcases hfj with ⟨α, hα, hfeq⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hα) with ⟨hbox, hdeg⟩
        exact ⟨α, hbox, hdeg, fun hge => (by omega), hfeq.symm⟩
      · rcases hfj with ⟨α, hα, hfeq⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hα) with ⟨hbox, hcond⟩
        refine ⟨α, hbox, ?_, ?_, hfeq.symm⟩
        · rcases hcond with hgt | ⟨heq, _⟩ <;> omega
        · intro _ heq
          rcases hcond with hgt | ⟨_, hU⟩
          · omega
          · exact hU
    let α : Fin (2 * Q - 2) → (Fin n → ℕ) := fun j =>
      if hj : j ∈ E then Classical.choose (hex j hj) else fun _ => 0
    have hα_spec : ∀ j (hj : j ∈ E),
        α j ∈ redExpBox (qOf p e) ∧ D ≤ expDeg (α j) ∧
        (t ≤ j.1 → expDeg (α j) = D → a ≤ ∑ i ∈ U, α j i) ∧ f j = Tmonom p e (α j) := by
      intro j hj
      simp only [α, dite_eq_left hj]
      exact Classical.choose_spec (hex j hj)
    have hprod_eq : ∏ j ∈ E, f j = Tmonom p e (fun i => ∑ j ∈ E, α j i) := by
      have hcongr : ∏ j ∈ E, f j = ∏ j ∈ E, Tmonom p e (α j) :=
        Finset.prod_congr rfl fun j hj => (hα_spec j hj).2.2.2
      rw [hcongr]
      have haux : ∀ s : Finset (Fin (2 * Q - 2)),
          ∏ j ∈ s, Tmonom p e (α j) = Tmonom p e (fun i => ∑ j ∈ s, α j i) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp [Tmonom_zero]
        | insert j s hj ih =>
          rw [Finset.prod_insert hj, ih, Tmonom_mul]
          congr 1
          ext i
          rw [Finset.sum_insert hj]
      exact haux E
    rw [hprod_eq]
    apply Tmonom_eq_zero_of_not_mem e
    let β : Fin n → ℕ := fun i => ∑ j ∈ E, α j i
    let ED : Finset (Fin (2 * Q - 2)) := E.filter (fun j => expDeg (α j) = D)
    by_cases hED : ED.card < h
    · intro hmem
      have hdeg_le : expDeg β ≤ S := expDeg_le_olsonCap hmem
      have hdeg_eq : expDeg β = ∑ j ∈ E, expDeg (α j) := by
        unfold expDeg β
        rw [Finset.sum_comm]
      have hsplit : ∑ j ∈ E, expDeg (α j) =
          ∑ j ∈ ED, expDeg (α j) + ∑ j ∈ E.filter (fun j => ¬ expDeg (α j) = D), expDeg (α j) :=
        (Finset.sum_filter_add_sum_filter_not E (fun j => expDeg (α j) = D) (fun j => expDeg (α j))).symm
      have hcard_split : ED.card + (E.filter (fun j => ¬ expDeg (α j) = D)).card = Q := by
        rw [Finset.card_filter_add_card_filter_not, hEcard]
      have hlow_sum : ∑ j ∈ ED, expDeg (α j) = ED.card * D := by
        have hc : ∀ j ∈ ED, expDeg (α j) = D := fun j hj => (Finset.mem_filter.mp hj).2
        rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
      have hhigh_sum : (E.filter (fun j => ¬ expDeg (α j) = D)).card * (D + 1) ≤
          ∑ j ∈ E.filter (fun j => ¬ expDeg (α j) = D), expDeg (α j) := by
        calc
          (E.filter (fun j => ¬ expDeg (α j) = D)).card * (D + 1)
              = ∑ _j ∈ E.filter (fun j => ¬ expDeg (α j) = D), (D + 1) := by simp
          _ ≤ ∑ j ∈ E.filter (fun j => ¬ expDeg (α j) = D), expDeg (α j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            rcases Finset.mem_filter.mp hj with ⟨hjE, hne⟩
            have hge := (hα_spec j hjE).2.1
            omega
      have htot_ge : Q * D + (Q - ED.card) ≤ expDeg β := by
        rw [hdeg_eq, hsplit, hlow_sum]
        have hhi_card : (E.filter (fun j => ¬ expDeg (α j) = D)).card = Q - ED.card := by omega
        rw [hhi_card] at hhigh_sum
        have hmul : ED.card * D + (Q - ED.card) * (D + 1) = Q * D + (Q - ED.card) := by
          zify [show ED.card ≤ Q by omega]
          ring
        omega
      omega
    · intro hmem
      have hED_ge : h ≤ ED.card := le_of_not_gt hED
      let ED_low := ED.filter (fun j => j.1 < t)
      let ED_prune := ED.filter (fun j => ¬ j.1 < t)
      have hED_part : ED_low.card + ED_prune.card = ED.card :=
        Finset.card_filter_add_card_filter_not (s := ED) (p := fun j => j.1 < t)
      have hED_low_le : ED_low.card ≤ t := by
        have hsub : ED_low ⊆ Finset.univ.filter (fun j : Fin (2 * Q - 2) => j.1 < t) :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hcard_t : (Finset.univ.filter (fun j : Fin (2 * Q - 2) => j.1 < t)).card = t := by
          have heq : Finset.univ.filter (fun j : Fin (2 * Q - 2) => j.1 < t) =
              Finset.univ.map (Fin.castLEEmb ht_le_2Q) := by
            refine Finset.ext fun j => ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
              Fin.castLEEmb_apply]
            constructor
            · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
            · rintro ⟨x, rfl⟩; exact x.isLt
          rw [heq, Finset.card_map, Finset.card_fin]
        exact (Finset.card_le_card hsub).trans hcard_t.le
      have hED_prune_ge : h - t ≤ ED_prune.card := by omega
      have hU_le_cap : ∑ i ∈ U, β i ≤ subsetCap (qOf p e) U := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hi : β i < qOf p e i := (mem_redExpBox.mp hmem) i
        omega
      have hU_ge : (h - t) * a ≤ ∑ i ∈ U, β i := by
        calc
          (h - t) * a ≤ ED_prune.card * a := Nat.mul_le_mul_right a hED_prune_ge
          _ = ∑ _j ∈ ED_prune, a := by simp
          _ ≤ ∑ j ∈ ED_prune, ∑ i ∈ U, α j i := by
            refine Finset.sum_le_sum fun j hj => ?_
            rcases Finset.mem_filter.mp hj with ⟨hjED, hjge⟩
            rcases Finset.mem_filter.mp hjED with ⟨hjE, hjdeg⟩
            exact (hα_spec j hjE).2.2.1 (by omega) hjdeg
          _ ≤ ∑ j ∈ E, ∑ i ∈ U, α j i := by
            have hsub : ED_prune ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
          _ = ∑ i ∈ U, β i := by
            unfold β
            rw [Finset.sum_comm]
      have ha_strict : subsetCap (qOf p e) U < (h - t) * a := by
        rw [ha_def, mul_add, mul_one, mul_comm (h - t)]
        exact Nat.lt_div_mul_add hht_pos
      omega
  have hsum_b : ∑ j : Fin (2 * Q - 2), b j =
      t * (boxCount (qOf p e) D - layerCount (qOf p e) D) +
      (2 * Q - 2 - t) * (boxCount (qOf p e) D - prunedCount (qOf p e) U D a) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (2 * Q - 2) => j.1 < t) b]
    have hcard_t : (Finset.univ.filter (fun j : Fin (2 * Q - 2) => j.1 < t)).card = t := by
      have heq : Finset.univ.filter (fun j : Fin (2 * Q - 2) => j.1 < t) =
          Finset.univ.map (Fin.castLEEmb ht_le_2Q) := by
        refine Finset.ext fun j => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
        constructor
        · intro hj; exact ⟨⟨j.1, hj⟩, rfl⟩
        · rintro ⟨x, rfl⟩; exact x.isLt
      rw [heq, Finset.card_map, Finset.card_fin]
    have hcard_not : (Finset.univ.filter (fun j : Fin (2 * Q - 2) => ¬ j.1 < t)).card =
        2 * Q - 2 - t := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (2 * Q - 2)))) (p := fun j => j.1 < t)
      rw [hcard_t, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have hs1 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * Q - 2) => j.1 < t), b j =
        t * (boxCount (qOf p e) D - layerCount (qOf p e) D) := by
      have hc : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * Q - 2) => j.1 < t),
          b j = boxCount (qOf p e) D - layerCount (qOf p e) D := fun j hj => by
        simp [b, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_t, smul_eq_mul]
    have hs2 : ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * Q - 2) => ¬ j.1 < t), b j =
        (2 * Q - 2 - t) * (boxCount (qOf p e) D - prunedCount (qOf p e) U D a) := by
      have hc : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * Q - 2) => ¬ j.1 < t),
          b j = boxCount (qOf p e) D - prunedCount (qOf p e) U D a := fun j hj => by
        simp [b, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard_not, smul_eq_mul]
    rw [hs1, hs2]
  set N := 1 + ∑ j : Fin (2 * Q - 2), b j
  have hhas : HasZeroSumLen (PGroup p e) Q N := by
    intro seq
    let Y : Fin N → GroupRing p (PGroup p e) := fun i => Xbasis (seq i)
    have haug : ∀ i, augHom p (PGroup p e) (Y i) = 1 := fun i => augHom_Xbasis (seq i)
    have htors : ∀ i, ∀ g ∈ (Y i).coeff.support, (p ^ k) • g = 0 := by
      intro i g _
      ext idx
      rcases Nat.pow_dvd_pow p (hek idx) with ⟨m, hm⟩
      simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, hm, Nat.cast_mul,
        ZMod.natCast_self, zero_mul]
    have hb : ∀ j : Fin (2 * Q - 2),
        Module.finrank (ZMod p)
          (Submodule.span (ZMod p)
            (Set.range fun i => Submodule.Quotient.mk (p := I j) (Y i))) ≤ b j := by
      intro j
      have hfr : Module.finrank (ZMod p) (GroupRing p (PGroup p e) ⧸ I j) = b j := by
        by_cases hjt : j.1 < t
        · have hIeq : I j = I_low := ite_eq_left hjt
          rw [(Submodule.quotEquivOfEq (I j) I_low hIeq).finrank_eq, hquot_low]
          simp [b, hjt]
        · have hIeq : I j = I_prune := ite_eq_right hjt
          rw [(Submodule.quotEquivOfEq (I j) I_prune hIeq).finrank_eq, hquot_prune]
          simp [b, hjt]
      exact (Submodule.finrank_le _).trans hfr.le
    rcases unequal_subspace_extraction Y haug htors I hI_prod b hb le_rfl with
      ⟨Sidx, g, hScard, hg_supp, hg_sum⟩
    refine ⟨Sidx, hScard, ?_⟩
    rw [← hg_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hmem := hg_supp i hi
    simp only [Y, Xbasis, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
      Finsupp.single_apply] at hmem
    by_contra hne
    exact hmem (ite_eq_right hne)
  have hle : sLenConst (PGroup p e) Q ≤ N := sLenConst_le hhas
  have hA_le_B : layerCount (qOf p e) D ≤ boxCount (qOf p e) D := layerCount_le_boxCount _ _
  have hE_le_B : prunedCount (qOf p e) U D a ≤ boxCount (qOf p e) D :=
    (prunedCount_le_layerCount _ _ _ _).trans hA_le_B
  have h2Q_ge : 2 ≤ 2 * Q := by omega
  have hident :
      N + t * layerCount (qOf p e) D + (2 * Q - 2 - t) * prunedCount (qOf p e) U D a =
      1 + 2 * (Q - 1) * boxCount (qOf p e) D := by
    change 1 + (∑ j : Fin (2 * Q - 2), b j) + _ + _ = _
    rw [hsum_b]
    zify [hA_le_B, hE_le_B, ht_le_2Q, hQpos, h2Q_ge]
    ring
  change sLenConst (PGroup p e) Q + t * layerCount (qOf p e) D +
      (2 * Q - 2 - t) * prunedCount (qOf p e) U D a ≤
      1 + 2 * (Q - 1) * boxCount (qOf p e) D
  omega

/-- **Theorem 2(b) (`thm:flex`(b)), eq. (3.1)** in `Nat`-subtraction form. -/
theorem sLenConst_cap_prune {p n k : ℕ} [Fact p.Prime] (e : Fin n → ℕ)
    (hek : ∀ i, e i ≤ k)
    (hD : 1 ≤ olsonCap (qOf p e) / p ^ k)
    (t : ℕ) (ht : t < p ^ k - olsonCap (qOf p e) % p ^ k)
    (U : Finset (Fin n)) :
    have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
    let Q := p ^ k
    let S := olsonCap (qOf p e)
    let D := S / Q
    let h := Q - S % Q
    let a := subsetCap (qOf p e) U / (h - t) + 1
    sLenConst (PGroup p e) Q ≤
      1 + 2 * (Q - 1) * boxCount (qOf p e) D - t * layerCount (qOf p e) D -
        (2 * Q - 2 - t) * prunedCount (qOf p e) U D a := by
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
  have hadd := sLenConst_cap_prune_add e hek hD t ht U
  dsimp only at hadd ⊢
  omega

/-- **Theorem 2(b) specialization (`U = ∅`, `t = theta`)**:
`s(G) <= 1 + 2 * (Q - 1) * B(D) - theta * A(D)` for `D >= 1`. -/
theorem egzConst_degree_split {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (e : Fin n → ℕ)
    (hD : 1 ≤ olsonCap (qOf p e) / Finset.univ.sup (qOf p e)) :
    have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos (Fact.out : p.Prime).pos (e i)).ne'⟩
    let Q := Finset.univ.sup (qOf p e)
    let S := olsonCap (qOf p e)
    let D := S / Q
    let θ := Q - 1 - S % Q
    egzConst (PGroup p e) ≤ 1 + 2 * (Q - 1) * boxCount (qOf p e) D - θ * layerCount (qOf p e) D := by
  have hp : p.Prime := Fact.out
  have : ∀ i, NeZero (p ^ e i) := fun i => ⟨(pow_pos hp.pos (e i)).ne'⟩
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rcases Finset.exists_mem_eq_sup Finset.univ hne e with ⟨i0, _, hi0⟩
  have hsup : Finset.univ.sup (qOf p e) = p ^ e i0 := by
    apply le_antisymm
    · refine Finset.sup_le fun i _ => Nat.pow_le_pow_right hp.pos
        (hi0 ▸ Finset.le_sup (f := e) (Finset.mem_univ i))
    · exact Finset.le_sup (f := qOf p e) (Finset.mem_univ i0)
  have hexp : AddMonoid.exponent (PGroup p e) = p ^ e i0 := by
    rw [addMonoidExponent_mixed_pgroup e hn hp.pos]
    exact hsup
  have hQpos : 1 ≤ p ^ e i0 := Nat.one_le_pow _ p hp.pos
  have hr_lt : olsonCap (qOf p e) % p ^ e i0 < p ^ e i0 := Nat.mod_lt _ hQpos
  have hθ_lt : p ^ e i0 - 1 - olsonCap (qOf p e) % p ^ e i0 <
      p ^ e i0 - olsonCap (qOf p e) % p ^ e i0 := by omega
  have hbound := sLenConst_cap_prune e
    (fun i => hi0 ▸ Finset.le_sup (f := e) (Finset.mem_univ i))
    (hsup ▸ hD) (p ^ e i0 - 1 - olsonCap (qOf p e) % p ^ e i0) hθ_lt ∅
  have hE0 : prunedCount (qOf p e) ∅ (olsonCap (qOf p e) / p ^ e i0)
      (subsetCap (qOf p e) ∅ / (p ^ e i0 - olsonCap (qOf p e) % p ^ e i0 -
        (p ^ e i0 - 1 - olsonCap (qOf p e) % p ^ e i0)) + 1) = 0 := by
    unfold prunedCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro α _
    simp
  dsimp only at hbound ⊢
  rw [hE0, mul_zero, Nat.sub_zero] at hbound
  unfold egzConst
  rw [hexp, hsup]
  exact hbound

/-- Complement pairing identity on the binary cube `{0, 1}^n`:
for any `k`, `#{|α| > k} = #{|α| < n - k}`. -/
private lemma binary_cube_gt_eq_lt (n k : ℕ) :
    ((redExpBox (fun _ : Fin n => 2)).filter (fun α => k < expDeg α)).card =
      ((redExpBox (fun _ : Fin n => 2)).filter (fun α => expDeg α < n - k)).card := by
  let Bbox := redExpBox (fun _ : Fin n => 2)
  let comp : (Fin n → ℕ) → (Fin n → ℕ) := fun α i => 1 - α i
  have hcomp_inv : ∀ α ∈ Bbox, comp (comp α) = α := by
    intro α hα; ext i; have := mem_redExpBox.mp hα i; dsimp only [comp]; omega
  have hcomp_mem : ∀ α ∈ Bbox, comp α ∈ Bbox := by
    intro α hα; rw [mem_redExpBox]; intro i; have := mem_redExpBox.mp hα i; dsimp only [comp]; omega
  have hcomp_deg : ∀ α ∈ Bbox, expDeg α + expDeg (comp α) = n := by
    intro α hα
    unfold expDeg comp
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ i : Fin n, α i + (1 - α i) = 1 := fun i => by
      have := mem_redExpBox.mp hα i; omega
    simp [h1]
  have heq : Bbox.filter (fun α => k < expDeg α) =
      (Bbox.filter (fun α => expDeg α < n - k)).image comp := by
    refine Finset.ext fun α => ?_
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hα, hdeg⟩
      have hsum := hcomp_deg α hα
      refine ⟨comp α, ⟨hcomp_mem α hα, by omega⟩, hcomp_inv α hα⟩
    · rintro ⟨β, ⟨hβ, hdeg⟩, rfl⟩
      have hsum := hcomp_deg β hβ
      exact ⟨hcomp_mem β hβ, by omega⟩
  change (Bbox.filter (fun α => k < expDeg α)).card = _
  rw [heq, Finset.card_image_of_injOn]
  intro α₁ hα₁ α₂ hα₂ hEq
  have h1 := hcomp_inv α₁ (Finset.mem_filter.mp hα₁).1
  have h2 := hcomp_inv α₂ (Finset.mem_filter.mp hα₂).1
  rw [← h1, ← h2, hEq]

/-- **Theorem 2(b) exact binary evaluation (Harborth)**:
`s(F_2^n) = 2^n + 1` for every `n >= 1` (both upper and lower bounds). -/
theorem egzConst_fin_zmod_two_eq {n : ℕ} (hn : 1 ≤ n) :
    egzConst (Fin n → ZMod 2) = 2 ^ n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hexp : AddMonoid.exponent (Fin n → ZMod 2) = 2 :=
    addMonoidExponent_fin_zmod (by omega) (by omega)
  apply le_antisymm
  · -- Upper bound `s(F_2^n) <= 2^n + 1`
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · -- Even `n = k + k`, with `k >= 1`
      have hk : 1 ≤ k := by omega
      let q : Fin (k + k) → ℕ := fun _ => 2
      have hB_sym : 2 * boxCount q k - layerCount q k = 2 ^ (k + k) := by
        have hpart := Finset.card_filter_add_card_filter_not
          (s := redExpBox q) (p := fun α => expDeg α ≤ k)
        have hgt : ((redExpBox q).filter (fun α => ¬ expDeg α ≤ k)).card =
            ((redExpBox q).filter (fun α => k < expDeg α)).card := by
          congr 1; refine Finset.ext fun α => ?_; simp [not_le]
        have hcomp := binary_cube_gt_eq_lt (k + k) k
        have hsub_k : k + k - k = k := by omega
        rw [hsub_k] at hcomp
        have hlt_eq : ((redExpBox q).filter (fun α => expDeg α < k)).card =
            boxCount q (k - 1) := by
          unfold boxCount
          congr 1
          refine Finset.ext fun α => ?_
          simp only [Finset.mem_filter]
          constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
        have hlayer := layerCount_eq_boxCount_sub q hk
        have hmono := boxCount_mono q (Nat.sub_le k 1)
        have hcard : (redExpBox q).card = 2 ^ (k + k) := by simp [q, card_redExpBox]
        change boxCount q k + _ = _ at hpart
        rw [hgt, hcomp, hlt_eq, hcard] at hpart
        omega
      have hq_eq : qOf 2 (fun _ : Fin (k + k) => 1) = q := by ext i; simp [qOf, q]
      have hsup : Finset.univ.sup (qOf 2 (fun _ : Fin (k + k) => 1)) = 2 := by
        rw [hq_eq]
        apply le_antisymm
        · exact Finset.sup_le fun _ _ => le_rfl
        · exact Finset.le_sup (f := q) (Finset.mem_univ ⟨0, by omega⟩)
      have hS : olsonCap (qOf 2 (fun _ : Fin (k + k) => 1)) = k + k := by
        rw [hq_eq]; simp [olsonCap, q]
      have hD_val : olsonCap (qOf 2 (fun _ : Fin (k + k) => 1)) /
          Finset.univ.sup (qOf 2 (fun _ : Fin (k + k) => 1)) = k := by
        rw [hS, hsup]; omega
      have hmod : olsonCap (qOf 2 (fun _ : Fin (k + k) => 1)) %
          Finset.univ.sup (qOf 2 (fun _ : Fin (k + k) => 1)) = 0 := by
        rw [hS, hsup]; omega
      have hbound := egzConst_degree_split (p := 2) (by omega : 0 < k + k)
        (fun _ : Fin (k + k) => 1) (by rw [hD_val]; exact hk)
      dsimp only at hbound
      rw [hD_val, hmod, hsup, hq_eq] at hbound
      have hstep : 1 + 2 * (2 - 1) * boxCount q k - (2 - 1 - 0) * layerCount q k = 2 ^ (k + k) + 1 := by
        have hA_le : layerCount q k ≤ boxCount q k := layerCount_le_boxCount q k
        omega
      rw [hstep] at hbound
      rw [egzConst_eq_of_addEquiv (finZModEquivPGroupOne 2 (k + k))]
      exact hbound
    · -- Odd `n = 2 * k + 1`
      let q : Fin (2 * k + 1) → ℕ := fun _ => 2
      have hB_sym : 2 * bp 2 (2 * k + 1) = 2 ^ (2 * k + 1) := by
        have hD : Dp 2 (2 * k + 1) = k := by unfold Dp; omega
        have hpart := Finset.card_filter_add_card_filter_not
          (s := redExpBox q) (p := fun α => expDeg α ≤ k)
        have hgt : ((redExpBox q).filter (fun α => ¬ expDeg α ≤ k)).card =
            ((redExpBox q).filter (fun α => k < expDeg α)).card := by
          congr 1; refine Finset.ext fun α => ?_; simp [not_le]
        have hcomp := binary_cube_gt_eq_lt (2 * k + 1) k
        have hsub_k : 2 * k + 1 - k = k + 1 := by omega
        rw [hsub_k] at hcomp
        have hlt_eq : ((redExpBox q).filter (fun α => expDeg α < k + 1)).card =
            boxCount q k := by
          unfold boxCount
          apply congrArg Finset.card
          ext α
          simp only [Finset.mem_filter, Nat.lt_succ_iff]
        have hcard : (redExpBox q).card = 2 ^ (2 * k + 1) := by simp [q, card_redExpBox]
        have hbp_eq : bp 2 (2 * k + 1) = boxCount q k := by unfold bp MCount; rw [hD]
        change boxCount q k + _ = _ at hpart
        rw [hgt, hcomp, hlt_eq, hcard] at hpart
        omega
      have hbound := egzConst_fin_zmod_prime_le (p := 2) (n := 2 * k + 1) (by omega)
      have hstep : 1 + 2 * (2 - 1) * bp 2 (2 * k + 1) = 2 ^ (2 * k + 1) + 1 := by omega
      rwa [hstep] at hbound
  · -- Lower bound `2^n + 1 <= s(F_2^n)`: list all `2^n` distinct elements of `F_2^n` once!
    have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
    have hnot : ¬ HasZeroSumLen (Fin n → ZMod 2) 2 (2 ^ n) := by
      intro hhas
      let e : Fin (2 ^ n) ≃ (Fin n → ZMod 2) := (Fintype.equivFinOfCardEq hcard).symm
      rcases hhas e with ⟨I, hIcard, hIsum⟩
      rcases Finset.card_eq_two.mp hIcard with ⟨i, j, hij, rfl⟩
      rw [Finset.sum_pair hij] at hIsum
      have heq : e i = e j := by
        ext r
        have hr : e i r + e j r = 0 := congrFun hIsum r
        have h2 : e j r + e j r = 0 := by
          rw [← two_mul]
          have h20 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
          rw [h20, zero_mul]
        have hsub : e i r = -(e j r) := eq_neg_of_add_eq_zero_left hr
        have hneg : -(e j r) = e j r := (eq_neg_of_add_eq_zero_left h2).symm
        exact hsub.trans hneg
      exact hij (e.injective heq)
    have hlt : 2 ^ n < egzConst (Fin n → ZMod 2) := by
      unfold egzConst
      rw [hexp]
      exact lt_sLenConst_of_not_hasZeroSumLen (by omega) (by rw [hexp]) hnot
    omega

end DegreeSplitAndPruning

section PrimeLayerChains

/-- Recursive chain delta `sum_t (prod_{l < t} q_l) * (q_t - 1) * C_t` for a list of `(q_t, C_t)`. -/
def chainDelta : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (q, C) :: rest => (q - 1) * C + q * chainDelta rest

/-- Total chain upper bound `1 + chainDelta L`. -/
def chainCost (L : List (ℕ × ℕ)) : ℕ :=
  1 + chainDelta L

lemma chainDelta_append (L₁ L₂ : List (ℕ × ℕ)) :
    chainDelta (L₁ ++ L₂) = chainDelta L₁ + (L₁.map Prod.fst).prod * chainDelta L₂ := by
  induction L₁ with
  | nil => simp [chainDelta]
  | cons x rest ih =>
    rcases x with ⟨q, C⟩
    simp only [List.cons_append, chainDelta, List.map_cons, List.prod_cons, ih]
    ring

/-- Explicit indexed sum formula matching eq. (3.2) verbatim:
`chainDelta L = sum_t (prod_{l < t} q_l) * (q_t - 1) * C_t`. -/
theorem chainDelta_eq_sum (L : List (ℕ × ℕ)) :
    chainDelta L =
      ∑ t : Fin L.length,
        (∏ l ∈ Finset.univ.filter (fun l : Fin L.length => l.1 < t.1), (L.get l).1) *
          ((L.get t).1 - 1) * (L.get t).2 := by
  induction L with
  | nil => simp [chainDelta]
  | cons x rest ih =>
    rcases x with ⟨q, C⟩
    simp only [chainDelta, List.length_cons, ih]
    rw [Fin.sum_univ_succ]
    have h0 : (∏ l ∈ Finset.univ.filter (fun l : Fin (rest.length + 1) => l.1 < (0 : Fin (rest.length + 1)).1),
        (((q, C) :: rest).get l).1) * ((((q, C) :: rest).get 0).1 - 1) *
          (((q, C) :: rest).get 0).2 = (q - 1) * C := by
      have hempty : Finset.univ.filter (fun l : Fin (rest.length + 1) => l.1 < (0 : Fin (rest.length + 1)).1) = ∅ := by
        refine Finset.ext fun l => ?_; simp
      rw [hempty, Finset.prod_empty, one_mul]
      rfl
    rw [h0, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hprod_succ :
        ∏ l ∈ Finset.univ.filter (fun l : Fin (rest.length + 1) => l.1 < t.succ.1),
          (((q, C) :: rest).get l).1 =
        q * ∏ l ∈ Finset.univ.filter (fun l : Fin rest.length => l.1 < t.1), (rest.get l).1 := by
      have hset : Finset.univ.filter (fun l : Fin (rest.length + 1) => l.1 < t.succ.1) =
          insert 0 ((Finset.univ.filter (fun l : Fin rest.length => l.1 < t.1)).map (Fin.succEmb rest.length)) := by
        refine Finset.ext fun l => ?_
        refine Fin.cases ?_ ?_ l
        · simp
        · intro k
          simp
      rw [hset, Finset.prod_insert (by simp), Finset.prod_map]
      rfl
    rw [hprod_succ]
    have hget : ((q, C) :: rest).get t.succ = rest.get t := rfl
    rw [hget]
    ring

private lemma prod_fst_pos (L : List (ℕ × ℕ)) (h1 : ∀ x ∈ L, 1 ≤ x.1) :
    1 ≤ (L.map Prod.fst).prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have ha := h1 a (List.mem_cons_self ..)
    have ht := ih fun y hy => h1 y (List.mem_cons_of_mem _ hy)
    exact Nat.mul_pos ha ht

/-- Upper bound `chainDelta L <= (prod q_t - 1) * Cmax` when `forall x in L, 1 <= x.1 ∧ x.2 <= Cmax`. -/
theorem chainDelta_le_max (L : List (ℕ × ℕ)) (Cmax : ℕ)
    (h1 : ∀ x ∈ L, 1 ≤ x.1) (hC : ∀ x ∈ L, x.2 ≤ Cmax) :
    chainDelta L ≤ ((L.map Prod.fst).prod - 1) * Cmax := by
  induction L with
  | nil => simp [chainDelta]
  | cons x rest ih =>
    rcases x with ⟨q, C⟩
    simp only [chainDelta, List.map_cons, List.prod_cons]
    have hq : 1 ≤ q := h1 (q, C) (List.mem_cons_self ..)
    have hCq : C ≤ Cmax := hC (q, C) (List.mem_cons_self ..)
    have hrest := ih (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      (fun y hy => hC y (List.mem_cons_of_mem _ hy))
    set P := (rest.map Prod.fst).prod
    have hP : 1 ≤ P := prod_fst_pos rest fun y hy => h1 y (List.mem_cons_of_mem _ hy)
    have hqP : 1 ≤ q * P := Nat.mul_pos hq hP
    calc
      (q - 1) * C + q * chainDelta rest
          ≤ (q - 1) * Cmax + q * ((P - 1) * Cmax) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hCq) (Nat.mul_le_mul_left q hrest)
      _ = (q * P - 1) * Cmax := by
        have hlin : (q - 1) + q * (P - 1) = q * P - 1 := by
          zify [hq, hP, hqP]
          ring
        calc
          (q - 1) * Cmax + q * ((P - 1) * Cmax) = ((q - 1) + q * (P - 1)) * Cmax := by ring
          _ = (q * P - 1) * Cmax := by rw [hlin]

/-- Strict upper bound `chainDelta L < (prod q_t - 1) * Cmax` whenever every layer satisfies
`2 <= q_t` and `C_t <= Cmax` and at least one layer satisfies `C_t < Cmax`. -/
theorem chainDelta_lt_max (L : List (ℕ × ℕ)) (Cmax : ℕ)
    (h2 : ∀ x ∈ L, 2 ≤ x.1) (hC : ∀ x ∈ L, x.2 ≤ Cmax)
    (hlt : ∃ x ∈ L, x.2 < Cmax) :
    chainDelta L < ((L.map Prod.fst).prod - 1) * Cmax := by
  induction L with
  | nil =>
    rcases hlt with ⟨_, hmem, _⟩
    simp at hmem
  | cons x rest ih =>
    rcases x with ⟨q, C⟩
    simp only [chainDelta, List.map_cons, List.prod_cons]
    have hq2 : 2 ≤ q := h2 (q, C) (List.mem_cons_self ..)
    have hq1 : 1 ≤ q := by omega
    have hCq : C ≤ Cmax := hC (q, C) (List.mem_cons_self ..)
    set P := (rest.map Prod.fst).prod
    have hP : 1 ≤ P := prod_fst_pos rest fun y hy => by
      have := h2 y (List.mem_cons_of_mem _ hy); omega
    have hqP : 1 ≤ q * P := Nat.mul_pos hq1 hP
    have hlin : (q - 1) * Cmax + q * ((P - 1) * Cmax) = (q * P - 1) * Cmax := by
      have h1 : (q - 1) + q * (P - 1) = q * P - 1 := by
        zify [hq1, hP, hqP]
        ring
      calc
        (q - 1) * Cmax + q * ((P - 1) * Cmax) = ((q - 1) + q * (P - 1)) * Cmax := by ring
        _ = (q * P - 1) * Cmax := by rw [h1]
    rw [← hlin]
    rcases hlt with ⟨y, hymem, hylt⟩
    rcases List.mem_cons.mp hymem with rfl | hyrest
    · have hrest_le := chainDelta_le_max rest Cmax
        (fun z hz => by have := h2 z (List.mem_cons_of_mem _ hz); omega)
        (fun z hz => hC z (List.mem_cons_of_mem _ hz))
      have hstrict : (q - 1) * C < (q - 1) * Cmax :=
        Nat.mul_lt_mul_of_pos_left hylt (by omega)
      exact Nat.add_lt_add_of_lt_of_le hstrict (Nat.mul_le_mul_left q hrest_le)
    · have hrest_lt := ih
        (fun z hz => h2 z (List.mem_cons_of_mem _ hz))
        (fun z hz => hC z (List.mem_cons_of_mem _ hz))
        ⟨y, hyrest, hylt⟩
      exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hCq)
        (Nat.mul_lt_mul_of_pos_left hrest_lt (by omega))

/-- **Theorem 2(c) exact adjacent-swap formula**:
Swapping adjacent entries `(a, C_a)` and `(b, C_b)` changes `chainDelta` by
`(prod_{l < t} q_l) * (a - 1) * (b - 1) * (C_b - C_a)`. -/
theorem chainDelta_swap_adj (pre suf : List (ℕ × ℕ)) {a Ca b Cb : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (chainDelta (pre ++ (a, Ca) :: (b, Cb) :: suf) : ℤ) -
      (chainDelta (pre ++ (b, Cb) :: (a, Ca) :: suf) : ℤ) =
    ((pre.map Prod.fst).prod : ℤ) * ((a : ℤ) - 1) * ((b : ℤ) - 1) * ((Cb : ℤ) - (Ca : ℤ)) := by
  rw [chainDelta_append, chainDelta_append]
  simp only [chainDelta]
  zify [ha, hb]
  ring

lemma chainDelta_swap_le (pre suf : List (ℕ × ℕ)) {a Ca b Cb : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hC : Cb ≤ Ca) :
    chainDelta (pre ++ (a, Ca) :: (b, Cb) :: suf) ≤
      chainDelta (pre ++ (b, Cb) :: (a, Ca) :: suf) := by
  have hdiff := chainDelta_swap_adj pre suf (Ca := Ca) (Cb := Cb) ha hb
  have hpre : (0 : ℤ) ≤ ((pre.map Prod.fst).prod : ℤ) := Nat.cast_nonneg _
  have ha' : (0 : ℤ) ≤ (a : ℤ) - 1 := by omega
  have hb' : (0 : ℤ) ≤ (b : ℤ) - 1 := by omega
  have hC' : (Cb : ℤ) - (Ca : ℤ) ≤ 0 := by omega
  have hle : ((pre.map Prod.fst).prod : ℤ) * ((a : ℤ) - 1) * ((b : ℤ) - 1) * ((Cb : ℤ) - (Ca : ℤ)) ≤ 0 := by
    have h1 : (0 : ℤ) ≤ ((pre.map Prod.fst).prod : ℤ) * ((a : ℤ) - 1) * ((b : ℤ) - 1) := by positivity
    nlinarith
  have hZ : (chainDelta (pre ++ (a, Ca) :: (b, Cb) :: suf) : ℤ) ≤
      (chainDelta (pre ++ (b, Cb) :: (a, Ca) :: suf) : ℤ) := by linarith
  exact_mod_cast hZ

/-- Moving a maximum-`C` element to the front of a list never increases `chainDelta`. -/
lemma chainDelta_cons_le_append (x : ℕ × ℕ) (pre suf : List (ℕ × ℕ))
    (h1 : ∀ y ∈ x :: (pre ++ suf), 1 ≤ y.1)
    (hmax : ∀ y ∈ pre, y.2 ≤ x.2) :
    chainDelta (x :: (pre ++ suf)) ≤ chainDelta (pre ++ x :: suf) := by
  induction pre using List.reverseRecOn generalizing suf with
  | nil => simp
  | append_singleton pre' y ih =>
    have hstep : chainDelta (pre' ++ x :: y :: suf) ≤ chainDelta (pre' ++ y :: x :: suf) :=
      chainDelta_swap_le pre' suf
        (h1 x (List.mem_cons_self ..))
        (h1 y (List.mem_cons_of_mem _ (by simp)))
        (hmax y (by simp))
    have hrec : chainDelta (x :: (pre' ++ (y :: suf))) ≤ chainDelta (pre' ++ x :: (y :: suf)) :=
      ih (y :: suf)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact h1 z (List.mem_cons_self ..)
          · rcases List.mem_append.mp hz' with hz1 | hz2
            · exact h1 z (List.mem_cons_of_mem _ (by simp [hz1]))
            · rcases List.mem_cons.mp hz2 with rfl | hz3
              · exact h1 z (List.mem_cons_of_mem _ (by simp))
              · exact h1 z (List.mem_cons_of_mem _ (by simp [hz3])))
        (fun z hz => hmax z (List.mem_append_left _ hz))
    simpa [List.append_assoc] using hrec.trans hstep

/-- **Theorem 2(c) global optimality of nonincreasing `C_t` sorting**:
Among all permutations `L₂` of `L₁`, a list `L₁` sorted in nonincreasing order of `C_t`
minimizes `chainDelta` (and hence `chainCost`). -/
theorem chainDelta_sorted_le_perm {L₁ L₂ : List (ℕ × ℕ)} (hperm : L₁.Perm L₂)
    (h1 : ∀ x ∈ L₁, 1 ≤ x.1) (hsorted : L₁.Pairwise (fun x y => y.2 ≤ x.2)) :
    chainDelta L₁ ≤ chainDelta L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    rw [hperm.nil_eq]
  | cons x rest ih =>
    have hx_mem : x ∈ L₂ := hperm.subset (List.mem_cons_self ..)
    rcases List.append_of_mem hx_mem with ⟨pre, suf, rfl⟩
    have hperm_rest : rest.Perm (pre ++ suf) := by
      have hswap : (pre ++ x :: suf).Perm (x :: (pre ++ suf)) := List.perm_middle
      exact (hperm.trans hswap).cons_inv
    have hmax_all : ∀ y ∈ rest, y.2 ≤ x.2 := (List.pairwise_cons.mp hsorted).1
    have hmax_pre : ∀ y ∈ pre, y.2 ≤ x.2 := fun y hy =>
      hmax_all y (hperm_rest.symm.subset (List.mem_append_left _ hy))
    have h1_mid : ∀ y ∈ x :: (pre ++ suf), 1 ≤ y.1 := fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact h1 y (List.mem_cons_self ..)
      · exact h1 y (List.mem_cons_of_mem _ (hperm_rest.symm.subset hy'))
    have hfront : chainDelta (x :: (pre ++ suf)) ≤ chainDelta (pre ++ x :: suf) :=
      chainDelta_cons_le_append x pre suf h1_mid hmax_pre
    have htail : chainDelta rest ≤ chainDelta (pre ++ suf) :=
      ih hperm_rest
        (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
        (List.pairwise_cons.mp hsorted).2
    have hhead : chainDelta (x :: rest) ≤ chainDelta (x :: (pre ++ suf)) := by
      rcases x with ⟨q, C⟩
      simp only [chainDelta]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left q htail) _
    exact hhead.trans hfront

/-- Prime-layer sequence produced by peeling a list of primes `qs` from `G = Pi i, ZMod (m i)`. -/
def primeLayerCosts {n : ℕ} : (Fin n → ℕ) → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | m, q :: rest =>
    (q, 2 * bp q (Finset.univ.filter (fun i : Fin n => q ∣ m i)).card) ::
      primeLayerCosts (fun i => m i / Nat.gcd (m i) q) rest

/-- Helper: `Pi i : Fin n, ZMod (gcd (m i) q)` with `q` prime is isomorphic to
`(Fin #{i | q ∣ m i} -> ZMod q)`. -/
noncomputable def piZModGcdPrimeEquiv {n q : ℕ} (hq : q.Prime) (m : Fin n → ℕ) :
    (∀ i : Fin n, ZMod (Nat.gcd (m i) q)) ≃+
      (Fin (Finset.univ.filter (fun i : Fin n => q ∣ m i)).card → ZMod q) := by
  let S : Finset (Fin n) := Finset.univ.filter (fun i => q ∣ m i)
  have eS : S ≃ Fin S.card := Fintype.equivFinOfCardEq (by simp)
  have hgcd_mem : ∀ i : Fin n, i ∈ S → Nat.gcd (m i) q = q := fun i hi =>
    Nat.gcd_eq_right (Finset.mem_filter.mp hi).2
  have hgcd_not : ∀ i : Fin n, i ∉ S → Nat.gcd (m i) q = 1 := fun i hi => by
    have hndvd : ¬ q ∣ m i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
    exact (hq.coprime_iff_not_dvd.mpr hndvd).symm.gcd_eq_one
  let toFun : (∀ i : Fin n, ZMod (Nat.gcd (m i) q)) → (Fin S.card → ZMod q) := fun x r =>
    (ZMod.ringEquivCongr (hgcd_mem (eS.symm r).1 (eS.symm r).2)) (x (eS.symm r).1)
  let invFun : (Fin S.card → ZMod q) → (∀ i : Fin n, ZMod (Nat.gcd (m i) q)) := fun y i =>
    if hi : i ∈ S then
      (ZMod.ringEquivCongr (hgcd_mem i hi)).symm (y (eS ⟨i, hi⟩))
    else 0
  refine
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        ext i
        by_cases hi : i ∈ S
        · simp only [invFun, dite_eq_left hi, toFun]
          have hsub : eS.symm (eS ⟨i, hi⟩) = ⟨i, hi⟩ := eS.symm_apply_apply ⟨i, hi⟩
          generalize hgen : eS.symm (eS ⟨i, hi⟩) = j at hsub ⊢
          subst hsub
          simp
        · simp only [invFun, dite_eq_right hi]
          have h1 : Nat.gcd (m i) q = 1 := hgcd_not i hi
          have : Subsingleton (ZMod (Nat.gcd (m i) q)) := by
            rw [h1]; infer_instance
          exact Subsingleton.elim _ _
      right_inv := fun y => by
        ext r
        have hmem : (eS.symm r).1 ∈ S := (eS.symm r).2
        simp [toFun, invFun, hmem]
      map_add' := fun x y => by
        ext r
        simp [toFun] }

/-- Key arithmetic lemma: peeling a prime `q ∣ lcm m` divides `lcm m` by `q`. -/
lemma lcm_div_gcd_prime {n q : ℕ} (hq : q.Prime) (m : Fin n → ℕ)
    (_hm : ∀ i, 0 < m i) (hdvd : q ∣ Finset.univ.lcm m) :
    Finset.univ.lcm (fun i : Fin n => m i / Nat.gcd (m i) q) * q = Finset.univ.lcm m := by
  apply Nat.dvd_antisymm
  · rcases hdvd with ⟨L', hL'⟩
    rw [hL', mul_comm q L']
    refine Nat.mul_dvd_mul_right ?_ q
    refine Finset.lcm_dvd fun i _ => ?_
    have hi_dvd : m i ∣ L' * q := by
      rw [mul_comm, ← hL']
      exact Finset.dvd_lcm (Finset.mem_univ i)
    by_cases hqi : q ∣ m i
    · rw [Nat.gcd_eq_right hqi]
      rcases hqi with ⟨t, ht⟩
      rw [ht, mul_comm q t, Nat.mul_div_cancel _ hq.pos]
      rw [ht, mul_comm q t] at hi_dvd
      exact (Nat.mul_dvd_mul_iff_right hq.pos).mp hi_dvd
    · have hcop : Nat.Coprime (m i) q := (hq.coprime_iff_not_dvd.mpr hqi).symm
      rw [hcop.gcd_eq_one, Nat.div_one]
      exact hcop.dvd_of_dvd_mul_right hi_dvd
  · refine Finset.lcm_dvd fun i _ => ?_
    have hstep : m i / Nat.gcd (m i) q ∣ Finset.univ.lcm (fun j : Fin n => m j / Nat.gcd (m j) q) :=
      Finset.dvd_lcm (Finset.mem_univ i)
    have hmul := Nat.mul_dvd_mul hstep (Nat.gcd_dvd_right (m i) q)
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_left (m i) q)] at hmul

/-- **Theorem 2(c) (`thm:flex`(c))**: Prime-layer chain EGZ bound for ANY finite abelian group
`G = Pi i : Fin n, ZMod (m i)` and ANY list of primes `qs` with `qs.prod = lcm_i m_i`. -/
theorem egzConst_primeLayer_chain_le {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (qs : List ℕ) (hprimes : ∀ q ∈ qs, q.Prime) (hprod : qs.prod = Finset.univ.lcm m) :
    have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
    egzConst (∀ i : Fin n, ZMod (m i)) ≤ chainCost (primeLayerCosts m qs) := by
  induction qs generalizing m with
  | nil =>
    have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
    simp only [List.prod_nil] at hprod
    have hexp1 : AddMonoid.exponent (∀ i : Fin n, ZMod (m i)) = 1 := by
      rw [addMonoidExponent_pi_zmod m hm, ← hprod]
    have htriv : ∀ x : (∀ i : Fin n, ZMod (m i)), x = 0 := fun x => by
      have h := AddMonoid.exponent_nsmul_eq_zero (g := x)
      rw [hexp1, one_nsmul] at h
      exact h
    have hhas : HasZeroSumLen (∀ i : Fin n, ZMod (m i)) 1 1 := fun a =>
      ⟨Finset.univ, by simp, by simp [htriv]⟩
    unfold egzConst chainCost primeLayerCosts chainDelta
    rw [hexp1]
    exact sLenConst_le hhas
  | cons q rest ih =>
    have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
    have hq_prime : q.Prime := hprimes q (List.mem_cons_self ..)
    have : Fact q.Prime := ⟨hq_prime⟩
    have hq_dvd_lcm : q ∣ Finset.univ.lcm m := by
      rw [← hprod, List.prod_cons]
      exact dvd_mul_right q rest.prod
    let m' : Fin n → ℕ := fun i => m i / Nat.gcd (m i) q
    have hm' : ∀ i, 0 < m' i := fun i =>
      Nat.div_pos (Nat.le_of_dvd (hm i) (Nat.gcd_dvd_left (m i) q))
        (Nat.gcd_pos_of_pos_left q (hm i))
    have : ∀ i, NeZero (m' i) := fun i => ⟨(hm' i).ne'⟩
    have hlcm_eq : Finset.univ.lcm m' * q = Finset.univ.lcm m :=
      lcm_div_gcd_prime hq_prime m hm hq_dvd_lcm
    have hrest_prod : rest.prod = Finset.univ.lcm m' := by
      rw [List.prod_cons] at hprod
      have hmul : q * rest.prod = q * Finset.univ.lcm m' := by
        rw [hprod, ← hlcm_eq, mul_comm]
      exact Nat.eq_of_mul_eq_mul_left hq_prime.pos hmul
    set r := (Finset.univ.filter (fun i : Fin n => q ∣ m i)).card
    have hr_pos : 0 < r := by
      by_contra h0
      have hempty : Finset.univ.filter (fun i : Fin n => q ∣ m i) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      have hcop : ∀ i : Fin n, Nat.Coprime (m i) q := fun i => by
        have hnot : ¬ q ∣ m i := fun hd => by
          have : i ∈ Finset.univ.filter (fun j : Fin n => q ∣ m j) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd⟩
          rw [hempty] at this
          exact Finset.notMem_empty i this
        exact (hq_prime.coprime_iff_not_dvd.mpr hnot).symm
      have hm'_eq : m' = m := by
        ext i
        simp [m', (hcop i).gcd_eq_one]
      rw [hm'_eq] at hlcm_eq
      have hlcm_pos : 0 < Finset.univ.lcm m := by
        exact Nat.pos_of_ne_zero fun h0 => by
          rcases (Finset.lcm_eq_zero_iff).mp h0 with ⟨i, _, hi⟩
          exact (hm i).ne' hi
      have hq1 : q = 1 := Nat.eq_of_mul_eq_mul_left hlcm_pos (by simpa using hlcm_eq)
      exact hq_prime.ne_one hq1
    let G := ∀ i : Fin n, ZMod (m i)
    let H := nsmulSubgroup G q
    have eQ : (G ⧸ H) ≃+ (Fin r → ZMod q) :=
      (piZModQuotNsmulEquiv m hm hq_prime.pos).trans (piZModGcdPrimeEquiv hq_prime m)
    have eH : H ≃+ (∀ i : Fin n, ZMod (m' i)) := piZModNsmulEquiv m hm hq_prime.pos
    have : Fintype (G ⧸ H) := Fintype.ofEquiv _ eQ.symm.toEquiv
    have : Fintype H := Fintype.ofEquiv _ eH.symm.toEquiv
    have hexpG : AddMonoid.exponent G = Finset.univ.lcm m := addMonoidExponent_pi_zmod m hm
    have hexpQ : AddMonoid.exponent (G ⧸ H) = q := by
      rw [addMonoidExponent_eq_of_addEquiv eQ]
      exact addMonoidExponent_fin_zmod hr_pos hq_prime.pos
    have hexpH : AddMonoid.exponent H = Finset.univ.lcm m' := by
      rw [addMonoidExponent_eq_of_addEquiv eH]
      exact addMonoidExponent_pi_zmod m' hm'
    have hsub := egzConst_submult H (by rw [hexpG, hexpQ, hexpH, mul_comm, hlcm_eq])
    rw [egzConst_eq_of_addEquiv eQ, egzConst_eq_of_addEquiv eH, hexpQ] at hsub
    have hq_bound := egzConst_fin_zmod_prime_le (p := q) hr_pos
    have hrest_bound : egzConst (∀ i : Fin n, ZMod (m' i)) ≤ chainCost (primeLayerCosts m' rest) :=
      ih m' hm' (fun p' hp' => hprimes p' (List.mem_cons_of_mem _ hp')) hrest_prod
    unfold chainCost at hrest_bound
    unfold chainCost primeLayerCosts chainDelta
    change egzConst G ≤ 1 + ((q - 1) * (2 * bp q r) + q * chainDelta (primeLayerCosts m' rest))
    have h1 : egzConst (Fin r → ZMod q) - 1 ≤ (q - 1) * (2 * bp q r) := by
      have : 2 * (q - 1) * bp q r = (q - 1) * (2 * bp q r) := by ring
      omega
    have h2 : egzConst (∀ i : Fin n, ZMod (m' i)) - 1 ≤ chainDelta (primeLayerCosts m' rest) := by
      omega
    have hcomb : egzConst G - 1 ≤ (q - 1) * (2 * bp q r) + q * chainDelta (primeLayerCosts m' rest) :=
      hsub.trans (Nat.add_le_add h1 (Nat.mul_le_mul_left q h2))
    omega

/-- Helper: counting how many times `p` divides `m i` after peeling primes `qs`. -/
lemma peel_div_prime_pow {n : ℕ} (m : Fin n → ℕ) (qs : List ℕ) (hprimes : ∀ q ∈ qs, q.Prime) :
    ∀ (i : Fin n) (p : ℕ), p.Prime →
      (p ∣ (qs.foldl (fun cur q => fun j => cur j / Nat.gcd (cur j) q) m) i ↔
        p ^ (qs.count p + 1) ∣ m i) := by
  induction qs generalizing m with
  | nil =>
    intro i p _
    simp
  | cons q rest ih =>
    intro i p hp
    have hq : q.Prime := hprimes q (List.mem_cons_self ..)
    have hih := ih (fun j => m j / Nat.gcd (m j) q)
      (fun r hr => hprimes r (List.mem_cons_of_mem _ hr)) i p hp
    simp only [List.foldl_cons, List.count_cons]
    rw [hih]
    by_cases hqp : q = p
    · subst hqp
      simp only [beq_self_eq_true, ↓reduceIte]
      have hpow_eq : q ^ (rest.count q + 1 + 1) = q * q ^ (rest.count q + 1) := by
        rw [pow_succ']
      rw [hpow_eq]
      by_cases hqm : q ∣ m i
      · rw [Nat.gcd_eq_right hqm]
        rcases hqm with ⟨t, ht⟩
        rw [ht, Nat.mul_div_cancel_left _ hq.pos]
        exact (Nat.mul_dvd_mul_iff_left hq.pos).symm
      · have hcop : Nat.Coprime (m i) q := (hq.coprime_iff_not_dvd.mpr hqm).symm
        rw [hcop.gcd_eq_one, Nat.div_one]
        constructor
        · intro h
          exact (hqm ((dvd_pow_self q (by omega : rest.count q + 1 ≠ 0)).trans h)).elim
        · intro h
          exact (hqm ((dvd_mul_right q _).trans h)).elim
    · have hbeq : (q == p) = false := beq_false_of_ne hqp
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
      have hcop_qp : Nat.Coprime q p := hq.coprime_iff_not_dvd.mpr fun h =>
        hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
      have hcop_gcd : Nat.Coprime (Nat.gcd (m i) q) (p ^ (rest.count p + 1)) :=
        (hcop_qp.coprime_dvd_left (Nat.gcd_dvd_right (m i) q)).pow_right _
      have hm_eq : m i = (m i / Nat.gcd (m i) q) * Nat.gcd (m i) q :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_left (m i) q)).symm
      constructor
      · intro h
        rw [hm_eq]
        exact dvd_mul_of_dvd_left h _
      · intro h
        rw [hm_eq] at h
        exact hcop_gcd.symm.dvd_of_dvd_mul_right h

/-- Concrete witness from Section 3 Remark: `s(C_2 ⊕ C_6 ⊕ C_12) <= 45` (vs `221` from largest prime). -/
theorem witness_C2_C6_C12 :
    have : ∀ i : Fin 3, NeZero (![2, 6, 12] i) := fun i => by fin_cases i <;> exact ⟨by decide⟩
    egzConst (∀ i : Fin 3, ZMod (![2, 6, 12] i)) ≤ 45 := by
  have : ∀ i : Fin 3, NeZero (![2, 6, 12] i) := fun i => by fin_cases i <;> exact ⟨by decide⟩
  have hm : ∀ i : Fin 3, 0 < ![2, 6, 12] i := by
    intro i; fin_cases i <;> decide
  have hlcm : Finset.univ.lcm (![2, 6, 12] : Fin 3 → ℕ) = 12 := by decide
  have hbound : egzConst (∀ i : Fin 3, ZMod (![2, 6, 12] i)) ≤
      chainCost (primeLayerCosts (![2, 6, 12] : Fin 3 → ℕ) [2, 3, 2]) :=
    egzConst_primeLayer_chain_le (![2, 6, 12] : Fin 3 → ℕ) hm [2, 3, 2]
      (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> decide)
      (by rw [hlcm]; decide)
  have hval : chainCost (primeLayerCosts (![2, 6, 12] : Fin 3 → ℕ) [2, 3, 2]) = 45 := by
    have hb23 : bp 2 3 = 4 := by decide
    have hb32 : bp 3 2 = 3 := by decide
    have hb21 : bp 2 1 = 1 := by decide
    have hr1 : (Finset.univ.filter (fun i : Fin 3 => 2 ∣ ![2, 6, 12] i)).card = 3 := by decide
    have hr2 : (Finset.univ.filter (fun i : Fin 3 => 3 ∣ (![2, 6, 12] i / Nat.gcd (![2, 6, 12] i) 2))).card = 2 := by
      decide
    have hr3 : (Finset.univ.filter (fun i : Fin 3 =>
        2 ∣ ((![2, 6, 12] i / Nat.gcd (![2, 6, 12] i) 2) /
          Nat.gcd (![2, 6, 12] i / Nat.gcd (![2, 6, 12] i) 2) 3))).card = 1 := by decide
    simp only [chainCost, primeLayerCosts, chainDelta]
    rw [hr1, hr2, hr3, hb23, hb32, hb21]
  exact hbound.trans hval.le

/-- Concrete witness from Section 3 Remark: `s(C_2^8 ⊕ C_64) <= 205` via Theorem 2(b) pruning. -/
theorem witness_C2_8_C64 :
    let e : Fin 9 → ℕ := fun i => if i.1 < 8 then 1 else 6
    egzConst (PGroup 2 e) ≤ 205 := by
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : Fin 9 → ℕ := fun i => if i.1 < 8 then 1 else 6
  have hsup : Finset.univ.sup (qOf 2 e) = 64 := by decide
  have hexp : AddMonoid.exponent (PGroup 2 e) = 64 := by
    rw [addMonoidExponent_mixed_pgroup e (by omega) (by omega)]
    exact hsup
  have hS : olsonCap (qOf 2 e) = 71 := by decide
  have hD : olsonCap (qOf 2 e) / 2 ^ 6 = 1 := by rw [hS]; norm_num
  have hmod : olsonCap (qOf 2 e) % 2 ^ 6 = 7 := by rw [hS]; norm_num
  let U : Finset (Fin 9) := Finset.univ.filter (fun i : Fin 9 => i.1 < 8)
  have hbound := sLenConst_cap_prune (p := 2) (k := 6) e
    (fun i => by dsimp only [e]; split_ifs <;> omega)
    (by rw [hD]) 48 (by rw [hmod]; omega) U
  dsimp only at hbound
  have hA1 : layerCount (qOf 2 e) 1 = 9 := by
    unfold layerCount
    have heq : (redExpBox (qOf 2 e)).filter (fun α => expDeg α = 1) =
        Finset.univ.image (fun i : Fin 9 => (Pi.single i 1 : Fin 9 → ℕ)) := by
      refine Finset.ext fun α => ?_
      simp only [Finset.mem_filter, mem_redExpBox, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hdeg⟩
        have hex : ∃ i : Fin 9, α i ≠ 0 := by
          by_contra h0
          push Not at h0
          have : expDeg α = 0 := by unfold expDeg; simp [h0]
          omega
        rcases hex with ⟨i, hi⟩
        refine ⟨i, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji
          have hle : α j ≤ expDeg α :=
            Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          simp only [Pi.single_eq_same]; omega
        · have hpair : α i + α j ≤ expDeg α := by
            unfold expDeg
            have hsub : ({i, j} : Finset (Fin 9)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub (fun _ _ _ => Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hji)] at this
          simp only [Pi.single_eq_of_ne hji]; omega
      · rintro ⟨i, rfl⟩
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hji : j = i
          · subst hji; simp only [Pi.single_eq_same, qOf, e]; split_ifs <;> norm_num
          · simp only [Pi.single_eq_of_ne hji, qOf, e]; split_ifs <;> norm_num
        · unfold expDeg
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
    rw [heq, Finset.card_image_of_injective]
    · simp
    · intro i j h
      have := congrFun h i
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at this
  have hB1 : boxCount (qOf 2 e) 1 = 10 := by
    have h0 : boxCount (qOf 2 e) 0 = 1 := boxCount_zero (qOf_pos (by omega) e)
    have h1 := boxCount_succ (qOf 2 e) 0
    change boxCount (qOf 2 e) 1 = boxCount (qOf 2 e) 0 + layerCount (qOf 2 e) 1 at h1
    omega
  have hcU : subsetCap (qOf 2 e) U = 8 := by decide
  have ha1 : subsetCap (qOf 2 e) U / (2 ^ 6 - olsonCap (qOf 2 e) % 2 ^ 6 - 48) + 1 = 1 := by
    rw [hcU, hmod]; norm_num
  have hEU : prunedCount (qOf 2 e) U 1 1 = 8 := by
    unfold prunedCount
    have heq : (redExpBox (qOf 2 e)).filter (fun α => expDeg α = 1 ∧ 1 ≤ ∑ i ∈ U, α i) =
        U.image (fun i : Fin 9 => (Pi.single i 1 : Fin 9 → ℕ)) := by
      refine Finset.ext fun α => ?_
      simp only [Finset.mem_filter, mem_redExpBox, Finset.mem_image]
      constructor
      · rintro ⟨_, hdeg, hUsum⟩
        have hex : ∃ i ∈ U, α i ≠ 0 := by
          by_contra h0
          push Not at h0
          have : ∑ i ∈ U, α i = 0 := Finset.sum_eq_zero h0
          omega
        rcases hex with ⟨i, hiU, hi⟩
        refine ⟨i, hiU, ?_⟩
        ext j
        by_cases hji : j = i
        · subst hji
          have hle : α j ≤ expDeg α :=
            Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          simp only [Pi.single_eq_same]; omega
        · have hpair : α i + α j ≤ expDeg α := by
            unfold expDeg
            have hsub : ({i, j} : Finset (Fin 9)) ⊆ Finset.univ := Finset.subset_univ _
            have := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub (fun _ _ _ => Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hji)] at this
          simp only [Pi.single_eq_of_ne hji]; omega
      · rintro ⟨i, hiU, rfl⟩
        refine ⟨fun j => ?_, ?_, ?_⟩
        · by_cases hji : j = i
          · subst hji; simp only [Pi.single_eq_same, qOf, e]; split_ifs <;> norm_num
          · simp only [Pi.single_eq_of_ne hji, qOf, e]; split_ifs <;> norm_num
        · unfold expDeg
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact (h (Finset.mem_univ i)).elim
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Pi.single_eq_of_ne hji]
          · intro h; exact (h hiU).elim
    rw [heq, Finset.card_image_of_injective]
    · decide
    · intro i j h
      have := congrFun h i
      by_contra hne
      simp [Pi.single_eq_of_ne hne] at this
  rw [hD, ha1, hB1, hA1, hEU] at hbound
  unfold egzConst
  rw [hexp]
  exact hbound.trans (by norm_num)

/-- Helper: peeling two distinct primes commutes pointwise on invariant factors. -/
lemma peel_div_gcd_comm (a q₁ q₂ : ℕ) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) :
    (a / Nat.gcd a q₁) / Nat.gcd (a / Nat.gcd a q₁) q₂ =
    (a / Nat.gcd a q₂) / Nat.gcd (a / Nat.gcd a q₂) q₁ := by
  have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  by_cases h1 : q₁ ∣ a <;> by_cases h2 : q₂ ∣ a
  · rw [Nat.gcd_eq_right h1, Nat.gcd_eq_right h2]
    rcases h1 with ⟨u, rfl⟩
    have h2u : q₂ ∣ u := hcop12.symm.dvd_of_dvd_mul_left h2
    rcases h2u with ⟨v, rfl⟩
    have hmul1 : q₁ * (q₂ * v) / q₁ = q₂ * v := Nat.mul_div_cancel_left _ hq₁.pos
    have hmul2 : q₁ * (q₂ * v) / q₂ = q₁ * v := by
      rw [mul_left_comm, Nat.mul_div_cancel_left _ hq₂.pos]
    rw [hmul1, hmul2, Nat.gcd_eq_right (dvd_mul_right q₂ v),
      Nat.gcd_eq_right (dvd_mul_right q₁ v),
      Nat.mul_div_cancel_left _ hq₂.pos, Nat.mul_div_cancel_left _ hq₁.pos]
  · have hcop2 : Nat.Coprime a q₂ := (hq₂.coprime_iff_not_dvd.mpr h2).symm
    have hnot2 : ¬ q₂ ∣ a / q₁ := fun hd =>
      h2 (hd.trans (Nat.div_dvd_of_dvd h1))
    rw [Nat.gcd_eq_right h1, hcop2.gcd_eq_one, Nat.div_one,
      ((hq₂.coprime_iff_not_dvd.mpr hnot2).symm).gcd_eq_one, Nat.div_one,
      Nat.gcd_eq_right h1]
  · have hcop1 : Nat.Coprime a q₁ := (hq₁.coprime_iff_not_dvd.mpr h1).symm
    have hnot1 : ¬ q₁ ∣ a / q₂ := fun hd =>
      h1 (hd.trans (Nat.div_dvd_of_dvd h2))
    rw [hcop1.gcd_eq_one, Nat.div_one, Nat.gcd_eq_right h2,
      ((hq₁.coprime_iff_not_dvd.mpr hnot1).symm).gcd_eq_one, Nat.div_one]
  · have hcop1 : Nat.Coprime a q₁ := (hq₁.coprime_iff_not_dvd.mpr h1).symm
    have hcop2 : Nat.Coprime a q₂ := (hq₂.coprime_iff_not_dvd.mpr h2).symm
    simp only [hcop1.gcd_eq_one, hcop2.gcd_eq_one, Nat.div_one]

/-- Helper: peeling prime `q₁ ≠ q₂` preserves divisibility by `q₂`. -/
lemma dvd_div_gcd_iff_of_ne (a q₁ q₂ : ℕ) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime) (hne : q₁ ≠ q₂) :
    q₂ ∣ a / Nat.gcd a q₁ ↔ q₂ ∣ a := by
  have hcop12 : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁ hq₂).mpr hne
  by_cases h1 : q₁ ∣ a
  · rw [Nat.gcd_eq_right h1]
    rcases h1 with ⟨u, rfl⟩
    rw [Nat.mul_div_cancel_left _ hq₁.pos]
    exact ⟨fun h => dvd_mul_of_dvd_right h q₁, fun h => hcop12.symm.dvd_of_dvd_mul_left h⟩
  · have hcop1 : Nat.Coprime a q₁ := (hq₁.coprime_iff_not_dvd.mpr h1).symm
    rw [hcop1.gcd_eq_one, Nat.div_one]

/-- Permuting a prime list permutes the resulting `primeLayerCosts` pairs! -/
lemma primeLayerCosts_perm_of_perm {n : ℕ} {qs₁ qs₂ : List ℕ} (hperm : qs₁.Perm qs₂) :
    ∀ (m : Fin n → ℕ), (∀ q ∈ qs₁, q.Prime) →
      (primeLayerCosts m qs₁).Perm (primeLayerCosts m qs₂) := by
  induction hperm with
  | nil => intro m _; exact List.Perm.nil
  | cons q _ ih =>
    intro m hp
    exact List.Perm.cons _ (ih _ fun r hr => hp r (List.mem_cons_of_mem _ hr))
  | swap q₁ q₂ rest =>
    intro m hp
    have hq₁ : q₁.Prime := hp q₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hq₂ : q₂.Prime := hp q₂ (List.mem_cons_self ..)
    by_cases hne : q₁ = q₂
    · subst hne; exact List.Perm.refl _
    · have hne' : q₂ ≠ q₁ := Ne.symm hne
      have hm_eq :
          (fun i : Fin n => (m i / Nat.gcd (m i) q₂) / Nat.gcd (m i / Nat.gcd (m i) q₂) q₁) =
          (fun i : Fin n => (m i / Nat.gcd (m i) q₁) / Nat.gcd (m i / Nat.gcd (m i) q₁) q₂) := by
        ext i; exact peel_div_gcd_comm (m i) q₂ q₁ hq₂ hq₁ hne'
      have hf1 : Finset.univ.filter (fun i : Fin n => q₁ ∣ m i / Nat.gcd (m i) q₂) =
          Finset.univ.filter (fun i : Fin n => q₁ ∣ m i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact dvd_div_gcd_iff_of_ne (m i) q₂ q₁ hq₂ hq₁ hne'
      have hf2 : Finset.univ.filter (fun i : Fin n => q₂ ∣ m i / Nat.gcd (m i) q₁) =
          Finset.univ.filter (fun i : Fin n => q₂ ∣ m i) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact dvd_div_gcd_iff_of_ne (m i) q₁ q₂ hq₁ hq₂ hne
      simp only [primeLayerCosts, hf1, hf2, hm_eq]
      exact List.Perm.swap _ _ _
  | trans h₁ _ ih₁ ih₂ =>
    intro m hp
    exact (ih₁ m hp).trans (ih₂ m fun r hr => hp r (h₁.mem_iff.mpr hr))

/-- Helper: every entry of `primeLayerCosts m qs` comes from some prime `q ∈ qs` with
rank at most `#{i | q ∣ m i}`. -/
lemma mem_primeLayerCosts_le {n : ℕ} (m : Fin n → ℕ) (qs : List ℕ) (h1 : ∀ q ∈ qs, 1 ≤ q) :
    ∀ x ∈ primeLayerCosts m qs,
      x.1 ∈ qs ∧ x.2 ≤ 2 * bp x.1 (Finset.univ.filter (fun i : Fin n => x.1 ∣ m i)).card := by
  induction qs generalizing m with
  | nil => intro x hx; simp [primeLayerCosts] at hx
  | cons q rest ih =>
    intro x hx
    simp only [primeLayerCosts, List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact ⟨List.mem_cons_self .., le_rfl⟩
    · rcases ih (fun i => m i / Nat.gcd (m i) q)
        (fun r hr => h1 r (List.mem_cons_of_mem _ hr)) x hmem with ⟨hq_rest, hC_le⟩
      refine ⟨List.mem_cons_of_mem _ hq_rest, hC_le.trans ?_⟩
      apply Nat.mul_le_mul_left
      have hsub : Finset.univ.filter (fun i : Fin n => x.1 ∣ m i / Nat.gcd (m i) q) ⊆
          Finset.univ.filter (fun i : Fin n => x.1 ∣ m i) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (m i) q))
      exact bp_mono_n (h1 x.1 (List.mem_cons_of_mem _ hq_rest)) (Finset.card_le_card hsub)

/-- Greedy construction: for any prime list `qs`, there exists a permutation `qs_opt`
such that `primeLayerCosts m qs_opt` is sorted nonincreasingly by `C`. -/
lemma exists_sorted_primeLayer_perm {n : ℕ} (qs : List ℕ) :
    ∀ (m : Fin n → ℕ), (∀ q ∈ qs, q.Prime) →
      ∃ qs_opt : List ℕ, qs_opt.Perm qs ∧
        (primeLayerCosts m qs_opt).Pairwise (fun x y => y.2 ≤ x.2) := by
  suffices h : ∀ k (qs : List ℕ), qs.length = k → ∀ (m : Fin n → ℕ), (∀ q ∈ qs, q.Prime) →
      ∃ qs_opt : List ℕ, qs_opt.Perm qs ∧
        (primeLayerCosts m qs_opt).Pairwise (fun x y => y.2 ≤ x.2) by
    exact h qs.length qs rfl
  intro k
  induction k with
  | zero =>
    intro qs hlen m _
    rw [List.length_eq_zero_iff] at hlen
    subst hlen
    exact ⟨[], List.Perm.refl _, List.Pairwise.nil⟩
  | succ k ih =>
    intro qs hlen m hprimes
    have hne : qs ≠ [] := by intro h; simp [h] at hlen
    let score : ℕ → ℕ := fun q => 2 * bp q (Finset.univ.filter (fun i : Fin n => q ∣ m i)).card
    have hex_max : ∃ q ∈ qs, ∀ q' ∈ qs, score q' ≤ score q := by
      have hfin_ne : qs.toFinset.Nonempty := by
        rcases List.exists_mem_of_ne_nil qs hne with ⟨q0, hq0⟩
        exact ⟨q0, List.mem_toFinset.mpr hq0⟩
      rcases Finset.exists_max_image qs.toFinset score hfin_ne with ⟨q, hq, hmax⟩
      exact ⟨q, List.mem_toFinset.mp hq, fun q' hq' => hmax q' (List.mem_toFinset.mpr hq')⟩
    rcases hex_max with ⟨q, hq_mem, hq_max⟩
    let rest := qs.erase q
    have hperm_head : (q :: rest).Perm qs := (List.perm_cons_erase hq_mem).symm
    have hrest_len : rest.length = k := by
      have := hperm_head.length_eq
      simp only [List.length_cons] at this
      omega
    have hrest_primes : ∀ r ∈ rest, r.Prime := fun r hr =>
      hprimes r (hperm_head.mem_iff.mp (List.mem_cons_of_mem _ hr))
    let m' : Fin n → ℕ := fun i => m i / Nat.gcd (m i) q
    rcases ih rest hrest_len m' hrest_primes with ⟨rest_opt, hrest_perm, hrest_sorted⟩
    refine ⟨q :: rest_opt, (List.Perm.cons q hrest_perm).trans hperm_head, ?_⟩
    simp only [primeLayerCosts, List.pairwise_cons]
    refine ⟨?_, hrest_sorted⟩
    intro x hx
    have hrest_opt_1 : ∀ r ∈ rest_opt, 1 ≤ r := fun r hr =>
      (hrest_primes r (hrest_perm.mem_iff.mp hr)).one_le
    rcases mem_primeLayerCosts_le m' rest_opt hrest_opt_1 x hx with ⟨hx_mem, hx_le⟩
    have hx_qs : x.1 ∈ qs :=
      hperm_head.mem_iff.mp (List.mem_cons_of_mem _ (hrest_perm.mem_iff.mp hx_mem))
    have hsub : Finset.univ.filter (fun i : Fin n => x.1 ∣ m' i) ⊆
        Finset.univ.filter (fun i : Fin n => x.1 ∣ m i) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (m i) q))
    have hstep1 : 2 * bp x.1 (Finset.univ.filter (fun i : Fin n => x.1 ∣ m' i)).card ≤ score x.1 :=
      Nat.mul_le_mul_left 2 (bp_mono_n (hprimes x.1 hx_qs).one_le (Finset.card_le_card hsub))
    exact (hx_le.trans hstep1).trans (hq_max x.1 hx_qs)

/-- Helper: `primeLayerCosts` along `pre ++ q :: suf` contains the step at `q` with
rank `#{i | q ^ (pre.count q + 1) ∣ m i}`. -/
lemma mem_primeLayerCosts_append {n : ℕ} (m : Fin n → ℕ) (pre suf : List ℕ) (q : ℕ)
    (hpre : ∀ r ∈ pre, r.Prime) (hq : q.Prime) :
    (q, 2 * bp q (Finset.univ.filter (fun i : Fin n => q ^ (pre.count q + 1) ∣ m i)).card) ∈
      primeLayerCosts m (pre ++ q :: suf) := by
  have hgen : ∀ (pre : List ℕ) (m : Fin n → ℕ),
      (q, 2 * bp q (Finset.univ.filter (fun i : Fin n =>
        q ∣ (pre.foldl (fun cur r => fun j => cur j / Nat.gcd (cur j) r) m) i)).card) ∈
      primeLayerCosts m (pre ++ q :: suf) := by
    intro pre
    induction pre with
    | nil =>
      intro m
      simp only [List.nil_append, List.foldl_nil, primeLayerCosts]
      exact List.mem_cons_self ..
    | cons r rest ih =>
      intro m
      simp only [List.cons_append, primeLayerCosts, List.foldl_cons, List.mem_cons]
      exact Or.inr (ih (fun j => m j / Nat.gcd (m j) r))
  have hmem := hgen pre m
  have hfilt : Finset.univ.filter (fun i : Fin n =>
      q ∣ (pre.foldl (fun cur r => fun j => cur j / Nat.gcd (cur j) r) m) i) =
      Finset.univ.filter (fun i : Fin n => q ^ (pre.count q + 1) ∣ m i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact peel_div_prime_pow m pre hpre i q hq
  rwa [hfilt] at hmem

/-- Helper: if a prime power `q^k` divides `s.lcm f` (with positive `f`), then it divides some `f i`. -/
lemma exists_pow_dvd_of_pow_dvd_lcm {α : Type*} (s : Finset α) (f : α → ℕ) (hf : ∀ i ∈ s, 0 < f i)
    {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) (hdvd : q ^ k ∣ s.lcm f) :
    ∃ i ∈ s, q ^ k ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at hdvd
    have hle := Nat.le_of_dvd zero_lt_one hdvd
    have hge : 2 ≤ q ^ k := hq.two_le.trans (Nat.le_self_pow (by omega) q)
    omega
  | insert a s ha ih =>
    rw [Finset.lcm_insert] at hdvd
    have hfa : f a ≠ 0 := (hf a (Finset.mem_insert_self a s)).ne'
    have hslcm : s.lcm f ≠ 0 := by
      intro h0
      rcases Finset.lcm_eq_zero_iff.mp h0 with ⟨i, hi, hfi⟩
      exact (hf i (Finset.mem_insert_of_mem hi)).ne' hfi
    have hfac := (hq.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hfa hslcm)).mp hdvd
    rw [Nat.factorization_lcm hfa hslcm, Finsupp.sup_apply] at hfac
    rcases le_sup_iff.mp hfac with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s,
        (hq.pow_dvd_iff_le_factorization hfa).mpr h1⟩
    · rcases ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hq.pow_dvd_iff_le_factorization hslcm).mpr h2) with ⟨i, hi, hfi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- Helper: splitting a list at the `(a + 1)`-th occurrence of `q` when `a + 1 ≤ l.count q`. -/
lemma exists_split_count {α : Type*} [DecidableEq α] (q : α) :
    ∀ (l : List α) (a : ℕ), a + 1 ≤ l.count q →
      ∃ pre suf : List α, l = pre ++ q :: suf ∧ pre.count q = a := by
  intro l
  induction l with
  | nil => intro a h; simp at h
  | cons x rest ih =>
    intro a h
    rw [List.count_cons] at h
    by_cases hxq : x = q
    · subst hxq
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases a with
      | zero => exact ⟨[], rest, rfl, rfl⟩
      | succ a' =>
        rcases ih a' (by omega) with ⟨pre, suf, rfl, hcnt⟩
        exact ⟨x :: pre, suf, rfl, by simp [hcnt]⟩
    · simp only [beq_eq_false_iff_ne.mpr hxq] at h
      rcases ih a h with ⟨pre, suf, rfl, hcnt⟩
      exact ⟨x :: pre, suf, rfl, by simp [List.count_cons, beq_eq_false_iff_ne.mpr hxq, hcnt]⟩

/-- Helper: `q ^ a ∣ l.prod` implies `a ≤ l.count q` when all elements of `l` are prime. -/
lemma le_count_of_pow_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ (l : List ℕ) (_ : ∀ r ∈ l, r.Prime) (a : ℕ), q ^ a ∣ l.prod → a ≤ l.count q := by
  intro l
  induction l with
  | nil =>
    intro _ a hdvd
    simp only [List.prod_nil] at hdvd
    by_contra h
    have hge : 2 ≤ q ^ a := hq.two_le.trans (Nat.le_self_pow (by omega) q)
    have hle := Nat.le_of_dvd zero_lt_one hdvd
    omega
  | cons r rest ih =>
    intro hp a hdvd
    have hr : r.Prime := hp r (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.Prime := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hdvd
    rw [List.count_cons]
    by_cases hrq : r = q
    · subst hrq
      simp only [beq_self_eq_true, ↓reduceIte]
      cases a with
      | zero => omega
      | succ a' =>
        rw [pow_succ'] at hdvd
        have hdvd' : r ^ a' ∣ rest.prod := (Nat.mul_dvd_mul_iff_left hr.pos).mp hdvd
        have := ih hrest a' hdvd'
        omega
    · simp only [beq_eq_false_iff_ne.mpr hrq]
      have hcop : Nat.Coprime (q ^ a) r := ((Nat.coprime_primes hq hr).mpr (Ne.symm hrq)).pow_left a
      have hdvd' : q ^ a ∣ rest.prod := hcop.dvd_of_dvd_mul_left hdvd
      exact ih hrest a hdvd'

/-- **Theorem 2(c) (`thm:flex`(c)) complete**: Optimal sorted prime-layer chain for any
finite abelian group `G = Pi i : Fin n, ZMod (m i)` (`m i > 0`, `M = lcm_i m_i >= 2`),
minimizing `chainCost` over ALL valid prime-layer orderings and strictly beating the
largest-prime bound `1 + 2 * (M - 1) * bp (largestPrimeFactor M) n` whenever some
invariant factor satisfies `m i₀ < M`. -/
theorem egzConst_optimal_primeLayer_chain {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (hM2 : 2 ≤ Finset.univ.lcm m) :
    have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
    let M := Finset.univ.lcm m
    ∃ qs_opt : List ℕ,
      (∀ q ∈ qs_opt, q.Prime) ∧
      qs_opt.prod = M ∧
      (primeLayerCosts m qs_opt).Pairwise (fun x y => y.2 ≤ x.2) ∧
      egzConst (∀ i : Fin n, ZMod (m i)) ≤ chainCost (primeLayerCosts m qs_opt) ∧
      (∀ qs : List ℕ, (∀ q ∈ qs, q.Prime) → qs.prod = M →
        chainCost (primeLayerCosts m qs_opt) ≤ chainCost (primeLayerCosts m qs)) ∧
      chainCost (primeLayerCosts m qs_opt) ≤ 1 + 2 * (M - 1) * bp (largestPrimeFactor M) n ∧
      ((∃ i₀ : Fin n, m i₀ < M) →
        chainCost (primeLayerCosts m qs_opt) < 1 + 2 * (M - 1) * bp (largestPrimeFactor M) n) := by
  have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  set M := Finset.univ.lcm m with hM_def
  have hM0 : M ≠ 0 := by omega
  let qs0 := M.primeFactorsList
  have hqs0_primes : ∀ q ∈ qs0, q.Prime := fun q hq => Nat.prime_of_mem_primeFactorsList hq
  have hqs0_prod : qs0.prod = M := Nat.prod_primeFactorsList hM0
  rcases exists_sorted_primeLayer_perm qs0 m hqs0_primes with ⟨qs_opt, hperm0, hsorted⟩
  have hopt_primes : ∀ q ∈ qs_opt, q.Prime := fun q hq => hqs0_primes q (hperm0.mem_iff.mp hq)
  have hopt_prod : qs_opt.prod = M := (hperm0.prod_eq).trans hqs0_prod
  have hfst_eq : ∀ (qs : List ℕ) (m' : Fin n → ℕ), (primeLayerCosts m' qs).map Prod.fst = qs := by
    intro qs
    induction qs with
    | nil => intro m'; simp [primeLayerCosts]
    | cons q rest ih =>
      intro m'
      simp only [primeLayerCosts, List.map_cons, ih]
  have hopt_gt1 : ∀ x ∈ primeLayerCosts m qs_opt, 1 ≤ x.1 := fun x hx => by
    have hmem : x.1 ∈ (primeLayerCosts m qs_opt).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hfst_eq] at hmem
    exact (hopt_primes x.1 hmem).one_le
  have hC_le_max : ∀ x ∈ primeLayerCosts m qs_opt, x.2 ≤ 2 * bp (largestPrimeFactor M) n := by
    intro x hx
    rcases mem_primeLayerCosts_le m qs_opt (fun r hr => (hopt_primes r hr).one_le) x hx with
      ⟨hx_qs, hx_le⟩
    have hq : x.1.Prime := hopt_primes x.1 hx_qs
    have hq_dvd : x.1 ∣ M := by rw [← hopt_prod]; exact List.dvd_prod hx_qs
    have hq_le_P : x.1 ≤ largestPrimeFactor M := le_largestPrimeFactor hq hq_dvd hM0
    have hcard_le : (Finset.univ.filter (fun i : Fin n => x.1 ∣ m i)).card ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => x.1 ∣ m i)
    calc
      x.2 ≤ 2 * bp x.1 (Finset.univ.filter (fun i : Fin n => x.1 ∣ m i)).card := hx_le
      _ ≤ 2 * bp x.1 n := Nat.mul_le_mul_left 2 (bp_mono_n hq.one_le hcard_le)
      _ ≤ 2 * bp (largestPrimeFactor M) n := Nat.mul_le_mul_left 2 (bp_mono_q hq.pos hq_le_P)
  refine ⟨qs_opt, hopt_primes, hopt_prod, hsorted,
    egzConst_primeLayer_chain_le m hm qs_opt hopt_primes hopt_prod, ?_, ?_, ?_⟩
  · intro qs hqs_primes hqs_prod
    have hperm_qs : qs_opt.Perm qs :=
      hperm0.trans (Nat.primeFactorsList_unique hqs_prod hqs_primes).symm
    have hperm_L : (primeLayerCosts m qs_opt).Perm (primeLayerCosts m qs) :=
      primeLayerCosts_perm_of_perm hperm_qs m hopt_primes
    unfold chainCost
    exact Nat.add_le_add_left (chainDelta_sorted_le_perm hperm_L hopt_gt1 hsorted) 1
  · unfold chainCost
    have hle := chainDelta_le_max (primeLayerCosts m qs_opt) (2 * bp (largestPrimeFactor M) n)
      hopt_gt1 hC_le_max
    rw [hfst_eq, hopt_prod] at hle
    have hmul : (M - 1) * (2 * bp (largestPrimeFactor M) n) =
        2 * (M - 1) * bp (largestPrimeFactor M) n := by ring
    omega
  · rintro ⟨i₀, hi₀_lt⟩
    have hi₀_dvd : m i₀ ∣ M := Finset.dvd_lcm (Finset.mem_univ i₀)
    rcases hi₀_dvd with ⟨d, hd⟩
    have hd_ge2 : 2 ≤ d := by
      by_contra h
      have hd1 : d = 0 ∨ d = 1 := by omega
      rcases hd1 with rfl | rfl
      · simp at hd; omega
      · simp at hd; omega
    rcases Nat.exists_prime_and_dvd (by omega : d ≠ 1) with ⟨q, hq, hqd⟩
    set a := (m i₀).factorization q
    have hqa_dvd : q ^ a ∣ m i₀ := Nat.ordProj_dvd (m i₀) q
    have hqa1_not : ¬ q ^ (a + 1) ∣ m i₀ := by
      intro hdvd
      have := (hq.pow_dvd_iff_le_factorization (hm i₀).ne').mp hdvd
      omega
    have hqa1_dvd_M : q ^ (a + 1) ∣ M := by
      rw [hd, pow_succ]
      exact mul_dvd_mul hqa_dvd hqd
    have ha1_le_cnt : a + 1 ≤ qs_opt.count q :=
      le_count_of_pow_dvd_prod hq qs_opt hopt_primes (a + 1) (by rwa [hopt_prod])
    rcases exists_split_count q qs_opt a ha1_le_cnt with ⟨pre, suf, hsplit, hpre_cnt⟩
    have hpre_primes : ∀ r ∈ pre, r.Prime := fun r hr =>
      hopt_primes r (by rw [hsplit]; exact List.mem_append_left _ hr)
    have hstep_mem :
        (q, 2 * bp q (Finset.univ.filter (fun i : Fin n => q ^ (a + 1) ∣ m i)).card) ∈
        primeLayerCosts m qs_opt := by
      rw [hsplit, ← hpre_cnt]
      exact mem_primeLayerCosts_append m pre suf q hpre_primes hq
    set r := (Finset.univ.filter (fun i : Fin n => q ^ (a + 1) ∣ m i)).card
    have hr_lt_n : r < n := by
      have hss : Finset.univ.filter (fun i : Fin n => q ^ (a + 1) ∣ m i) ⊂ Finset.univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin n => q ^ (a + 1) ∣ m i) := by
          rw [heq]; exact Finset.mem_univ i₀
        exact hqa1_not (Finset.mem_filter.mp hmem).2
      simpa [r] using Finset.card_lt_card hss
    have hr_pos : 1 ≤ r := by
      rcases exists_pow_dvd_of_pow_dvd_lcm Finset.univ m (fun i _ => hm i) hq (by omega)
        hqa1_dvd_M with ⟨i₁, _, hi₁⟩
      exact Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, hi₁⟩⟩
    have hq_le_P : q ≤ largestPrimeFactor M :=
      le_largestPrimeFactor hq ((dvd_pow_self q (by omega : a + 1 ≠ 0)).trans hqa1_dvd_M) hM0
    have hbp_lt : bp q r < bp (largestPrimeFactor M) n :=
      (bp_strictMono_n_pos hq.two_le hr_pos hr_lt_n).trans_le (bp_mono_q hq.pos hq_le_P)
    have hlt_delta := chainDelta_lt_max (primeLayerCosts m qs_opt)
      (2 * bp (largestPrimeFactor M) n)
      (fun x hx => by
        have hmem : x.1 ∈ (primeLayerCosts m qs_opt).map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
        rw [hfst_eq] at hmem
        exact (hopt_primes x.1 hmem).two_le)
      hC_le_max
      ⟨(q, 2 * bp q r), hstep_mem, by omega⟩
    rw [hfst_eq, hopt_prod] at hlt_delta
    unfold chainCost
    have hmul : (M - 1) * (2 * bp (largestPrimeFactor M) n) =
        2 * (M - 1) * bp (largestPrimeFactor M) n := by ring
    omega

/-- Short zero-sum constant `eta(G)` immediately inherits the prime-layer chain bound
via `eta(G) <= s(G) - m + 1`. -/
theorem etaConst_primeLayer_chain_le {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (qs : List ℕ) (hprimes : ∀ q ∈ qs, q.Prime) (hprod : qs.prod = Finset.univ.lcm m) :
    have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
    etaConst (∀ i : Fin n, ZMod (m i)) ≤ chainCost (primeLayerCosts m qs) - Finset.univ.lcm m + 1 := by
  have : ∀ i, NeZero (m i) := fun i => ⟨(hm i).ne'⟩
  have hexp : AddMonoid.exponent (∀ i : Fin n, ZMod (m i)) = Finset.univ.lcm m :=
    addMonoidExponent_pi_zmod m hm
  have heta := etaConst_le_egzConst_sub (G := ∀ i : Fin n, ZMod (m i))
  have hs := egzConst_primeLayer_chain_le m hm qs hprimes hprod
  rw [hexp] at heta
  omega

end PrimeLayerChains

end EGZBelow4
