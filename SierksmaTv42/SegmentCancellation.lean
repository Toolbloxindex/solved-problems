module

public import SierksmaTv42.PlanarWords

/-!
# Telescoping Potentials and the Segment-Cancellation Identity (Section 2.2, Lemma 2.1)

This module proves Lemma 2.1 (`lem:cancel`): for every generic 10-point configuration `a`
in `ℝ^2` and every integer potential `F : List Bool → ℤ` satisfying `F (flipWord s) = -F s`
on 8-bit words,
`∑_{p : Fin 10} pointGain F (pointWord p) + ∑_{X ∈ properCrossings a} crossingGain F A_X B_X = 0`.

The proof is entirely algebraic (using 2x2 determinant linearity along each of the 45 segments,
with zero calculus or trigonometry):
1. Reference-ray rotation (`sortedByRay_rotate`, `angularWord_rotate`).
2. Point outgoing words and `sum_outWord_eq_pointGain`.
3. Canonical crossing splits, orientation invariance of crossing jumps, and
   `crossingEdgeJump_sum_eq_crossingGain`.
4. Exact piecewise-constant word tracking and telescoping along each segment `p → q`
   (`segment_telescope`), followed by summing over all 45 unordered segments.
-/

@[expose] public section

namespace SierksmaTv42

open scoped BigOperators

/-! ### Reference-ray rotation -/

/-- When `0 < det2 r r'`, rotating the reference ray from `r` to `r'` splits the sorted ray list
`L = sortedByRay r v S` as `L = L_A ++ L_B` (rays before `r'` vs after `r'`), sends the sorted
list for `r'` to `L_B ++ L_A`, preserves bits on `L_B`, and complements bits on `L_A`. -/
theorem sortedByRay_rotate {ι : Type*} [DecidableEq ι] {r r' : Pt} {v : ι → Pt} {S : Finset ι}
    (hrr' : 0 < det2 r r')
    (hr : ∀ i ∈ S, det2 r (v i) ≠ 0)
    (hr' : ∀ i ∈ S, det2 r' (v i) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0) :
    let L := sortedByRay r v S
    let LA := L.filter (fun i => decide (0 < det2 (repRay r (v i)) r'))
    let LB := L.filter (fun i => decide (0 < det2 r' (repRay r (v i))))
    L = LA ++ LB ∧
    sortedByRay r' v S = LB ++ LA ∧
    (∀ i ∈ LA, bitOf r' (v i) = !(bitOf r (v i)) ∧ repRay r' (v i) = -repRay r (v i)) ∧
    (∀ i ∈ LB, bitOf r' (v i) = bitOf r (v i) ∧ repRay r' (v i) = repRay r (v i)) := by
  classical
  intro L LA LB
  have hspec := sortedByRay_spec hr hsep
  have hmemS : ∀ i ∈ L, i ∈ S := fun i hi => by
    have h1 : i ∈ L.toFinset := List.mem_toFinset.mpr hi
    rwa [hspec.2.1] at h1
  -- For every `i ∈ L`, `det2 r' (repRay r (v i)) ≠ 0`.
  have hne_rep : ∀ i ∈ L, det2 r' (repRay r (v i)) ≠ 0 := by
    intro i hi h0
    apply hr' i (hmemS i hi)
    rw [repRay_eq_sign_smul r (v i), det2_smul_right, h0, mul_zero]
  -- Helper: compute `bitOf r'` and `repRay r'` on `LA` and `LB`.
  have hLA_prop : ∀ i ∈ LA, bitOf r' (v i) = !(bitOf r (v i)) ∧ repRay r' (v i) = -repRay r (v i) := by
    intro i hi
    have hiL : i ∈ L := (List.mem_filter.mp hi).1
    have hlt : 0 < det2 (repRay r (v i)) r' := of_decide_eq_true (List.mem_filter.mp hi).2
    have hneg : det2 r' (repRay r (v i)) < 0 := by rw [det2_antisymm]; linarith
    have hmul : det2 r' (v i) = (if bitOf r (v i) then (1 : ℝ) else -1) * det2 r' (repRay r (v i)) := by
      conv_lhs => rw [repRay_eq_sign_smul r (v i)]
      exact det2_smul_right _ _ _
    constructor
    · simp only [bitOf]
      by_cases hb : 0 < det2 r (v i)
      · have h1 : bitOf r (v i) = true := by simp [bitOf, hb]
        rw [h1] at hmul
        simp only [↓reduceIte, one_mul] at hmul
        have hn : ¬ (0 < det2 r' (v i)) := by linarith
        simp [hb, hn]
      · have h0 : bitOf r (v i) = false := by simp [bitOf, hb]
        rw [h0] at hmul
        simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hmul
        have hp : 0 < det2 r' (v i) := by linarith
        simp [hb, hp]
    · simp only [repRay]
      by_cases hb : 0 < det2 r (v i)
      · have h1 : bitOf r (v i) = true := by simp [bitOf, hb]
        rw [h1] at hmul
        simp only [↓reduceIte, one_mul] at hmul
        have hn : ¬ (0 < det2 r' (v i)) := by linarith
        simp [hb, hn]
      · have h0 : bitOf r (v i) = false := by simp [bitOf, hb]
        rw [h0] at hmul
        simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hmul
        have hp : 0 < det2 r' (v i) := by linarith
        simp [hb, hp]
  have hLB_prop : ∀ i ∈ LB, bitOf r' (v i) = bitOf r (v i) ∧ repRay r' (v i) = repRay r (v i) := by
    intro i hi
    have hpos : 0 < det2 r' (repRay r (v i)) := of_decide_eq_true (List.mem_filter.mp hi).2
    have hmul : det2 r' (v i) = (if bitOf r (v i) then (1 : ℝ) else -1) * det2 r' (repRay r (v i)) := by
      conv_lhs => rw [repRay_eq_sign_smul r (v i)]
      exact det2_smul_right _ _ _
    constructor
    · simp only [bitOf]
      by_cases hb : 0 < det2 r (v i)
      · have h1 : bitOf r (v i) = true := by simp [bitOf, hb]
        rw [h1] at hmul
        simp only [↓reduceIte, one_mul] at hmul
        have hp : 0 < det2 r' (v i) := by linarith
        simp [hb, hp]
      · have h0 : bitOf r (v i) = false := by simp [bitOf, hb]
        rw [h0] at hmul
        simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hmul
        have hn : ¬ (0 < det2 r' (v i)) := by linarith
        simp [hb, hn]
    · simp only [repRay]
      by_cases hb : 0 < det2 r (v i)
      · have h1 : bitOf r (v i) = true := by simp [bitOf, hb]
        rw [h1] at hmul
        simp only [↓reduceIte, one_mul] at hmul
        have hp : 0 < det2 r' (v i) := by linarith
        simp [hb, hp]
      · have h0 : bitOf r (v i) = false := by simp [bitOf, hb]
        rw [h0] at hmul
        simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hmul
        have hn : ¬ (0 < det2 r' (v i)) := by linarith
        simp [hb, hn]
  -- Every element of `LA` precedes every element of `LB` under `rayLt r`.
  have hLA_lt_LB : ∀ a ∈ LA, ∀ b ∈ LB, rayLt r (v a) (v b) := by
    intro a ha b hb
    have haL := (List.mem_filter.mp ha).1
    have hbL := (List.mem_filter.mp hb).1
    have ha1 : 0 < det2 (repRay r (v a)) r' := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb1 : 0 < det2 r' (repRay r (v b)) := of_decide_eq_true (List.mem_filter.mp hb).2
    have hrep_r' : repRay r r' = r' := by simp [repRay, hrr']
    have h1 : rayLt r (v a) r' := by simpa [rayLt, hrep_r'] using ha1
    have h2 : rayLt r r' (v b) := by simpa [rayLt, hrep_r'] using hb1
    exact rayLt_trans (hr a (hmemS a haL)) (ne_of_gt hrr') (hr b (hmemS b hbL)) h1 h2
  -- Show `L = LA ++ LB` by uniqueness of sorted lists under `rayLt r`!
  have hL_eq : L = LA ++ LB := by
    have hto : (LA ++ LB).toFinset = S := by
      rw [← hspec.2.1]
      ext i
      simp only [List.mem_toFinset, List.mem_append, LA, LB, List.mem_filter,
        decide_eq_true_eq]
      constructor
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
      · intro hi
        rcases lt_or_gt_of_ne (hne_rep i hi) with hlt | hgt
        · exact Or.inl ⟨hi, by rw [det2_antisymm]; linarith⟩
        · exact Or.inr ⟨hi, hgt⟩
    have hpw : (LA ++ LB).Pairwise (fun i j => rayLt r (v i) (v j)) := by
      rw [List.pairwise_append]
      exact ⟨hspec.2.2.filter _, hspec.2.2.filter _, hLA_lt_LB⟩
    exact sortedByRay_eq_of_pairwise hr hsep hto hpw
  -- Show `sortedByRay r' v S = LB ++ LA` by uniqueness under `rayLt r'`!
  have hL'_eq : sortedByRay r' v S = LB ++ LA := by
    have hto : (LB ++ LA).toFinset = S := by
      rw [← hspec.2.1]
      change (LB ++ LA).toFinset = L.toFinset
      rw [hL_eq]
      ext i
      simp [or_comm]
    have hpw : (LB ++ LA).Pairwise (fun i j => rayLt r' (v i) (v j)) := by
      rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · have hpwB : LB.Pairwise (fun i j => rayLt r (v i) (v j)) := hspec.2.2.filter _
        refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
        have h1 := List.pairwise_iff_getElem.mp hpwB a b ha hb hab
        have hBa := (hLB_prop _ (List.getElem_mem ha)).2
        have hBb := (hLB_prop _ (List.getElem_mem hb)).2
        simpa [rayLt, hBa, hBb] using h1
      · have hpwA : LA.Pairwise (fun i j => rayLt r (v i) (v j)) := hspec.2.2.filter _
        refine List.pairwise_iff_getElem.mpr fun a b ha hb hab => ?_
        have h1 := List.pairwise_iff_getElem.mp hpwA a b ha hb hab
        have hAa := (hLA_prop _ (List.getElem_mem ha)).2
        have hAb := (hLA_prop _ (List.getElem_mem hb)).2
        simpa [rayLt, hAa, hAb, det2_neg_left, det2_neg_right, neg_neg] using h1
      · intro b hb a ha
        have hBb := (hLB_prop b hb).2
        have hAa := (hLA_prop a ha).2
        have hab := hLA_lt_LB a ha b hb
        simp only [rayLt, hBb, hAa, det2_neg_right]
        rw [det2_antisymm]
        simpa [rayLt] using hab
    exact sortedByRay_eq_of_pairwise hr' hsep hto hpw
  exact ⟨hL_eq, hL'_eq, hLA_prop, hLB_prop⟩

theorem angularWord_rotate {ι : Type*} [DecidableEq ι] {r r' : Pt} {v : ι → Pt} {S : Finset ι}
    (hrr' : 0 < det2 r r')
    (hr : ∀ i ∈ S, det2 r (v i) ≠ 0)
    (hr' : ∀ i ∈ S, det2 r' (v i) ≠ 0)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → det2 (v i) (v j) ≠ 0) :
    let L := sortedByRay r v S
    let LA := L.filter (fun i => decide (0 < det2 (repRay r (v i)) r'))
    let LB := L.filter (fun i => decide (0 < det2 r' (repRay r (v i))))
    angularWord r v S = LA.map (fun i => bitOf r (v i)) ++ LB.map (fun i => bitOf r (v i)) ∧
    angularWord r' v S = LB.map (fun i => bitOf r (v i)) ++ flipWord (LA.map (fun i => bitOf r (v i))) := by
  classical
  intro L LA LB
  rcases sortedByRay_rotate hrr' hr hr' hsep with ⟨hL, hL', hLA, hLB⟩
  constructor
  · rw [angularWord, hL, List.map_append]
  · rw [angularWord, hL', List.map_append, flipWord, List.map_map]
    congr 1
    · exact List.map_congr_left fun i hi => (hLB i hi).1
    · exact List.map_congr_left fun i hi => (hLA i hi).1

/-! ### Valid reference ray and point outgoing words -/

/-- For any finite set of nonzero planar vectors, there exists a vector `r` avoiding all of them. -/
theorem exists_valid_refRay {ι : Type*} [DecidableEq ι] (v : ι → Pt) (S : Finset ι)
    (hne : ∀ i ∈ S, v i ≠ 0) :
    ∃ r : Pt, ∀ i ∈ S, det2 r (v i) ≠ 0 := by
  classical
  -- Test `r_k = ![1, k]` for `k : Fin (S.card + 1)`.
  by_contra hall
  push Not at hall
  have hhit : ∀ k : Fin (S.card + 1), ∃ i ∈ S, det2 ![1, (k.val : ℝ)] (v i) = 0 := fun k =>
    hall ![1, (k.val : ℝ)]
  choose hit hhit_S hhit_zero using hhit
  -- `hit : Fin (S.card + 1) → S` cannot be injective by pigeonhole.
  have hlt : S.card < (Finset.univ : Finset (Fin (S.card + 1))).card := by simp
  obtain ⟨k1, _, k2, _, hk12, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun k _ => hhit_S k)
  set i := hit k1
  have h1 : det2 ![1, (k1.val : ℝ)] (v i) = 0 := hhit_zero k1
  have h2 : det2 ![1, (k2.val : ℝ)] (v i) = 0 := heq ▸ hhit_zero k2
  simp only [det2, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at h1 h2
  have hvi0 : v i 0 = 0 := by
    have hdiff : ((k1.val : ℝ) - (k2.val : ℝ)) * v i 0 = 0 := by linarith
    have hkne : (k1.val : ℝ) - (k2.val : ℝ) ≠ 0 := by
      intro h0
      have : (k1.val : ℝ) = (k2.val : ℝ) := sub_eq_zero.mp h0
      exact hk12 (Fin.ext (Nat.cast_injective this))
    exact (mul_eq_zero.mp hdiff).resolve_left hkne
  have hvi1 : v i 1 = 0 := by rw [hvi0, mul_zero, sub_zero] at h1; exact h1
  apply hne i (hhit_S k1)
  ext c
  fin_cases c
  · exact hvi0
  · exact hvi1

/-- Chosen valid reference ray at input point `p` of a generic 10-point configuration. -/
noncomputable def pointRefRay (a : Fin 10 → Pt) (hgen : IsGeneric a) (p : Fin 10) : Pt :=
  Classical.choose (exists_valid_refRay (fun j => a j - a p) (Finset.univ.erase p)
    (fun _ hj h0 => Finset.ne_of_mem_erase hj (isGeneric_injective hgen (sub_eq_zero.mp h0))))

theorem pointRefRay_spec (a : Fin 10 → Pt) (hgen : IsGeneric a) (p : Fin 10) :
    ∀ j ∈ Finset.univ.erase p, det2 (pointRefRay a hgen p) (a j - a p) ≠ 0 :=
  Classical.choose_spec (exists_valid_refRay (fun j => a j - a p) (Finset.univ.erase p)
    (fun _ hj h0 => Finset.ne_of_mem_erase hj (isGeneric_injective hgen (sub_eq_zero.mp h0))))

/-- The 9-bit angular word at input point `p`. -/
noncomputable def pointWord (a : Fin 10 → Pt) (hgen : IsGeneric a) (p : Fin 10) : List Bool :=
  angularWord (pointRefRay a hgen p) (fun j => a j - a p) (Finset.univ.erase p)

/-- The 8-bit outgoing angular word from `p` toward `q` (`q ≠ p`). -/
noncomputable def outWord (a : Fin 10 → Pt) (p q : Fin 10) : List Bool :=
  angularWord (a q - a p) (fun j => a j - a p) ((Finset.univ.erase p).erase q)

theorem point_sep {a : Fin 10 → Pt} (hgen : IsGeneric a) (p : Fin 10) :
    ∀ i ∈ Finset.univ.erase p, ∀ j ∈ Finset.univ.erase p, i ≠ j →
      det2 (a i - a p) (a j - a p) ≠ 0 := by
  intro i hi j hj hij
  exact hgen.1 p i j (Finset.ne_of_mem_erase hi).symm (Finset.ne_of_mem_erase hj).symm hij

theorem pointWord_length (a : Fin 10 → Pt) (hgen : IsGeneric a) (p : Fin 10) :
    (pointWord a hgen p).length = 9 := by
  rw [pointWord, angularWord_length (pointRefRay_spec a hgen p) (point_sep hgen p),
    Finset.card_erase_of_mem (Finset.mem_univ p)]
  simp

theorem outWord_length {a : Fin 10 → Pt} (hgen : IsGeneric a) {p q : Fin 10} (hpq : p ≠ q) :
    (outWord a p q).length = 8 := by
  have hr : ∀ j ∈ (Finset.univ.erase p).erase q, det2 (a q - a p) (a j - a p) ≠ 0 := by
    intro j hj
    exact hgen.1 p q j hpq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
      (Finset.ne_of_mem_erase hj).symm
  have hsep : ∀ i ∈ (Finset.univ.erase p).erase q, ∀ j ∈ (Finset.univ.erase p).erase q,
      i ≠ j → det2 (a i - a p) (a j - a p) ≠ 0 := fun i hi j hj =>
    point_sep hgen p i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
  rw [outWord, angularWord_length hr hsep,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
    Finset.card_erase_of_mem (Finset.mem_univ p)]
  simp

theorem triPartCount_point_eq_birch (a : Fin 10 → Pt) (hgen : IsGeneric a) (p : Fin 10) :
    triPartCount (fun i => a i - a p) (Finset.univ.erase p) = birch (pointWord a hgen p) := by
  apply triPartCount_eq_birch (pointRefRay a hgen p) _ _ (pointRefRay_spec a hgen p) (point_sep hgen p)
  rw [Finset.card_erase_of_mem (Finset.mem_univ p)]
  simp

/-- Structural helper equating `pointGainAux` to a sum over splits of a list. -/
private theorem pointGainAux_eq_sum {ι : Type*} (F : List Bool → ℤ) (bit : ι → Bool)
    (out : ι → List Bool) (pre L : List ι)
    (hmatch : ∀ a x b, pre.reverse ++ L = a ++ [x] ++ b →
      out x = outgoingWord (a.map bit) (bit x) (b.map bit)) :
    pointGainAux F (pre.map bit) (L.map bit) = (L.map (fun x => F (out x))).sum := by
  induction L generalizing pre with
  | nil => simp [pointGainAux]
  | cons x t ih =>
    simp only [List.map_cons, pointGainAux, List.sum_cons]
    congr 1
    · have hx := hmatch pre.reverse x t (by simp)
      rw [hx, List.map_reverse]
    · have hrec := ih (x :: pre) (fun a y b hab => hmatch a y b (by simpa [List.append_assoc] using hab))
      simpa [List.map_cons] using hrec

/-- **Point outgoing-word identity (Section 2.2)**:
Summing `F (outWord a p q)` over all 9 neighbors `q ≠ p` equals `pointGain F (pointWord a hgen p)`. -/
theorem sum_outWord_eq_pointGain (a : Fin 10 → Pt) (hgen : IsGeneric a)
    (F : List Bool → ℤ) (p : Fin 10) :
    ∑ q ∈ Finset.univ.erase p, F (outWord a p q) = pointGain F (pointWord a hgen p) := by
  classical
  set r := pointRefRay a hgen p
  set v : Fin 10 → Pt := fun j => a j - a p
  set S : Finset (Fin 10) := Finset.univ.erase p
  have hr := pointRefRay_spec a hgen p
  have hsep := point_sep hgen p
  have hspec := sortedByRay_spec hr hsep
  set L := sortedByRay r v S
  have hmatch : ∀ (LA : List (Fin 10)) (q : Fin 10) (LB : List (Fin 10)),
      L = LA ++ [q] ++ LB →
      outWord a p q = outgoingWord (LA.map (fun j => bitOf r (v j))) (bitOf r (v q))
        (LB.map (fun j => bitOf r (v j))) := by
    intro LA q LB hL_eq
    have hqL : q ∈ L := by rw [hL_eq]; simp
    have hqS : q ∈ S := by
      have h1 : q ∈ L.toFinset := List.mem_toFinset.mpr hqL
      rwa [hspec.2.1] at h1
    have hqp : q ≠ p := Finset.ne_of_mem_erase hqS
    set S' := S.erase q
    have hrS' : ∀ j ∈ S', det2 r (v j) ≠ 0 := fun j hj => hr j (Finset.mem_of_mem_erase hj)
    have hsepS' : ∀ i ∈ S', ∀ j ∈ S', i ≠ j → det2 (v i) (v j) ≠ 0 := fun i hi j hj =>
      hsep i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    -- `sortedByRay r v S' = LA ++ LB`.
    have hnd_eq : (LA ++ [q] ++ LB).Nodup := hL_eq ▸ hspec.1
    have hq_not_AB : q ∉ LA ++ LB := by
      have hnd' : (LA ++ q :: LB).Nodup := by simpa [List.append_assoc] using hnd_eq
      rcases List.nodup_append.mp hnd' with ⟨_, hcons, hdisj⟩
      intro hin
      rcases List.mem_append.mp hin with hA | hB
      · exact hdisj q hA q (by simp) rfl
      · exact (List.nodup_cons.mp hcons).1 hB
    have htoS' : (LA ++ LB).toFinset = S' := by
      ext j
      have hLto : j ∈ L ↔ j ∈ S := by
        rw [← List.mem_toFinset, hspec.2.1]
      rw [Finset.mem_erase, ← hLto, hL_eq]
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro hj
        refine ⟨fun h => hq_not_AB (by rw [← h]; exact List.mem_append.mpr hj), ?_⟩
        rcases hj with hA | hB
        · exact Or.inl (Or.inl hA)
        · exact Or.inr hB
      · rintro ⟨hjq, (hA | rfl) | hB⟩
        · exact Or.inl hA
        · exact (hjq rfl).elim
        · exact Or.inr hB
    have hpw_eq : (LA ++ [q] ++ LB).Pairwise (fun i j => rayLt r (v i) (v j)) := hL_eq ▸ hspec.2.2
    have hpwS' : (LA ++ LB).Pairwise (fun i j => rayLt r (v i) (v j)) :=
      hpw_eq.sublist (by simp [List.append_assoc])
    have hsortS' : sortedByRay r v S' = LA ++ LB :=
      sortedByRay_eq_of_pairwise hrS' hsepS' htoS' hpwS'
    -- Apply `angularWord_rotate` from `r` to `r' = repRay r (v q)`.
    set r' := repRay r (v q)
    have hrr' : 0 < det2 r r' := det2_repRay_pos (hr q hqS)
    have hr'S' : ∀ j ∈ S', det2 r' (v j) ≠ 0 := by
      intro j hj h0
      have hne := hsep q hqS j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
      apply hne
      change det2 (v q) (v j) = 0
      rw [repRay_eq_sign_smul r (v q), det2_smul_left]
      simp only [r'] at h0
      rw [h0, mul_zero]
    have hrot := angularWord_rotate hrr' hrS' hr'S' hsepS'
    -- Identify the two filtered halves of `LA ++ LB` as `LA` and `LB`!
    have hLA_lt_q : ∀ x ∈ LA, 0 < det2 (repRay r (v x)) r' := by
      intro x hx
      have hpw' : (LA ++ q :: LB).Pairwise (fun i j => rayLt r (v i) (v j)) := by
        simpa [List.append_assoc] using hpw_eq
      exact (List.pairwise_append.mp hpw').2.2 x hx q (by simp)
    have hq_lt_LB : ∀ y ∈ LB, 0 < det2 r' (repRay r (v y)) := by
      intro y hy
      have hpw' : (LA ++ q :: LB).Pairwise (fun i j => rayLt r (v i) (v j)) := by
        simpa [List.append_assoc] using hpw_eq
      exact (List.pairwise_cons.mp (List.pairwise_append.mp hpw').2.1).1 y hy
    have hfiltA : (sortedByRay r v S').filter (fun i => decide (0 < det2 (repRay r (v i)) r')) = LA := by
      rw [hsortS', List.filter_append]
      have hA : LA.filter (fun i => decide (0 < det2 (repRay r (v i)) r')) = LA :=
        List.filter_eq_self.mpr fun x hx => decide_eq_true (hLA_lt_q x hx)
      have hB : LB.filter (fun i => decide (0 < det2 (repRay r (v i)) r')) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by
          simp only [decide_eq_true_eq, not_lt]
          rw [det2_antisymm]
          linarith [hq_lt_LB y hy]
      rw [hA, hB, List.append_nil]
    have hfiltB : (sortedByRay r v S').filter (fun i => decide (0 < det2 r' (repRay r (v i)))) = LB := by
      rw [hsortS', List.filter_append]
      have hA : LA.filter (fun i => decide (0 < det2 r' (repRay r (v i)))) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx => by
          simp only [decide_eq_true_eq, not_lt]
          rw [det2_antisymm]
          linarith [hLA_lt_q x hx]
      have hB : LB.filter (fun i => decide (0 < det2 r' (repRay r (v i)))) = LB :=
        List.filter_eq_self.mpr fun y hy => decide_eq_true (hq_lt_LB y hy)
      rw [hA, hB, List.nil_append]
    have hrot_word : angularWord r' v S' =
        LB.map (fun i => bitOf r (v i)) ++ flipWord (LA.map (fun i => bitOf r (v i))) := by
      simpa [hfiltA, hfiltB] using hrot.2
    -- Relate `v q = a q - a p` to `± r'`.
    simp only [outWord, outgoingWord]
    change angularWord (v q) v S' = _
    by_cases ht : bitOf r (v q) = true
    · have hvq : v q = r' := by
        have h := repRay_eq_sign_smul r (v q)
        simpa [ht, r'] using h
      rw [ht, hvq, hrot_word]
      rfl
    · have htf : bitOf r (v q) = false := Bool.eq_false_iff.mpr ht
      have hvq : v q = -r' := by
        have h := repRay_eq_sign_smul r (v q)
        simpa [htf, r'] using h
      rw [htf, hvq, angularWord_neg_ref hr'S' hsepS', hrot_word]
      rfl
  have hsum_list : pointGain F (pointWord a hgen p) = (L.map (fun q => F (outWord a p q))).sum := by
    rw [pointGain, pointWord, angularWord]
    exact pointGainAux_eq_sum F (fun j => bitOf r (v j)) (fun q => outWord a p q) [] L
      (fun LA q LB h => hmatch LA q LB (by simpa using h))
  rw [hsum_list]
  change ∑ q ∈ Finset.univ.erase p, F (outWord a p q) = _
  rw [← hspec.2.1, List.sum_toFinset _ hspec.1]

/-! ### Crossing splits, orientation invariance, and crossing gains -/

/-- Remaining 6 vertices at a proper crossing `X`. -/
def crossingRest (X : Finset (Finset (Fin 10))) : Finset (Fin 10) :=
  Finset.univ \ X.biUnion id

/-- Noncollinearity of any two remaining points with the crossing point `z = crossingPt a X`. -/
theorem crossing_sep {a : Fin 10 → Pt} (hgen : IsGeneric a) {X : Finset (Finset (Fin 10))}
    (hX : X ∈ properCrossings a) :
    ∀ u ∈ crossingRest X, ∀ w ∈ crossingRest X, u ≠ w →
      det2 (a u - crossingPt a X) (a w - crossingPt a X) ≠ 0 := by
  rcases mem_properCrossings_iff.mp hX with ⟨_, i, j, k, l, hcard4, hXeq, hseg⟩
  have hpt : crossingPt a X = crossPt (a i) (a j) (a k) (a l) := crossingPt_eq hcard4 hXeq hseg
  have hne_ij_kl := det2_ne_zero_of_segCross hseg
  have hXbi : X.biUnion id = {i, j, k, l} := by
    rw [hXeq]; ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e, rfl | rfl, hxe⟩
      · rcases Finset.mem_insert.mp hxe with rfl | hxj
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hxj))
      · rcases Finset.mem_insert.mp hxe with rfl | hxl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hxl)))
    · rintro (h | h | h | h)
      · exact ⟨{i, j}, Or.inl rfl, by simp [h]⟩
      · exact ⟨{i, j}, Or.inl rfl, by simp [h]⟩
      · exact ⟨{k, l}, Or.inr rfl, by simp [h]⟩
      · exact ⟨{k, l}, Or.inr rfl, by simp [h]⟩
  intro u hu w hw huw h0
  have hu_not : u ∉ ({i, j, k, l} : Finset (Fin 10)) := by
    rw [← hXbi]; exact (Finset.mem_sdiff.mp hu).2
  have hw_not : w ∉ ({i, j, k, l} : Finset (Fin 10)) := by
    rw [← hXbi]; exact (Finset.mem_sdiff.mp hw).2
  have hcard6 : ({i, j, k, l, u, w} : Finset (Fin 10)).card = 6 := by
    have hun : ({i, j, k, l, u, w} : Finset (Fin 10)) = insert u (insert w {i, j, k, l}) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h | h | h | h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    rw [hun, Finset.card_insert_of_notMem (by simp [huw, hu_not]),
      Finset.card_insert_of_notMem hw_not, hcard4]
  have hor_uw : orient (a u) (a w) (crossingPt a X) = 0 := by
    rw [orient_cyclic]
    exact h0
  have hor_ij : orient (a i) (a j) (crossingPt a X) = 0 := hpt ▸ orient_crossPt_left
  have hor_kl : orient (a k) (a l) (crossingPt a X) = 0 :=
    hpt ▸ orient_crossPt_right hne_ij_kl
  exact hgen.2 i j k l u w hcard6
    (det3_homLine_eq_zero_of_concurrent (a i) (a j) (a k) (a l) (a u) (a w) (crossingPt a X)
      hor_ij hor_kl hor_uw)

/-- No remaining point lies on either crossing line. -/
theorem crossing_ref_ne_zero {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {i j k l : Fin 10} (hcard4 : ({i, j, k, l} : Finset (Fin 10)).card = 4)
    (hseg : SegCross (a i) (a j) (a k) (a l)) :
    ∀ u ∈ Finset.univ \ ({i, j, k, l} : Finset (Fin 10)),
      det2 (a j - a i) (a u - crossPt (a i) (a j) (a k) (a l)) ≠ 0 := by
  intro u hu
  have hu_not : u ∉ ({i, j, k, l} : Finset (Fin 10)) := (Finset.mem_sdiff.mp hu).2
  have hui : i ≠ u := fun h => hu_not (by simp [h])
  have huj : j ≠ u := fun h => hu_not (by simp [h])
  have hij : i ≠ j := by
    intro h; subst h
    have hle : ({i, i, k, l} : Finset (Fin 10)).card ≤ 3 := by
      have : ({i, i, k, l} : Finset (Fin 10)) = {i, k, l} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hsub : a u - crossPt (a i) (a j) (a k) (a l) =
      (a u - a i) - (orient (a k) (a l) (a i) / det2 (a j - a i) (a l - a k)) • (a j - a i) := by
    simp [crossPt]; abel
  rw [hsub, det2_sub_right, det2_smul_right, det2_self, mul_zero, sub_zero]
  exact hgen.1 i j u hij hui huj

/-- Oriented split `(A, B')` of the 6-bit word along directed crossing segment `p → q` cut by
directed segment `d' → c` (where `0 < orient (a p) (a q) (a c)`). -/
noncomputable def orientedCrossingSplit (a : Fin 10 → Pt) (p q d' c : Fin 10) :
    List Bool × List Bool := by
  classical
  let z := crossPt (a p) (a q) (a d') (a c)
  let S : Finset (Fin 10) := Finset.univ \ {p, q, d', c}
  let r := a q - a p
  let r' := a c - a d'
  let v : Fin 10 → Pt := fun u => a u - z
  let L := sortedByRay r v S
  let LA := L.filter (fun u => decide (0 < det2 (repRay r (v u)) r'))
  let LB := L.filter (fun u => decide (0 < det2 r' (repRay r (v u))))
  exact (LA.map (fun u => bitOf r (v u)), LB.map (fun u => bitOf r (v u)))

/-- Reversing the orientation of segment `p → q` to `q → p` (which swaps `c` and `d'`)
complements both halves `(A, B')` and preserves `crossingJump F`. -/
theorem orientedCrossingSplit_reverse {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {p q d' c : Fin 10} (hcard4 : ({p, q, d', c} : Finset (Fin 10)).card = 4)
    (hseg : SegCross (a p) (a q) (a d') (a c)) :
    let ab := orientedCrossingSplit a p q d' c
    orientedCrossingSplit a q p c d' = (flipWord ab.1, flipWord ab.2) ∧
    ab.1.length + ab.2.length = 6 := by
  classical
  have hcard4' : ({q, p, c, d'} : Finset (Fin 10)).card = 4 := by
    have : ({q, p, c, d'} : Finset (Fin 10)) = {p, q, d', c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
    rw [this, hcard4]
  have hS_eq : (Finset.univ \ ({q, p, c, d'} : Finset (Fin 10))) =
      Finset.univ \ ({p, q, d', c} : Finset (Fin 10)) := by
    congr 1; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
  have hne := det2_ne_zero_of_segCross hseg
  have hpt : crossPt (a q) (a p) (a c) (a d') = crossPt (a p) (a q) (a d') (a c) := by
    rw [crossPt_symm_left (by
      have : a d' - a c = -(a c - a d') := by abel
      rw [this, det2_neg_right]
      exact neg_ne_zero.mpr hne),
      crossPt_symm_right hne]
  set z := crossPt (a p) (a q) (a d') (a c)
  set S : Finset (Fin 10) := Finset.univ \ {p, q, d', c}
  set r := a q - a p
  set r' := a c - a d'
  set v : Fin 10 → Pt := fun u => a u - z
  have hr : ∀ u ∈ S, det2 r (v u) ≠ 0 := crossing_ref_ne_zero hgen hcard4 hseg
  have hXmem : ({{p, q}, {d', c}} : Finset (Finset (Fin 10))) ∈ properCrossings a := by
    rw [mem_properCrossings_iff]
    refine ⟨?_, p, q, d', c, hcard4, rfl, hseg⟩
    rw [Finset.card_pair]
    intro heq
    have hp : p ∈ ({d', c} : Finset (Fin 10)) := heq ▸ by simp
    have hsub : ({p, q, d', c} : Finset (Fin 10)) ⊆ {q, d', c} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hp ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · rcases hp with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hle := Finset.card_le_card hsub
    have hle3 : ({q, d', c} : Finset (Fin 10)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hXbi : (({{p, q}, {d', c}} : Finset (Finset (Fin 10))).biUnion id) = {p, q, d', c} := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e, rfl | rfl, hxe⟩
      · rcases Finset.mem_insert.mp hxe with rfl | hxq
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hxq))
      · rcases Finset.mem_insert.mp hxe with rfl | hxc
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hxc)))
    · rintro (h | h | h | h)
      · exact ⟨{p, q}, Or.inl rfl, by simp [h]⟩
      · exact ⟨{p, q}, Or.inl rfl, by simp [h]⟩
      · exact ⟨{d', c}, Or.inr rfl, by simp [h]⟩
      · exact ⟨{d', c}, Or.inr rfl, by simp [h]⟩
  have hsep : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → det2 (v u) (v w) ≠ 0 := by
    intro u hu w hw huw
    have hu' : u ∈ crossingRest {{p, q}, {d', c}} := by simp [crossingRest, hXbi, S] at hu ⊢; exact hu
    have hw' : w ∈ crossingRest {{p, q}, {d', c}} := by simp [crossingRest, hXbi, S] at hw ⊢; exact hw
    have hsep' := crossing_sep hgen hXmem u hu' w hw' huw
    rwa [crossingPt_eq hcard4 rfl hseg] at hsep'
  have hspec := sortedByRay_spec hr hsep
  have hneg_r : a p - a q = -r := by simp [r]
  have hneg_r' : a d' - a c = -r' := by simp [r']
  have hsort_neg : sortedByRay (-r) v S = sortedByRay r v S := sortedByRay_neg_ref hr hsep
  have hfilt1 :
      (sortedByRay r v S).filter (fun u => decide (0 < det2 (repRay (-r) (v u)) (-r'))) =
      (sortedByRay r v S).filter (fun u => decide (0 < det2 (repRay r (v u)) r')) := by
    refine List.filter_congr fun u hu => ?_
    have huS : u ∈ S := by
      have h1 : u ∈ (sortedByRay r v S).toFinset := List.mem_toFinset.mpr hu
      rwa [hspec.2.1] at h1
    rw [repRay_neg_ref (hr u huS), det2_neg_left, det2_neg_right, neg_neg]
  have hfilt2 :
      (sortedByRay r v S).filter (fun u => decide (0 < det2 (-r') (repRay (-r) (v u)))) =
      (sortedByRay r v S).filter (fun u => decide (0 < det2 r' (repRay r (v u)))) := by
    refine List.filter_congr fun u hu => ?_
    have huS : u ∈ S := by
      have h1 : u ∈ (sortedByRay r v S).toFinset := List.mem_toFinset.mpr hu
      rwa [hspec.2.1] at h1
    rw [repRay_neg_ref (hr u huS), det2_neg_left, det2_neg_right, neg_neg]
  constructor
  · dsimp only [orientedCrossingSplit]
    rw [hpt, hS_eq, hneg_r, hneg_r']
    change ((sortedByRay (-r) v S).filter (fun u => decide (0 < det2 (repRay (-r) (v u)) (-r'))) |>.map
        (fun u => bitOf (-r) (v u)),
      (sortedByRay (-r) v S).filter (fun u => decide (0 < det2 (-r') (repRay (-r) (v u)))) |>.map
        (fun u => bitOf (-r) (v u))) =
      (flipWord ((sortedByRay r v S).filter (fun u => decide (0 < det2 (repRay r (v u)) r')) |>.map
        (fun u => bitOf r (v u))),
      flipWord ((sortedByRay r v S).filter (fun u => decide (0 < det2 r' (repRay r (v u)))) |>.map
        (fun u => bitOf r (v u))))
    rw [hsort_neg, hfilt1, hfilt2]
    simp only [flipWord, List.map_map]
    refine Prod.ext ?_ ?_
    · refine List.map_congr_left fun u hu => ?_
      have huS : u ∈ S := by
        have h1 : u ∈ (sortedByRay r v S).toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hu).1
        rwa [hspec.2.1] at h1
      exact bitOf_neg_ref (hr u huS)
    · refine List.map_congr_left fun u hu => ?_
      have huS : u ∈ S := by
        have h1 : u ∈ (sortedByRay r v S).toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hu).1
        rwa [hspec.2.1] at h1
      exact bitOf_neg_ref (hr u huS)
  · -- Total length = 6 (since every `u ∈ S` satisfies `det2 r' (v u) ≠ 0`).
    have hr' : ∀ u ∈ S, det2 r' (v u) ≠ 0 := by
      intro u hu
      have hseg' := segCross_symm hseg
      have hcard4_dc : ({d', c, p, q} : Finset (Fin 10)).card = 4 := by
        have : ({d', c, p, q} : Finset (Fin 10)) = {p, q, d', c} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rintro (h | h | h | h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        rw [this, hcard4]
      have hu' : u ∈ Finset.univ \ ({d', c, p, q} : Finset (Fin 10)) := by
        have : ({d', c, p, q} : Finset (Fin 10)) = {p, q, d', c} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
          · rintro (h | h | h | h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
        rwa [this]
      have h := crossing_ref_ne_zero hgen hcard4_dc hseg' u hu'
      rwa [crossPt_symm hne] at h
    have hcardS : S.card = 6 := by
      simp [S, Finset.card_sdiff, hcard4]
    -- Count by `sortedByRay r v S` length.
    dsimp only [orientedCrossingSplit]
    rw [List.length_map, List.length_map]
    change ((sortedByRay r v S).filter (fun u => decide (0 < det2 (repRay r (v u)) r'))).length +
      ((sortedByRay r v S).filter (fun u => decide (0 < det2 r' (repRay r (v u))))).length = 6
    have hlenL : (sortedByRay r v S).length = 6 := by
      rw [sortedByRay_length hr hsep, hcardS]
    have hfilt_add : ∀ (l : List (Fin 10)) (f : Fin 10 → Bool),
        (l.filter f).length + (l.filter (fun x => !f x)).length = l.length := by
      intro l f
      induction l with
      | nil => simp
      | cons x t ih =>
        cases hx : f x <;> simp [hx] <;> omega
    have hsplit_len :
        ((sortedByRay r v S).filter (fun u => decide (0 < det2 (repRay r (v u)) r'))).length +
        ((sortedByRay r v S).filter (fun u => decide (0 < det2 r' (repRay r (v u))))).length =
        (sortedByRay r v S).length := by
      have hcomp : (sortedByRay r v S).filter (fun u => decide (0 < det2 r' (repRay r (v u)))) =
          (sortedByRay r v S).filter (fun u => !decide (0 < det2 (repRay r (v u)) r')) := by
        refine List.filter_congr fun u hu => ?_
        have huS : u ∈ S := by
          have h1 : u ∈ (sortedByRay r v S).toFinset := List.mem_toFinset.mpr hu
          rwa [hspec.2.1] at h1
        have hne_rep : det2 r' (repRay r (v u)) ≠ 0 := by
          intro h0
          apply hr' u huS
          rw [repRay_eq_sign_smul r (v u), det2_smul_right, h0, mul_zero]
        by_cases hpos : 0 < det2 r' (repRay r (v u))
        · have hn : ¬ (0 < det2 (repRay r (v u)) r') := by rw [det2_antisymm]; linarith
          simp [hpos, hn]
        · have hp : 0 < det2 (repRay r (v u)) r' := by
            have hlt : det2 r' (repRay r (v u)) < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne_rep
            rw [det2_antisymm]; linarith
          simp [hpos, hp]
      rw [hcomp]
      exact hfilt_add _ _
    omega

theorem crossingJump_flip {F : List Bool → ℤ}
    (hF : ∀ s : List Bool, s.length = 8 → F (flipWord s) = -F s)
    {a b : List Bool} (hab : a.length + b.length = 6) :
    crossingJump F (flipWord a) (flipWord b) = crossingJump F a b := by
  simp only [crossingJump]
  have h1 : flipWord a ++ [false, true] ++ flipWord b = flipWord (a ++ [true, false] ++ b) := by
    simp [flipWord, List.append_assoc]
  have h2 : flipWord a ++ [true, false] ++ flipWord b = flipWord (a ++ [false, true] ++ b) := by
    simp [flipWord, List.append_assoc]
  rw [h1, h2, hF _ (by simp; omega), hF _ (by simp; omega)]
  ring

/-- **Dual crossing segment relation**: If `0 < orient (a p) (a q) (a c)` for a proper crossing
`{{p, q}, {d', c}}`, then `0 < orient (a d') (a c) (a p)` and the split on `d' → c` cut by `q → p`
is `(B', flipWord A)`. -/
theorem orientedCrossingSplit_dual {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {p q d' c : Fin 10} (hcard4 : ({p, q, d', c} : Finset (Fin 10)).card = 4)
    (hseg : SegCross (a p) (a q) (a d') (a c))
    (hor : 0 < orient (a p) (a q) (a c)) :
    0 < orient (a d') (a c) (a p) ∧
    orientedCrossingSplit a d' c q p =
      ((orientedCrossingSplit a p q d' c).2, flipWord (orientedCrossingSplit a p q d' c).1) := by
  classical
  have hor_d' : orient (a p) (a q) (a d') < 0 := by
    have hmul := hseg.1
    nlinarith
  have hrr' : 0 < det2 (a q - a p) (a c - a d') := by
    have hid : det2 (a q - a p) (a c - a d') = orient (a p) (a q) (a c) - orient (a p) (a q) (a d') := by
      simp [orient, det2]; ring
    linarith
  have hne := det2_ne_zero_of_segCross hseg
  -- Prove `0 < orient (a d') (a c) (a p)`:
  have hor_p : 0 < orient (a d') (a c) (a p) := by
    have hdiff : orient (a d') (a c) (a p) - orient (a d') (a c) (a q) = det2 (a q - a p) (a c - a d') := by
      rw [← orient_sub_orient]
    have hmul : orient (a d') (a c) (a p) * orient (a d') (a c) (a q) < 0 := hseg.2
    nlinarith [sq_nonneg (orient (a d') (a c) (a p))]
  refine ⟨hor_p, ?_⟩
  set z := crossPt (a p) (a q) (a d') (a c)
  set S : Finset (Fin 10) := Finset.univ \ {p, q, d', c}
  set r := a q - a p
  set r' := a c - a d'
  set v : Fin 10 → Pt := fun u => a u - z
  have hS_eq : (Finset.univ \ ({d', c, q, p} : Finset (Fin 10))) = S := by
    congr 1; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hpt : crossPt (a d') (a c) (a q) (a p) = z := by
    rw [crossPt_symm_right (by
      rw [det2_antisymm]
      exact neg_ne_zero.mpr hne), crossPt_symm hne]
  have hr : ∀ u ∈ S, det2 r (v u) ≠ 0 := crossing_ref_ne_zero hgen hcard4 hseg
  have hcard4_dc : ({d', c, p, q} : Finset (Fin 10)).card = 4 := by
    have : ({d', c, p, q} : Finset (Fin 10)) = {p, q, d', c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    rw [this, hcard4]
  have hr' : ∀ u ∈ S, det2 r' (v u) ≠ 0 := by
    intro u hu
    have hu' : u ∈ Finset.univ \ ({d', c, p, q} : Finset (Fin 10)) := by
      have : ({d', c, p, q} : Finset (Fin 10)) = {p, q, d', c} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      rwa [this]
    have h := crossing_ref_ne_zero hgen hcard4_dc (segCross_symm hseg) u hu'
    rwa [crossPt_symm hne] at h
  have hXmem : ({{p, q}, {d', c}} : Finset (Finset (Fin 10))) ∈ properCrossings a := by
    rw [mem_properCrossings_iff]
    refine ⟨?_, p, q, d', c, hcard4, rfl, hseg⟩
    rw [Finset.card_pair]
    intro heq
    have hp : p ∈ ({d', c} : Finset (Fin 10)) := heq ▸ by simp
    have hsub : ({p, q, d', c} : Finset (Fin 10)) ⊆ {q, d', c} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hp ⊢
      rcases hx with rfl | rfl | rfl | rfl
      · rcases hp with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have hle := Finset.card_le_card hsub
    have hle3 : ({q, d', c} : Finset (Fin 10)).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hXbi : (({{p, q}, {d', c}} : Finset (Finset (Fin 10))).biUnion id) = {p, q, d', c} := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e, rfl | rfl, hxe⟩
      · rcases Finset.mem_insert.mp hxe with rfl | hxq
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hxq))
      · rcases Finset.mem_insert.mp hxe with rfl | hxc
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hxc)))
    · rintro (h | h | h | h)
      · exact ⟨{p, q}, Or.inl rfl, by simp [h]⟩
      · exact ⟨{p, q}, Or.inl rfl, by simp [h]⟩
      · exact ⟨{d', c}, Or.inr rfl, by simp [h]⟩
      · exact ⟨{d', c}, Or.inr rfl, by simp [h]⟩
  have hsep : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → det2 (v u) (v w) ≠ 0 := by
    intro u hu w hw huw
    have hu' : u ∈ crossingRest {{p, q}, {d', c}} := by simp [crossingRest, hXbi, S] at hu ⊢; exact hu
    have hw' : w ∈ crossingRest {{p, q}, {d', c}} := by simp [crossingRest, hXbi, S] at hw ⊢; exact hw
    have hsep' := crossing_sep hgen hXmem u hu' w hw' huw
    rwa [crossingPt_eq hcard4 rfl hseg] at hsep'
  have hspec := sortedByRay_spec hr hsep
  rcases sortedByRay_rotate hrr' hr hr' hsep with ⟨_, hL', hLA, hLB⟩
  set L := sortedByRay r v S
  set LA := L.filter (fun u => decide (0 < det2 (repRay r (v u)) r'))
  set LB := L.filter (fun u => decide (0 < det2 r' (repRay r (v u))))
  -- On `sortedByRay r' v S = LB ++ LA`, filtering against `a p - a q = -r` yields `LB` and `LA`!
  have hfilt1 : (LB ++ LA).filter (fun u => decide (0 < det2 (repRay r' (v u)) (-r))) = LB := by
    rw [List.filter_append]
    have h1 : LB.filter (fun u => decide (0 < det2 (repRay r' (v u)) (-r))) = LB :=
      List.filter_eq_self.mpr fun u hu => by
        have huS : u ∈ S := by
          have h1 : u ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hu).1
          rwa [hspec.2.1] at h1
        rw [(hLB u hu).2, det2_neg_right, det2_antisymm]
        simp [det2_repRay_pos (hr u huS)]
    have h2 : LA.filter (fun u => decide (0 < det2 (repRay r' (v u)) (-r))) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu => by
        have huS : u ∈ S := by
          have h1 : u ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hu).1
          rwa [hspec.2.1] at h1
        rw [(hLA u hu).2, det2_neg_left, det2_neg_right, neg_neg, det2_antisymm]
        simp only [decide_eq_true_eq, not_lt]
        linarith [det2_repRay_pos (hr u huS)]
    rw [h1, h2, List.append_nil]
  have hfilt2 : (LB ++ LA).filter (fun u => decide (0 < det2 (-r) (repRay r' (v u)))) = LA := by
    rw [List.filter_append]
    have h1 : LB.filter (fun u => decide (0 < det2 (-r) (repRay r' (v u)))) = [] :=
      List.filter_eq_nil_iff.mpr fun u hu => by
        have huS : u ∈ S := by
          have h1 : u ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hu).1
          rwa [hspec.2.1] at h1
        rw [(hLB u hu).2, det2_neg_left]
        simp only [decide_eq_true_eq, not_lt]
        linarith [det2_repRay_pos (hr u huS)]
    have h2 : LA.filter (fun u => decide (0 < det2 (-r) (repRay r' (v u)))) = LA :=
      List.filter_eq_self.mpr fun u hu => by
        have huS : u ∈ S := by
          have h1 : u ∈ L.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hu).1
          rwa [hspec.2.1] at h1
        rw [(hLA u hu).2, det2_neg_left, det2_neg_right, neg_neg]
        simp [det2_repRay_pos (hr u huS)]
    rw [h1, h2, List.nil_append]
  have hneg_r : a p - a q = -r := by simp [r]
  simp only [orientedCrossingSplit, hpt, hS_eq, hneg_r]
  change ((sortedByRay r' v S).filter (fun u => decide (0 < det2 (repRay r' (v u)) (-r))) |>.map
        (fun u => bitOf r' (v u)),
      (sortedByRay r' v S).filter (fun u => decide (0 < det2 (-r) (repRay r' (v u)))) |>.map
        (fun u => bitOf r' (v u))) =
      (LB.map (fun u => bitOf r (v u)), flipWord (LA.map (fun u => bitOf r (v u))))
  rw [hL', hfilt1, hfilt2]
  refine Prod.ext ?_ ?_
  · exact List.map_congr_left fun u hu => (hLB u hu).1
  · simp only [flipWord, List.map_map]
    exact List.map_congr_left fun u hu => (hLA u hu).1

/-- Canonical oriented representation `(p, q, d', c)` of a proper crossing `X` with
`0 < orient (a p) (a q) (a c)`. -/
theorem exists_oriented_crossing {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {X : Finset (Finset (Fin 10))} (hX : X ∈ properCrossings a) :
    ∃ p q d' c : Fin 10, ({p, q, d', c} : Finset (Fin 10)).card = 4 ∧
      X = {{p, q}, {d', c}} ∧ SegCross (a p) (a q) (a d') (a c) ∧
      0 < orient (a p) (a q) (a c) := by
  rcases mem_properCrossings_iff.mp hX with ⟨_, i, j, k, l, hcard4, hXeq, hseg⟩
  have hij : i ≠ j := by
    intro h; subst h
    have hle : ({i, i, k, l} : Finset (Fin 10)).card ≤ 3 := by
      have : ({i, i, k, l} : Finset (Fin 10)) = {i, k, l} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hik : i ≠ k := by
    intro h; subst h
    have hle : ({i, j, i, l} : Finset (Fin 10)).card ≤ 3 := by
      have : ({i, j, i, l} : Finset (Fin 10)) = {i, j, l} := by
        ext x; simp [or_comm, or_left_comm]
      rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hjk : j ≠ k := by
    intro h; subst h
    have hle : ({i, j, j, l} : Finset (Fin 10)).card ≤ 3 := by
      have : ({i, j, j, l} : Finset (Fin 10)) = {i, j, l} := by ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hor_ne : orient (a i) (a j) (a k) ≠ 0 := hgen.1 i j k hij hik hjk
  rcases lt_or_gt_of_ne hor_ne with hlt | hgt
  · have hor_l : 0 < orient (a i) (a j) (a l) := by nlinarith [hseg.1]
    exact ⟨i, j, k, l, hcard4, hXeq, hseg, hor_l⟩
  · have hcard4' : ({i, j, l, k} : Finset (Fin 10)).card = 4 := by
      have : ({i, j, l, k} : Finset (Fin 10)) = {i, j, k, l} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
        · rintro (h | h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
      rw [this, hcard4]
    exact ⟨i, j, l, k, hcard4', by rw [hXeq, Finset.pair_comm k l], segCross_symm_right hseg, hgt⟩

/-- Canonical `(A, B')` split for a proper crossing `X ∈ properCrossings a`. -/
noncomputable def crossingSplit (a : Fin 10 → Pt) (hgen : IsGeneric a)
    (X : Finset (Finset (Fin 10))) : List Bool × List Bool := by
  classical
  exact if hX : X ∈ properCrossings a then
    let ex := exists_oriented_crossing hgen hX
    let p := Classical.choose ex
    let q := Classical.choose (Classical.choose_spec ex)
    let d' := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
    let c := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))
    orientedCrossingSplit a p q d' c
  else ([], [])

theorem crossingSplit_length {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {X : Finset (Finset (Fin 10))} (hX : X ∈ properCrossings a) :
    (crossingSplit a hgen X).1.length + (crossingSplit a hgen X).2.length = 6 := by
  classical
  simp only [crossingSplit, hX, ↓reduceDIte]
  set ex := exists_oriented_crossing hgen hX
  set p := Classical.choose ex
  set q := Classical.choose (Classical.choose_spec ex)
  set d' := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
  set c := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))
  exact (orientedCrossingSplit_reverse hgen hspec.1 hspec.2.2.1).2

theorem triPartCount_crossing_eq_birch {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {X : Finset (Finset (Fin 10))} (hX : X ∈ properCrossings a) :
    triPartCount (fun i => a i - crossingPt a X) (Finset.univ \ X.biUnion id) =
      birch ((crossingSplit a hgen X).1 ++ (crossingSplit a hgen X).2) := by
  classical
  simp only [crossingSplit, hX, ↓reduceDIte]
  set ex := exists_oriented_crossing hgen hX
  set p := Classical.choose ex
  set q := Classical.choose (Classical.choose_spec ex)
  set d' := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
  set c := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))
  rcases hspec with ⟨hcard4, hXeq, hseg, hor⟩
  have hpt : crossingPt a X = crossPt (a p) (a q) (a d') (a c) := crossingPt_eq hcard4 hXeq hseg
  have hXbi : X.biUnion id = {p, q, d', c} := by
    rw [hXeq]; ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨e, rfl | rfl, hxe⟩
      · rcases Finset.mem_insert.mp hxe with rfl | hxq
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hxq))
      · rcases Finset.mem_insert.mp hxe with rfl | hxc
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hxc)))
    · rintro (h | h | h | h)
      · exact ⟨{p, q}, Or.inl rfl, by simp [h]⟩
      · exact ⟨{p, q}, Or.inl rfl, by simp [h]⟩
      · exact ⟨{d', c}, Or.inr rfl, by simp [h]⟩
      · exact ⟨{d', c}, Or.inr rfl, by simp [h]⟩
  set S : Finset (Fin 10) := Finset.univ \ {p, q, d', c}
  set z := crossPt (a p) (a q) (a d') (a c)
  set r := a q - a p
  set r' := a c - a d'
  set v : Fin 10 → Pt := fun u => a u - z
  have hr : ∀ u ∈ S, det2 r (v u) ≠ 0 := crossing_ref_ne_zero hgen hcard4 hseg
  have hne := det2_ne_zero_of_segCross hseg
  have hcard4_dc : ({d', c, p, q} : Finset (Fin 10)).card = 4 := by
    have : ({d', c, p, q} : Finset (Fin 10)) = {p, q, d', c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    rw [this, hcard4]
  have hr' : ∀ u ∈ S, det2 r' (v u) ≠ 0 := by
    intro u hu
    have hu' : u ∈ Finset.univ \ ({d', c, p, q} : Finset (Fin 10)) := by
      have : ({d', c, p, q} : Finset (Fin 10)) = {p, q, d', c} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rintro (h | h | h | h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      rwa [this]
    have h := crossing_ref_ne_zero hgen hcard4_dc (segCross_symm hseg) u hu'
    rwa [crossPt_symm hne] at h
  have hsep : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → det2 (v u) (v w) ≠ 0 := by
    intro u hu w hw huw
    have hu' : u ∈ crossingRest X := by simp [crossingRest, hXbi, S] at hu ⊢; exact hu
    have hw' : w ∈ crossingRest X := by simp [crossingRest, hXbi, S] at hw ⊢; exact hw
    have hsep' := crossing_sep hgen hX u hu' w hw' huw
    rwa [hpt] at hsep'
  have hrr' : 0 < det2 r r' := by
    have hor_d' : orient (a p) (a q) (a d') < 0 := by nlinarith [hseg.1]
    have hid : det2 r r' = orient (a p) (a q) (a c) - orient (a p) (a q) (a d') := by
      simp [r, r', orient, det2]; ring
    linarith
  have hrot := angularWord_rotate hrr' hr hr' hsep
  have hword_eq : (orientedCrossingSplit a p q d' c).1 ++ (orientedCrossingSplit a p q d' c).2 =
      angularWord r v S := hrot.1.symm
  have hcard4' : ({p, q, d', c} : Finset (Fin 10)).card = 4 := hcard4
  rw [hword_eq, hpt, hXbi]
  apply triPartCount_eq_birch r v S hr hsep
  simp [S, Finset.card_sdiff, hcard4']

/-! ### Unordered edge jump at a crossing and moving-viewpoint telescoping -/

/-- The potential jump across crossing `X` when traversing edge `e ∈ X` (well-defined
independently of the direction along `e`, provided `F (flipWord s) = -F s` on 8-bit words). -/
noncomputable def crossingEdgeJump (F : List Bool → ℤ) (a : Fin 10 → Pt)
    (X : Finset (Finset (Fin 10))) (e : Finset (Fin 10)) : ℤ := by
  classical
  exact if h : ∃ p q d' c : Fin 10, ({p, q, d', c} : Finset (Fin 10)).card = 4 ∧
      e = {p, q} ∧ X = {{p, q}, {d', c}} ∧ SegCross (a p) (a q) (a d') (a c) ∧
      0 < orient (a p) (a q) (a c) then
    let p := Classical.choose h
    let q := Classical.choose (Classical.choose_spec h)
    let d' := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    let c := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
    let ab := orientedCrossingSplit a p q d' c
    crossingJump F ab.1 ab.2
  else 0

/-- Evaluation of `crossingEdgeJump` from any oriented representation `(p, q, d', c)` with
`e = {p, q}` and `0 < orient (a p) (a q) (a c)`. -/
theorem crossingEdgeJump_eq {F : List Bool → ℤ}
    (hF : ∀ s : List Bool, s.length = 8 → F (flipWord s) = -F s)
    {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {X : Finset (Finset (Fin 10))} {e : Finset (Fin 10)}
    {p q d' c : Fin 10} (hcard4 : ({p, q, d', c} : Finset (Fin 10)).card = 4)
    (he : e = {p, q}) (hX : X = {{p, q}, {d', c}})
    (hseg : SegCross (a p) (a q) (a d') (a c)) (hor : 0 < orient (a p) (a q) (a c)) :
    crossingEdgeJump F a X e =
      crossingJump F (orientedCrossingSplit a p q d' c).1 (orientedCrossingSplit a p q d' c).2 := by
  have hex : ∃ p1 q1 d1 c1 : Fin 10, ({p1, q1, d1, c1} : Finset (Fin 10)).card = 4 ∧
      e = {p1, q1} ∧ X = {{p1, q1}, {d1, c1}} ∧ SegCross (a p1) (a q1) (a d1) (a c1) ∧
      0 < orient (a p1) (a q1) (a c1) := ⟨p, q, d', c, hcard4, he, hX, hseg, hor⟩
  simp only [crossingEdgeJump, hex, ↓reduceDIte]
  set p1 := Classical.choose hex
  set q1 := Classical.choose (Classical.choose_spec hex)
  set d1 := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
  set c1 := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
  have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex)))
  rcases hsp with ⟨hcard4_1, he1, hX1, hseg1, hor1⟩
  have hcard4_1' : ({p1, q1, d1, c1} : Finset (Fin 10)).card = 4 := hcard4_1
  have he1' : e = {p1, q1} := he1
  have hX1' : X = {{p1, q1}, {d1, c1}} := hX1
  have hor1' : 0 < orient (a p1) (a q1) (a c1) := hor1
  have hpq_eq : ({p1, q1} : Finset (Fin 10)) = {p, q} := he1'.symm.trans he
  have hp1_mem : p1 ∈ ({p, q} : Finset (Fin 10)) := hpq_eq ▸ by simp
  have hq1_mem : q1 ∈ ({p, q} : Finset (Fin 10)) := hpq_eq ▸ by simp
  have hp1q1_ne : p1 ≠ q1 := by
    intro h
    have hle : ({p1, q1, d1, c1} : Finset (Fin 10)).card ≤ 3 := by
      have : ({p1, q1, d1, c1} : Finset (Fin 10)) = {q1, d1, c1} := by rw [h]; ext x; simp
      rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    omega
  have hdc_eq : ({d1, c1} : Finset (Fin 10)) = {d', c} := by
    have hXeq' : ({{p, q}, {d1, c1}} : Finset (Finset (Fin 10))) = {{p, q}, {d', c}} :=
      calc ({{p, q}, {d1, c1}} : Finset (Finset (Fin 10)))
          = {{p1, q1}, {d1, c1}} := by rw [hpq_eq]
        _ = X := hX1'.symm
        _ = {{p, q}, {d', c}} := hX
    have hne_pq_dc1 : ({p, q} : Finset (Fin 10)) ≠ {d1, c1} := by
      intro h
      have hp_in : p1 ∈ ({d1, c1} : Finset (Fin 10)) := by rw [← h, ← hpq_eq]; simp
      have hsub : ({p1, q1, d1, c1} : Finset (Fin 10)) ⊆ {q1, d1, c1} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hp_in ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · rcases hp_in with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr h2)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hle := Finset.card_le_card hsub
      have hle3 : ({q1, d1, c1} : Finset (Fin 10)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
      omega
    have her := congrArg (fun Y => Y.erase ({p, q} : Finset (Fin 10))) hXeq'
    have h1 : ({d1, c1} : Finset (Fin 10)) ∈ (({{p, q}, {d', c}} : Finset (Finset (Fin 10))).erase {p, q}) := by
      rw [← her]; exact Finset.mem_erase.mpr ⟨hne_pq_dc1.symm, by simp⟩
    have h2 := Finset.mem_erase.mp h1
    rcases Finset.mem_insert.mp h2.2 with hcontra | hsing
    · exact (h2.1 hcontra).elim
    · exact Finset.mem_singleton.mp hsing
  have hd1c1_ne : d1 ≠ c1 := by
    intro h
    have hle : ({p1, q1, d1, c1} : Finset (Fin 10)).card ≤ 3 := by
      have hsub : ({p1, q1, d1, c1} : Finset (Fin 10)) ⊆ {p1, q1, c1} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inr rfl)
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
    omega
  have hor_d' : orient (a p) (a q) (a d') < 0 := by nlinarith [hseg.1]
  have hd1_mem : d1 ∈ ({d', c} : Finset (Fin 10)) := hdc_eq ▸ by simp
  have hc1_mem : c1 ∈ ({d', c} : Finset (Fin 10)) := hdc_eq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem hq1_mem hd1_mem hc1_mem
  change crossingJump F (orientedCrossingSplit a p1 q1 d1 c1).1 (orientedCrossingSplit a p1 q1 d1 c1).2 = _
  rcases hp1_mem with hp1 | hp1 <;> rcases hq1_mem with hq1 | hq1
  · exact (hp1q1_ne (hp1.trans hq1.symm)).elim
  · rcases hd1_mem with hd1 | hd1 <;> rcases hc1_mem with hc1 | hc1
    · exact (hd1c1_ne (hd1.trans hc1.symm)).elim
    · rw [hp1, hq1, hd1, hc1]
    · rw [hp1, hq1, hc1] at hor1'; linarith
    · exact (hd1c1_ne (hd1.trans hc1.symm)).elim
  · rcases hd1_mem with hd1 | hd1 <;> rcases hc1_mem with hc1 | hc1
    · exact (hd1c1_ne (hd1.trans hc1.symm)).elim
    · rw [hp1, hq1, hc1, orient_swap_12] at hor1'; linarith
    · rw [hp1, hq1, hd1, hc1]
      rcases orientedCrossingSplit_reverse hgen hcard4 hseg with ⟨hrev, hlen⟩
      rw [hrev]
      exact crossingJump_flip hF hlen
    · exact (hd1c1_ne (hd1.trans hc1.symm)).elim
  · exact (hp1q1_ne (hp1.trans hq1.symm)).elim

/-- The sum of the two edge jumps at a crossing `X` equals `crossingGain F A_X B_X`. -/
theorem sum_crossingEdgeJump_eq_crossingGain {F : List Bool → ℤ}
    (hF : ∀ s : List Bool, s.length = 8 → F (flipWord s) = -F s)
    {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {X : Finset (Finset (Fin 10))} (hX : X ∈ properCrossings a) :
    ∑ e ∈ X, crossingEdgeJump F a X e =
      crossingGain F (crossingSplit a hgen X).1 (crossingSplit a hgen X).2 := by
  classical
  simp only [crossingSplit, hX, ↓reduceDIte]
  set ex := exists_oriented_crossing hgen hX
  set p := Classical.choose ex
  set q := Classical.choose (Classical.choose_spec ex)
  set d' := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
  set c := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex)))
  rcases hspec with ⟨hcard4, hXeq, hseg, hor⟩
  have hXeq' : X = {{p, q}, {d', c}} := hXeq
  have hne_edges : ({p, q} : Finset (Fin 10)) ≠ {d', c} := by
    have h2 : X.card = 2 := (mem_properCrossings_iff.mp hX).1
    intro h
    rw [hXeq', h, Finset.pair_eq_singleton] at h2
    simp at h2
  conv_lhs => rw [hXeq']
  rw [Finset.sum_pair hne_edges]
  have hj1 := crossingEdgeJump_eq hF hgen hcard4 rfl rfl hseg hor
  rcases orientedCrossingSplit_dual hgen hcard4 hseg hor with ⟨hor_p, hdual⟩
  have hcard4_dc : ({d', c, q, p} : Finset (Fin 10)).card = 4 := by
    have : ({d', c, q, p} : Finset (Fin 10)) = {p, q, d', c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · rintro (h | h | h | h)
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
    rw [this, hcard4]
  have hseg_dc : SegCross (a d') (a c) (a q) (a p) :=
    segCross_symm_right (segCross_symm hseg)
  have hXeq_dc : ({{p, q}, {d', c}} : Finset (Finset (Fin 10))) = {{d', c}, {q, p}} := by
    rw [Finset.pair_comm, Finset.pair_comm q p]
  have hj2 := crossingEdgeJump_eq hF hgen hcard4_dc rfl hXeq_dc hseg_dc hor_p
  rw [hj1, hj2, hdual, crossingGain]

/-! ### Moving viewpoint along a directed segment `p → q` -/

/-- Viewpoint moving linearly along the segment from `a p` to `a q`:
`segPt a p q t = (1 - t) • a p + t • a q`. -/
def segPt (a : Fin 10 → Pt) (p q : Fin 10) (t : ℝ) : Pt :=
  (1 - t) • a p + t • a q

/-- Pair determinant `f_{ij}(t) = det2 (repRay (a q - a p) (a i - segPt t)) (repRay ... (a j - segPt t))`. -/
noncomputable def segPairDet (a : Fin 10 → Pt) (p q i j : Fin 10) (t : ℝ) : ℝ :=
  det2 (repRay (a q - a p) (a i - segPt a p q t)) (repRay (a q - a p) (a j - segPt a p q t))

theorem det2_segPt_const (a : Fin 10 → Pt) (p q i : Fin 10) (t : ℝ) :
    det2 (a q - a p) (a i - segPt a p q t) = orient (a p) (a q) (a i) := by
  simp [segPt, orient, det2]; ring

theorem bitOf_segPt_const (a : Fin 10 → Pt) (p q i : Fin 10) (t : ℝ) :
    bitOf (a q - a p) (a i - segPt a p q t) = bitOf (a q - a p) (a i - a p) := by
  simp [bitOf, det2_segPt_const, orient]

theorem segPairDet_affine (a : Fin 10 → Pt) (p q i j : Fin 10) (t : ℝ) :
    segPairDet a p q i j t =
      (1 - t) * segPairDet a p q i j 0 + t * segPairDet a p q i j 1 := by
  have hrep : ∀ k u, repRay (a q - a p) (a k - segPt a p q u) =
      (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - segPt a p q u) := by
    intro k u
    simp only [repRay, det2_segPt_const]
    split_ifs <;> simp
  simp only [segPairDet, hrep, det2_smul_left, det2_smul_right]
  have hdet_lin :
      det2 (a i - segPt a p q t) (a j - segPt a p q t) =
        (1 - t) * det2 (a i - segPt a p q 0) (a j - segPt a p q 0) +
        t * det2 (a i - segPt a p q 1) (a j - segPt a p q 1) := by
    simp [segPt, det2]; ring
  rw [hdet_lin]
  ring

theorem segPairDet_slope (a : Fin 10 → Pt) (p q i j : Fin 10) :
    segPairDet a p q i j 1 - segPairDet a p q i j 0 =
      (if 0 < orient (a p) (a q) (a i) then (1 : ℝ) else -1) *
      (if 0 < orient (a p) (a q) (a j) then (1 : ℝ) else -1) *
      (orient (a p) (a q) (a i) - orient (a p) (a q) (a j)) := by
  have hrep : ∀ k u, repRay (a q - a p) (a k - segPt a p q u) =
      (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - segPt a p q u) := by
    intro k u
    simp only [repRay, det2_segPt_const]
    split_ifs <;> simp
  simp only [segPairDet, hrep, det2_smul_left, det2_smul_right]
  have hid :
      det2 (a i - segPt a p q 1) (a j - segPt a p q 1) -
      det2 (a i - segPt a p q 0) (a j - segPt a p q 0) =
      orient (a p) (a q) (a i) - orient (a p) (a q) (a j) := by
    simp [segPt, orient, det2]; ring
  rw [← hid]
  ring

/-- An affine function with no root in `[t1, t2]` maintains its strict sign between `t1` and `t2`. -/
private theorem affine_same_sign_of_no_root {f : ℝ → ℝ}
    (haff : ∀ t, f t = (1 - t) * f 0 + t * f 1)
    {t1 t2 : ℝ} (hle : t1 ≤ t2)
    (hno : ∀ t, t1 ≤ t → t ≤ t2 → f t ≠ 0) :
    0 < f t1 ↔ 0 < f t2 := by
  have h1 : f t1 ≠ 0 := hno t1 le_rfl hle
  have h2 : f t2 ≠ 0 := hno t2 hle le_rfl
  have hdiff : ∀ t, f t = f t1 + (t - t1) * (f 1 - f 0) := by
    intro t; rw [haff t, haff t1]; ring
  constructor
  · intro hp1
    by_contra hnp2
    have hn2 : f t2 < 0 := lt_of_le_of_ne (not_lt.mp hnp2) h2
    have hlt : t1 < t2 := lt_of_le_of_ne hle (fun heq => by rw [heq] at hp1; linarith)
    have hslope : f 1 - f 0 < 0 := by
      have := hdiff t2
      nlinarith
    set t0 := t1 - f t1 / (f 1 - f 0)
    have ht0_ge : t1 ≤ t0 := by
      have : f t1 / (f 1 - f 0) < 0 := div_neg_of_pos_of_neg hp1 hslope
      linarith
    have ht0_le : t0 ≤ t2 := by
      have h12 : f t2 - f t1 = (t2 - t1) * (f 1 - f 0) := by linarith [hdiff t2]
      have hdiv : -f t1 / (f 1 - f 0) < t2 - t1 := by
        rw [div_lt_iff_of_neg hslope]
        linarith
      linarith [show t0 - t1 = -f t1 / (f 1 - f 0) by simp only [t0]; ring]
    apply hno t0 ht0_ge ht0_le
    rw [hdiff t0]
    simp only [t0]
    field_simp [ne_of_lt hslope]
    ring
  · intro hp2
    by_contra hnp1
    have hn1 : f t1 < 0 := lt_of_le_of_ne (not_lt.mp hnp1) h1
    have hlt : t1 < t2 := lt_of_le_of_ne hle (fun heq => by rw [heq] at hn1; linarith)
    have hslope : 0 < f 1 - f 0 := by
      have := hdiff t2
      nlinarith
    set t0 := t1 - f t1 / (f 1 - f 0)
    have ht0_ge : t1 ≤ t0 := by
      have : f t1 / (f 1 - f 0) < 0 := div_neg_of_neg_of_pos hn1 hslope
      linarith
    have ht0_le : t0 ≤ t2 := by
      have h12 : f t2 - f t1 = (t2 - t1) * (f 1 - f 0) := by linarith [hdiff t2]
      have hdiv : -f t1 / (f 1 - f 0) < t2 - t1 := by
        rw [div_lt_iff₀ hslope]
        linarith
      linarith [show t0 - t1 = -f t1 / (f 1 - f 0) by simp only [t0]; ring]
    apply hno t0 ht0_ge ht0_le
    rw [hdiff t0]
    simp only [t0]
    field_simp [ne_of_gt hslope]
    ring

/-- At any time `t ∈ (0, 1)` along a segment `p → q` of a generic 10-point configuration,
at most ONE unordered pair `{i, j} ⊆ S` has `segPairDet a p q i j t = 0`. -/
theorem segPairDet_unique_pair {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {p q : Fin 10} (hpq : p ≠ q) {t : ℝ}
    {i1 j1 i2 j2 : Fin 10}
    (hi1 : i1 ∈ (Finset.univ.erase p).erase q) (hj1 : j1 ∈ (Finset.univ.erase p).erase q)
    (hi2 : i2 ∈ (Finset.univ.erase p).erase q) (hj2 : j2 ∈ (Finset.univ.erase p).erase q)
    (hne1 : i1 ≠ j1) (hne2 : i2 ≠ j2)
    (h01 : segPairDet a p q i1 j1 t = 0) (h02 : segPairDet a p q i2 j2 t = 0) :
    ({i1, j1} : Finset (Fin 10)) = {i2, j2} := by
  have hor_of_det0 : ∀ u w, segPairDet a p q u w t = 0 → orient (a u) (a w) (segPt a p q t) = 0 := by
    intro u w h0
    have hrep : ∀ k, repRay (a q - a p) (a k - segPt a p q t) =
        (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - segPt a p q t) := by
      intro k; simp only [repRay, det2_segPt_const]; split_ifs <;> simp
    rw [segPairDet, hrep u, hrep w, det2_smul_left, det2_smul_right] at h0
    have hs1 : (if 0 < orient (a p) (a q) (a u) then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have hs2 : (if 0 < orient (a p) (a q) (a w) then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
    have hdet : det2 (a u - segPt a p q t) (a w - segPt a p q t) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hs1)).resolve_left hs2
    rw [orient_cyclic]
    exact hdet
  have h1 := hor_of_det0 i1 j1 h01
  have h2 := hor_of_det0 i2 j2 h02
  have hpq_pt : orient (a p) (a q) (segPt a p q t) = 0 := by
    simp [segPt, orient, det2]; ring
  by_contra hne_set
  -- Case 1: `{i1, j1}` and `{i2, j2}` are disjoint -> 3 concurrent disjoint-pair lines!
  by_cases hdisj : Disjoint ({i1, j1} : Finset (Fin 10)) {i2, j2}
  · have hnot_pq : ∀ x ∈ (Finset.univ.erase p).erase q, x ≠ p ∧ x ≠ q := fun x hx =>
      ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩
    have hd_pq1 : Disjoint ({p, q} : Finset (Fin 10)) {i1, j1} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with rfl | rfl
      · rcases hnot_pq x hi1 with ⟨hnp, hnq⟩; rcases hx1 with h | h <;> contradiction
      · rcases hnot_pq x hj1 with ⟨hnp, hnq⟩; rcases hx1 with h | h <;> contradiction
    have hd_pq2 : Disjoint ({p, q} : Finset (Fin 10)) {i2, j2} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx2 with rfl | rfl
      · rcases hnot_pq x hi2 with ⟨hnp, hnq⟩; rcases hx1 with h | h <;> contradiction
      · rcases hnot_pq x hj2 with ⟨hnp, hnq⟩; rcases hx1 with h | h <;> contradiction
    have hcard6 : ({p, q, i1, j1, i2, j2} : Finset (Fin 10)).card = 6 := by
      have hun : ({p, q, i1, j1, i2, j2} : Finset (Fin 10)) =
          ({p, q} : Finset (Fin 10)) ∪ (({i1, j1} : Finset (Fin 10)) ∪ {i2, j2}) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
        constructor
        · rintro (h | h | h | h | h | h)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro ((h | h) | ((h | h) | (h | h)))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      rw [hun, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd_pq1, hd_pq2⟩),
        Finset.card_union_of_disjoint hdisj, Finset.card_pair hpq, Finset.card_pair hne1,
        Finset.card_pair hne2]
    exact hgen.2 p q i1 j1 i2 j2 hcard6
      (det3_homLine_eq_zero_of_concurrent (a p) (a q) (a i1) (a j1) (a i2) (a j2) (segPt a p q t)
        hpq_pt h1 h2)
  · -- Case 2: they share an element `u`, and have two distinct other elements `v1 ≠ v2` -> collinear!
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨u, hu1, hu2⟩
    have hcol : ∀ (x y z : Fin 10), x ≠ y → x ≠ z → y ≠ z →
        x ∈ (Finset.univ.erase p).erase q →
        orient (a x) (a y) (segPt a p q t) = 0 → orient (a x) (a z) (segPt a p q t) = 0 → False := by
      intro x y z hxy hxz hyz hxS hxy0 hxz0
      have hne_pt : a x ≠ segPt a p q t := by
        intro heq
        have horx : orient (a p) (a q) (a x) ≠ 0 :=
          hgen.1 p q x hpq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hxS)).symm
            (Finset.ne_of_mem_erase hxS).symm
        rw [heq] at horx
        exact horx hpq_pt
      -- `a y - a x` and `a z - a x` are both parallel to the nonzero vector `segPt - a x`!
      have hd1 : det2 (a y - a x) (segPt a p q t - a x) = 0 := hxy0
      have hd2 : det2 (a z - a x) (segPt a p q t - a x) = 0 := hxz0
      have hcr := cramer_2d (a y - a x) (a z - a x) (segPt a p q t - a x)
      rw [hd2, hd1, zero_smul, zero_smul, sub_zero, zero_add] at hcr
      have hv_ne : segPt a p q t - a x ≠ 0 := sub_ne_zero.mpr hne_pt.symm
      have hdet0 : det2 (a y - a x) (a z - a x) = 0 :=
        (smul_eq_zero.mp hcr).resolve_right hv_ne
      exact hgen.1 x y z hxy hxz hyz hdet0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with rfl | rfl <;> rcases hu2 with rfl | rfl
    · have hj12 : j1 ≠ j2 := fun h => hne_set (by rw [h])
      exact hcol u j1 j2 hne1 hne2 hj12 hi1 h1 h2
    · have hj1i2 : j1 ≠ i2 := fun h => hne_set (by rw [h, Finset.pair_comm])
      exact hcol u j1 i2 hne1 hne2.symm hj1i2 hi1 h1 (by rw [orient_swap_12, h2, neg_zero])
    · have hi1j2 : i1 ≠ j2 := fun h => hne_set (by rw [h, Finset.pair_comm])
      exact hcol u i1 j2 hne1.symm hne2 hi1j2 hj1 (by rw [orient_swap_12, h1, neg_zero]) h2
    · have hi12 : i1 ≠ i2 := fun h => hne_set (by rw [h])
      exact hcol u i1 i2 hne1.symm hne2.symm hi12 hj1
        (by rw [orient_swap_12, h1, neg_zero]) (by rw [orient_swap_12, h2, neg_zero])

/-- Single-crossing step lemma: if `t0 ∈ (tLo, tHi)` is the UNIQUE critical time in `[tLo, tHi]`
for `segPairDet a p q` on `S = (Finset.univ.erase p).erase q`, and `{i, j} ⊆ S` is the unique
pair vanishing at `t0`, then `F(w(tHi)) - F(w(tLo))` equals `0` if `bit i = bit j`, or
`crossingEdgeJump F a {{p, q}, {i, j}} {p, q}` if `bit i ≠ bit j`. -/
private theorem segment_step_crossing {F : List Bool → ℤ}
    (hF : ∀ s : List Bool, s.length = 8 → F (flipWord s) = -F s)
    {a : Fin 10 → Pt} (hgen : IsGeneric a)
    {p q : Fin 10} (hpq : p ≠ q)
    {tLo t0 tHi : ℝ} (htLo0 : 0 ≤ tLo) (hLo : tLo < t0) (hHi : t0 < tHi) (htHi1 : tHi ≤ 1)
    {i j : Fin 10}
    (hi : i ∈ (Finset.univ.erase p).erase q) (hj : j ∈ (Finset.univ.erase p).erase q)
    (hij : i ≠ j)
    (hroot : segPairDet a p q i j t0 = 0)
    (hno_other : ∀ u ∈ (Finset.univ.erase p).erase q, ∀ w ∈ (Finset.univ.erase p).erase q,
      u ≠ w → ∀ t, tLo ≤ t → t ≤ tHi → segPairDet a p q u w t = 0 →
      ({u, w} : Finset (Fin 10)) = {i, j} ∧ t = t0) :
    let S := (Finset.univ.erase p).erase q
    let r := a q - a p
    F (angularWord r (fun u => a u - segPt a p q tHi) S) -
    F (angularWord r (fun u => a u - segPt a p q tLo) S) =
      if bitOf r (a i - a p) = bitOf r (a j - a p) then 0
      else crossingEdgeJump F a {{p, q}, {i, j}} {p, q} := by
  set S : Finset (Fin 10) := (Finset.univ.erase p).erase q
  set r : Pt := a q - a p
  set vLo : Fin 10 → Pt := fun u => a u - segPt a p q tLo
  set v0 : Fin 10 → Pt := fun u => a u - segPt a p q t0
  set vHi : Fin 10 → Pt := fun u => a u - segPt a p q tHi
  have hr_all : ∀ t, ∀ u ∈ S, det2 r (a u - segPt a p q t) ≠ 0 := by
    intro t u hu
    rw [det2_segPt_const]
    exact hgen.1 p q u hpq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)).symm
      (Finset.ne_of_mem_erase hu).symm
  have hsep_of : ∀ t, (t = tLo ∨ t = tHi) → ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
      det2 (a u - segPt a p q t) (a w - segPt a p q t) ≠ 0 := by
    intro t ht u hu w hw huw h0
    have hsp0 : segPairDet a p q u w t = 0 := by
      have hrep : ∀ k, repRay (a q - a p) (a k - segPt a p q t) =
          (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - segPt a p q t) := by
        intro k; simp only [repRay, det2_segPt_const]; split_ifs <;> simp
      rw [segPairDet, hrep u, hrep w, det2_smul_left, det2_smul_right, h0, mul_zero, mul_zero]
    rcases ht with rfl | rfl
    · have := (hno_other u hu w hw huw t le_rfl (by linarith) hsp0).2
      linarith
    · have := (hno_other u hu w hw huw t (by linarith) le_rfl hsp0).2
      linarith
  have hsepLo := hsep_of tLo (Or.inl rfl)
  have hsepHi := hsep_of tHi (Or.inr rfl)
  -- At `t0`, `repRay r (v0 i)` and `repRay r (v0 j)` are positive scalar multiples, so
  -- every `z ∈ S \ {i, j}` has the same strict relation to `i` and `j` throughout `[tLo, tHi]`!
  set S6 : Finset (Fin 10) := (S.erase i).erase j
  have hsep0_S6 : ∀ u ∈ S6, ∀ w ∈ S6, u ≠ w → det2 (v0 u) (v0 w) ≠ 0 := by
    intro u hu w hw huw h0
    have huS : u ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu)
    have hwS : w ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
    have hsp0 : segPairDet a p q u w t0 = 0 := by
      have hrep : ∀ k, repRay (a q - a p) (v0 k) =
          (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • v0 k := by
        intro k; simp only [repRay, v0, det2_segPt_const]; split_ifs <;> simp
      rw [segPairDet, hrep u, hrep w, det2_smul_left, det2_smul_right, h0, mul_zero, mul_zero]
    have hpair := (hno_other u huS w hwS huw t0 (le_of_lt hLo) (le_of_lt hHi) hsp0).1
    have hu_in : u ∈ ({i, j} : Finset (Fin 10)) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
    rcases hu_in with rfl | rfl
    · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu) rfl
    · exact Finset.ne_of_mem_erase hu rfl
  have hr0_S6 : ∀ u ∈ S6, det2 r (v0 u) ≠ 0 := fun u hu =>
    hr_all t0 u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hu))
  set L6 := sortedByRay r v0 S6
  have hspec6 := sortedByRay_spec hr0_S6 hsep0_S6
  -- Split `L6` at the common ray `ri0 := repRay r (v0 i)`.
  set ri0 := repRay r (v0 i)
  set rj0 := repRay r (v0 j)
  have hri0_pos : 0 < det2 r ri0 := det2_repRay_pos (hr_all t0 i hi)
  have hrj0_pos : 0 < det2 r rj0 := det2_repRay_pos (hr_all t0 j hj)
  have hri0_S6_ne : ∀ z ∈ S6, det2 (repRay r (v0 z)) ri0 ≠ 0 := by
    intro z hz h0
    have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hzi : z ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hzj : z ≠ j := Finset.ne_of_mem_erase hz
    have hpair := (hno_other z hzS i hi hzi t0 (le_of_lt hLo) (le_of_lt hHi) h0).1
    have hz_in : z ∈ ({i, j} : Finset (Fin 10)) := hpair ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with rfl | rfl <;> contradiction
  -- Key proportionality at `t0`: for every `z`, `det2 (repRay r (v0 z)) ri0` and
  -- `det2 (repRay r (v0 z)) rj0` have the SAME strict sign!
  have hsame_ij_sign : ∀ z, (0 < det2 (repRay r (v0 z)) ri0 ↔ 0 < det2 (repRay r (v0 z)) rj0) := by
    intro z
    have hpl := plucker_det2 r ri0 (repRay r (v0 z)) rj0
    -- `plucker_det2 r ri0 w rj0`: `det2 r w * det2 ri0 rj0 = det2 r ri0 * det2 w rj0 + det2 r rj0 * det2 ri0 w`.
    have hrij0 : det2 ri0 rj0 = 0 := hroot
    rw [hrij0, mul_zero, det2_antisymm ri0 (repRay r (v0 z))] at hpl
    have heq : det2 r ri0 * det2 (repRay r (v0 z)) rj0 = det2 r rj0 * det2 (repRay r (v0 z)) ri0 := by
      linarith
    constructor
    · intro hp
      have hrhs : 0 < det2 r rj0 * det2 (repRay r (v0 z)) ri0 := mul_pos hrj0_pos hp
      rw [← heq] at hrhs
      exact (mul_pos_iff_of_pos_left hri0_pos).mp hrhs
    · intro hp
      have hlhs : 0 < det2 r ri0 * det2 (repRay r (v0 z)) rj0 := mul_pos hri0_pos hp
      rw [heq] at hlhs
      exact (mul_pos_iff_of_pos_left hrj0_pos).mp hlhs
  -- Every pair `(u, w) ≠ {i, j}` keeps its sign across `[tLo, t0]` and `[t0, tHi]`!
  have hkeep : ∀ u ∈ S, ∀ w ∈ S, ({u, w} : Finset (Fin 10)) ≠ {i, j} →
      (0 < segPairDet a p q u w tLo ↔ 0 < segPairDet a p q u w t0) ∧
      (0 < segPairDet a p q u w t0 ↔ 0 < segPairDet a p q u w tHi) := by
    intro u hu w hw hne_pair
    by_cases huw : u = w
    · subst huw; simp [segPairDet, det2_self]
    · have hno : ∀ t, tLo ≤ t → t ≤ tHi → segPairDet a p q u w t ≠ 0 := by
        intro t ht1 ht2 h0
        exact hne_pair (hno_other u hu w hw huw t ht1 ht2 h0).1
      exact ⟨affine_same_sign_of_no_root (segPairDet_affine a p q u w) (le_of_lt hLo)
          (fun t h1 h2 => hno t h1 (le_trans h2 (le_of_lt hHi))),
        affine_same_sign_of_no_root (segPairDet_affine a p q u w) (le_of_lt hHi)
          (fun t h1 h2 => hno t (le_trans (le_of_lt hLo) h1) h2)⟩
  set LA := L6.filter (fun z => decide (0 < det2 (repRay r (v0 z)) ri0))
  set LB := L6.filter (fun z => decide (0 < det2 ri0 (repRay r (v0 z))))
  have hL6_split : L6 = LA ++ LB := by
    have hto : (LA ++ LB).toFinset = S6 := by
      rw [← hspec6.2.1]; ext z
      simp only [List.mem_toFinset, List.mem_append, LA, LB, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        have hzS6 : z ∈ S6 := by
          have h1 : z ∈ L6.toFinset := List.mem_toFinset.mpr hz
          rwa [hspec6.2.1] at h1
        rcases lt_or_gt_of_ne (hri0_S6_ne z hzS6) with hlt | hgt
        · exact Or.inr ⟨hz, by rw [det2_antisymm]; linarith⟩
        · exact Or.inl ⟨hz, hgt⟩
    have hpw : (LA ++ LB).Pairwise (fun u w => rayLt r (v0 u) (v0 w)) := by
      rw [List.pairwise_append]
      refine ⟨hspec6.2.2.filter _, hspec6.2.2.filter _, fun x hx y hy => ?_⟩
      have hxS6 : x ∈ S6 := by
        have h1 : x ∈ L6.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hx).1
        rwa [hspec6.2.1] at h1
      have hyS6 : y ∈ S6 := by
        have h1 : y ∈ L6.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hy).1
        rwa [hspec6.2.1] at h1
      have hx1 : 0 < det2 (repRay r (v0 x)) ri0 := of_decide_eq_true (List.mem_filter.mp hx).2
      have hy1 : 0 < det2 ri0 (repRay r (v0 y)) := of_decide_eq_true (List.mem_filter.mp hy).2
      have h1 : rayLt r (v0 x) (v0 i) := hx1
      have h2 : rayLt r (v0 i) (v0 y) := hy1
      exact rayLt_trans (hr0_S6 x hxS6) (hr_all t0 i hi) (hr0_S6 y hyS6) h1 h2
    exact sortedByRay_eq_of_pairwise hr0_S6 hsep0_S6 hto hpw
  -- Helper: check `sortedByRay` at `tLo` or `tHi` equals `LA ++ [x, y] ++ LB` whenever
  -- `{x, y} = {i, j}` and `segPairDet a p q x y t > 0`!
  have hsort_at : ∀ t, (t = tLo ∨ t = tHi) → ∀ x y,
      ({x, y} : Finset (Fin 10)) = {i, j} → 0 < segPairDet a p q x y t →
      sortedByRay r (fun u => a u - segPt a p q t) S = LA ++ [x, y] ++ LB := by
    intro t ht x y hxy_set hxy_pos
    have hxy_ne : x ≠ y := by
      intro h; subst h; simp [segPairDet, det2_self] at hxy_pos
    have hxS : x ∈ S := by
      have hm : x ∈ ({i, j} : Finset (Fin 10)) := hxy_set ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    have hyS : y ∈ S := by
      have hm : y ∈ ({i, j} : Finset (Fin 10)) := hxy_set ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> assumption
    have hto : (LA ++ [x, y] ++ LB).toFinset = S := by
      ext z
      have hL6_mem : z ∈ LA ∨ z ∈ LB ↔ z ∈ S6 := by
        rw [← List.mem_append, ← hL6_split, ← List.mem_toFinset, hspec6.2.1]
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((hzA | (rfl | rfl)) | hzB)
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hL6_mem.mp (Or.inl hzA)))
        · exact hxS
        · exact hyS
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hL6_mem.mp (Or.inr hzB)))
      · intro hzS
        by_cases hzxy : z = x ∨ z = y
        · rcases hzxy with rfl | rfl
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr rfl))
        · push Not at hzxy
          have hz_not_ij : z ∉ ({i, j} : Finset (Fin 10)) := by
            rw [← hxy_set]; simp [hzxy.1, hzxy.2]
          have hzS6 : z ∈ S6 := by
            simp only [S6, Finset.mem_erase]
            exact ⟨fun h => hz_not_ij (by simp [h]), fun h => hz_not_ij (by simp [h]), hzS⟩
          rcases hL6_mem.mpr hzS6 with hA | hB
          · exact Or.inl (Or.inl hA)
          · exact Or.inr hB
    have hkeep_t : ∀ u ∈ S, ∀ w ∈ S, ({u, w} : Finset (Fin 10)) ≠ {i, j} →
        (0 < segPairDet a p q u w t ↔ 0 < segPairDet a p q u w t0) := by
      intro u hu w hw hne
      rcases ht with rfl | rfl
      · exact (hkeep u hu w hw hne).1
      · exact (hkeep u hu w hw hne).2.symm
    have hlt_xy_from_A : ∀ z ∈ LA, ∀ u, u ∈ ({i, j} : Finset (Fin 10)) →
        rayLt r (a z - segPt a p q t) (a u - segPt a p q t) := by
      intro z hz u hu
      have hzS6 : z ∈ S6 := by
        have h1 : z ∈ L6.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hz).1
        rwa [hspec6.2.1] at h1
      have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzS6)
      have hzi : z ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hzS6)
      have hzj : z ≠ j := Finset.ne_of_mem_erase hzS6
      have hne_pair : ({z, u} : Finset (Fin 10)) ≠ {i, j} := by
        intro heq
        have hm : z ∈ ({i, j} : Finset (Fin 10)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> contradiction
      have huS : u ∈ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      change 0 < segPairDet a p q z u t
      rw [hkeep_t z hzS u huS hne_pair]
      have hzA : 0 < det2 (repRay r (v0 z)) ri0 := of_decide_eq_true (List.mem_filter.mp hz).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hzA
      · exact (hsame_ij_sign z).mp hzA
    have hlt_B_from_xy : ∀ u, u ∈ ({i, j} : Finset (Fin 10)) → ∀ z ∈ LB,
        rayLt r (a u - segPt a p q t) (a z - segPt a p q t) := by
      intro u hu z hz
      have hzS6 : z ∈ S6 := by
        have h1 : z ∈ L6.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hz).1
        rwa [hspec6.2.1] at h1
      have hzS : z ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzS6)
      have hzi : z ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hzS6)
      have hzj : z ≠ j := Finset.ne_of_mem_erase hzS6
      have hne_pair : ({u, z} : Finset (Fin 10)) ≠ {i, j} := by
        intro heq
        have hm : z ∈ ({i, j} : Finset (Fin 10)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> contradiction
      have huS : u ∈ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> assumption
      change 0 < segPairDet a p q u z t
      rw [hkeep_t u huS z hzS hne_pair]
      have hzB : 0 < det2 ri0 (repRay r (v0 z)) := of_decide_eq_true (List.mem_filter.mp hz).2
      have hneg_i : ¬ (0 < det2 (repRay r (v0 z)) ri0) := by rw [det2_antisymm]; linarith
      have hneg_j : ¬ (0 < det2 (repRay r (v0 z)) rj0) := fun h => hneg_i ((hsame_ij_sign z).mpr h)
      have hne_j : det2 (repRay r (v0 z)) rj0 ≠ 0 := by
        intro h0
        have hpair := (hno_other z hzS j hj hzj t0 (le_of_lt hLo) (le_of_lt hHi) h0).1
        have hm : z ∈ ({i, j} : Finset (Fin 10)) := hpair ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> contradiction
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hzB
      · change 0 < det2 rj0 (repRay r (v0 z))
        rw [det2_antisymm]
        have hlt : det2 (repRay r (v0 z)) rj0 < 0 := lt_of_le_of_ne (not_lt.mp hneg_j) hne_j
        linarith
    have hpw_S6_t : ∀ M : List (Fin 10), M.Sublist L6 →
        M.Pairwise (fun u w => rayLt r (a u - segPt a p q t) (a w - segPt a p q t)) := by
      intro M hM
      have hpw0 : M.Pairwise (fun u w => rayLt r (v0 u) (v0 w)) := hspec6.2.2.sublist hM
      refine List.pairwise_iff_getElem.mpr fun a1 b1 ha1 hb1 hab => ?_
      have h0 := List.pairwise_iff_getElem.mp hpw0 a1 b1 ha1 hb1 hab
      have huS6 : M[a1] ∈ S6 := by
        have h1 : M[a1] ∈ L6.toFinset := List.mem_toFinset.mpr (hM.subset (List.getElem_mem ha1))
        rwa [hspec6.2.1] at h1
      have hwS6 : M[b1] ∈ S6 := by
        have h1 : M[b1] ∈ L6.toFinset := List.mem_toFinset.mpr (hM.subset (List.getElem_mem hb1))
        rwa [hspec6.2.1] at h1
      have hne_pair : ({M[a1], M[b1]} : Finset (Fin 10)) ≠ {i, j} := by
        intro heq
        have hm : M[a1] ∈ ({i, j} : Finset (Fin 10)) := heq ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2
        · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase huS6) h1
        · exact Finset.ne_of_mem_erase huS6 h2
      change 0 < segPairDet a p q M[a1] M[b1] t
      rw [hkeep_t M[a1] (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huS6))
        M[b1] (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hwS6)) hne_pair]
      exact h0
    have hpw : (LA ++ [x, y] ++ LB).Pairwise (fun u w => rayLt r (a u - segPt a p q t) (a w - segPt a p q t)) := by
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hpw_S6_t LA (List.filter_sublist), ?_, ?_⟩, hpw_S6_t LB (List.filter_sublist), ?_⟩
      · simp [rayLt]; exact hxy_pos
      · intro z hz u hu
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        have hu_ij : u ∈ ({i, j} : Finset (Fin 10)) := hxy_set ▸ by
          rcases hu with rfl | rfl <;> simp
        exact hlt_xy_from_A z hz u hu_ij
      · intro u hu z hz
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with hA | (rfl | rfl)
        · have hzS6 : z ∈ S6 := by
            have h1 : z ∈ L6.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hz).1
            rwa [hspec6.2.1] at h1
          have huS6 : u ∈ S6 := by
            have h1 : u ∈ L6.toFinset := List.mem_toFinset.mpr (List.mem_filter.mp hA).1
            rwa [hspec6.2.1] at h1
          have h1 := hlt_xy_from_A u hA i (by simp)
          have h2 := hlt_B_from_xy i (by simp) z hz
          exact rayLt_trans (hr_all t u (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase huS6)))
            (hr_all t i hi) (hr_all t z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzS6))) h1 h2
        · exact hlt_B_from_xy u (by rw [← hxy_set]; simp) z hz
        · exact hlt_B_from_xy u (by rw [← hxy_set]; simp) z hz
    exact sortedByRay_eq_of_pairwise (hr_all t) (hsep_of t ht) hto hpw
  -- Notice `segPairDet a p q i j tLo` and `segPairDet a p q i j tHi` have OPPOSITE nonzero signs!
  have hij_Lo_ne : segPairDet a p q i j tLo ≠ 0 := fun h0 =>
    by linarith [(hno_other i hi j hj hij tLo le_rfl (by linarith) h0).2]
  have hij_Hi_ne : segPairDet a p q i j tHi ≠ 0 := fun h0 =>
    by linarith [(hno_other i hi j hj hij tHi (by linarith) le_rfl h0).2]
  have hij_opp : (0 < segPairDet a p q i j tLo ∧ segPairDet a p q i j tHi < 0) ∨
      (segPairDet a p q i j tLo < 0 ∧ 0 < segPairDet a p q i j tHi) := by
    have haff := segPairDet_affine a p q i j
    have hslope_ne : segPairDet a p q i j 1 - segPairDet a p q i j 0 ≠ 0 := by
      intro h0
      have h01 : segPairDet a p q i j 1 = segPairDet a p q i j 0 := sub_eq_zero.mp h0
      have : segPairDet a p q i j tLo = segPairDet a p q i j t0 := by
        rw [haff tLo, haff t0, h01]; ring
      rw [hroot] at this; exact hij_Lo_ne this
    have hLo_eq : segPairDet a p q i j tLo = (tLo - t0) * (segPairDet a p q i j 1 - segPairDet a p q i j 0) := by
      have h1 := haff tLo; have h2 := haff t0; rw [hroot] at h2; linarith
    have hHi_eq : segPairDet a p q i j tHi = (tHi - t0) * (segPairDet a p q i j 1 - segPairDet a p q i j 0) := by
      have h1 := haff tHi; have h2 := haff t0; rw [hroot] at h2; linarith
    rcases lt_or_gt_of_ne hslope_ne with hneg | hpos
    · left; exact ⟨by rw [hLo_eq]; nlinarith, by rw [hHi_eq]; nlinarith⟩
    · right; exact ⟨by rw [hLo_eq]; nlinarith, by rw [hHi_eq]; nlinarith⟩
  -- Now split on `bitOf r (a i - a p) = bitOf r (a j - a p)`!
  dsimp only
  split_ifs with hbit_eq
  · -- Same bit: swapping `i` and `j` leaves the binary word unchanged, so `F(wHi) - F(wLo) = 0`!
    have hw_eq : angularWord r vHi S = angularWord r vLo S := by
      change angularWord r (fun u => a u - segPt a p q tHi) S =
        angularWord r (fun u => a u - segPt a p q tLo) S
      rcases hij_opp with ⟨hLo_p, hHi_n⟩ | ⟨hLo_n, hHi_p⟩
      · have hHi_ji : 0 < segPairDet a p q j i tHi := by
          simp only [segPairDet] at hHi_n ⊢; rw [det2_antisymm]; linarith
        have hsLo := hsort_at tLo (Or.inl rfl) i j rfl hLo_p
        have hsHi := hsort_at tHi (Or.inr rfl) j i (Finset.pair_comm j i) hHi_ji
        rw [angularWord, angularWord, hsLo, hsHi]
        simp only [r, bitOf_segPt_const, List.map_append, List.map_cons, List.map_nil]
        change _ ++ [bitOf r (a j - a p), bitOf r (a i - a p)] ++ _ =
          _ ++ [bitOf r (a i - a p), bitOf r (a j - a p)] ++ _
        rw [hbit_eq]
      · have hLo_ji : 0 < segPairDet a p q j i tLo := by
          simp only [segPairDet] at hLo_n ⊢; rw [det2_antisymm]; linarith
        have hsLo := hsort_at tLo (Or.inl rfl) j i (Finset.pair_comm j i) hLo_ji
        have hsHi := hsort_at tHi (Or.inr rfl) i j rfl hHi_p
        rw [angularWord, angularWord, hsLo, hsHi]
        simp only [r, bitOf_segPt_const, List.map_append, List.map_cons, List.map_nil]
        change _ ++ [bitOf r (a i - a p), bitOf r (a j - a p)] ++ _ =
          _ ++ [bitOf r (a j - a p), bitOf r (a i - a p)] ++ _
        rw [hbit_eq]
    rw [hw_eq, sub_self]
  · -- Opposite bits: proper crossing! WLOG label `(c, d')` so `bitOf c = true`, `bitOf d' = false`.
    have hor_i_ne : orient (a p) (a q) (a i) ≠ 0 :=
      hgen.1 p q i hpq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)).symm
        (Finset.ne_of_mem_erase hi).symm
    have hor_j_ne : orient (a p) (a q) (a j) ≠ 0 :=
      hgen.1 p q j hpq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
        (Finset.ne_of_mem_erase hj).symm
    -- Helper proving the exact jump once `(c, d')` has `bit c = true`, `bit d' = false`.
    have hcase_cd : ∀ c d' : Fin 10, ({c, d'} : Finset (Fin 10)) = {i, j} →
        0 < orient (a p) (a q) (a c) → orient (a p) (a q) (a d') < 0 →
        F (angularWord r vHi S) - F (angularWord r vLo S) =
          crossingEdgeJump F a {{p, q}, {i, j}} {p, q} := by
      intro c d' hcd_set hor_c hor_d'
      have hcd_ne : c ≠ d' := fun h => by rw [h] at hor_c; linarith
      have hroot_cd : segPairDet a p q c d' t0 = 0 := by
        have hc_in : c ∈ ({i, j} : Finset (Fin 10)) := hcd_set ▸ by simp
        have hd_in : d' ∈ ({i, j} : Finset (Fin 10)) := hcd_set ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in hd_in
        rcases hc_in with rfl | rfl <;> rcases hd_in with rfl | rfl
        · exact (hcd_ne rfl).elim
        · exact hroot
        · simp only [segPairDet] at hroot ⊢; rw [det2_antisymm]; linarith
        · exact (hcd_ne rfl).elim
      have hslope_neg : segPairDet a p q c d' 1 - segPairDet a p q c d' 0 < 0 := by
        rw [segPairDet_slope]
        have hnd : ¬ (0 < orient (a p) (a q) (a d')) := by linarith
        simp only [hor_c, hnd, ↓reduceIte]
        linarith
      have haff_cd := segPairDet_affine a p q c d'
      have hcd_Lo_pos : 0 < segPairDet a p q c d' tLo := by
        have h1 := haff_cd tLo; have h2 := haff_cd t0; rw [hroot_cd] at h2
        have : segPairDet a p q c d' tLo = (tLo - t0) * (segPairDet a p q c d' 1 - segPairDet a p q c d' 0) := by
          linarith
        rw [this]; nlinarith
      have hcd_Hi_neg : segPairDet a p q c d' tHi < 0 := by
        have h1 := haff_cd tHi; have h2 := haff_cd t0; rw [hroot_cd] at h2
        have : segPairDet a p q c d' tHi = (tHi - t0) * (segPairDet a p q c d' 1 - segPairDet a p q c d' 0) := by
          linarith
        rw [this]; nlinarith
      have hdc_Hi_pos : 0 < segPairDet a p q d' c tHi := by
        simp only [segPairDet] at hcd_Hi_neg ⊢; rw [det2_antisymm]; linarith
      have hcd_0_pos : 0 < segPairDet a p q c d' 0 := by
        have h1 := haff_cd 0; have h2 := haff_cd t0; rw [hroot_cd] at h2
        have : segPairDet a p q c d' 0 = -t0 * (segPairDet a p q c d' 1 - segPairDet a p q c d' 0) := by
          linarith
        rw [this]; nlinarith
      have hcd_1_neg : segPairDet a p q c d' 1 < 0 := by
        have h1 := haff_cd 1; have h2 := haff_cd t0; rw [hroot_cd] at h2
        have : segPairDet a p q c d' 1 = (1 - t0) * (segPairDet a p q c d' 1 - segPairDet a p q c d' 0) := by
          linarith
        rw [this]; nlinarith
      -- Deduce `SegCross (a p) (a q) (a d') (a c)` and `segPt a p q t0 = crossPt (a p) (a q) (a d') (a c)`.
      have hseg_cd : SegCross (a p) (a q) (a d') (a c) := by
        refine ⟨by nlinarith, ?_⟩
        have h0_eq : segPairDet a p q c d' 0 = orient (a d') (a c) (a p) := by
          have hnd : ¬ (0 < orient (a p) (a q) (a d')) := by linarith
          simp only [segPairDet, repRay, det2_segPt_const, hor_c, hnd, ↓reduceIte, det2_neg_right]
          simp [segPt, orient, det2]
          ring
        have h1_eq : segPairDet a p q c d' 1 = orient (a d') (a c) (a q) := by
          have hnd : ¬ (0 < orient (a p) (a q) (a d')) := by linarith
          simp only [segPairDet, repRay, det2_segPt_const, hor_c, hnd, ↓reduceIte, det2_neg_right]
          simp [segPt, orient, det2]
          ring
        rw [← h0_eq, ← h1_eq]
        nlinarith
      have hpt0_eq : segPt a p q t0 = crossPt (a p) (a q) (a d') (a c) := by
        apply eq_crossPt_of_orient_zero (det2_ne_zero_of_segCross hseg_cd)
        · simp [segPt, orient, det2]; ring
        · have hnd : ¬ (0 < orient (a p) (a q) (a d')) := by linarith
          have hrel : segPairDet a p q c d' t0 = orient (a d') (a c) (segPt a p q t0) := by
            simp only [segPairDet, repRay, det2_segPt_const, hor_c, hnd, ↓reduceIte, det2_neg_right]
            simp [segPt, orient, det2]
            ring
          linarith
      -- Identify `LA.map bit` and `LB.map bit` with `orientedCrossingSplit a p q d' c`!
      have hcS : c ∈ S := by
        have hm : c ∈ ({i, j} : Finset (Fin 10)) := hcd_set ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      have hdS : d' ∈ S := by
        have hm : d' ∈ ({i, j} : Finset (Fin 10)) := hcd_set ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> assumption
      have hcard4 : ({p, q, d', c} : Finset (Fin 10)).card = 4 := by
        have hnot_pq : ∀ x ∈ S, x ≠ p ∧ x ≠ q := fun x hx =>
          ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩
        have hdisj_pq : Disjoint ({p, q} : Finset (Fin 10)) {d', c} := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx2 with rfl | rfl
          · rcases hnot_pq x hdS with ⟨h1, h2⟩; rcases hx1 with h | h <;> contradiction
          · rcases hnot_pq x hcS with ⟨h1, h2⟩; rcases hx1 with h | h <;> contradiction
        have hun : ({p, q, d', c} : Finset (Fin 10)) = ({p, q} : Finset (Fin 10)) ∪ {d', c} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · rintro ((h | h) | (h | h))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        rw [hun, Finset.card_union_of_disjoint hdisj_pq, Finset.card_pair hpq,
          Finset.card_pair hcd_ne.symm]
      have hS6_eq : S6 = Finset.univ \ ({p, q, d', c} : Finset (Fin 10)) := by
        ext x
        have hcd_mem : x ∈ ({d', c} : Finset (Fin 10)) ↔ x ∈ ({i, j} : Finset (Fin 10)) := by
          rw [Finset.pair_comm d' c, hcd_set]
        simp only [S6, S, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, true_and, not_or] at hcd_mem ⊢
        constructor
        · rintro ⟨hxj, hxi, hxq, hxp⟩
          refine ⟨hxp, hxq, ?_, ?_⟩
          · intro h; rcases hcd_mem.mp (Or.inl h) with rfl | rfl <;> contradiction
          · intro h; rcases hcd_mem.mp (Or.inr h) with rfl | rfl <;> contradiction
        · rintro ⟨hxp, hxq, hxd, hxc⟩
          refine ⟨?_, ?_, hxq, hxp⟩
          · intro h; rcases hcd_mem.mpr (Or.inr h) with rfl | rfl <;> contradiction
          · intro h; rcases hcd_mem.mpr (Or.inl h) with rfl | rfl <;> contradiction
      -- Compare `ri0` with `a c - a d'`: both are positive multiples of `a c - segPt t0`!
      have hrc_pos_mult : ∀ z,
          (0 < det2 (repRay r (v0 z)) ri0 ↔ 0 < det2 (repRay r (v0 z)) (a c - a d')) ∧
          (0 < det2 ri0 (repRay r (v0 z)) ↔ 0 < det2 (a c - a d') (repRay r (v0 z))) := by
        -- Show `a c - v0_pt = α • (a c - a d')` with `α = orient p q c / (orient p q c - orient p q d') > 0`.
        set α := orient (a p) (a q) (a c) / (orient (a p) (a q) (a c) - orient (a p) (a q) (a d'))
        have hden_pos : 0 < orient (a p) (a q) (a c) - orient (a p) (a q) (a d') := by linarith
        have hα_pos : 0 < α := div_pos hor_c hden_pos
        have hvec_c : v0 c = α • (a c - a d') := by
          -- Both vectors lie on line `d' c` and have the same `det2 r ·` (= `orient p q c`)!
          have hdet_r : det2 r (v0 c - α • (a c - a d')) = 0 := by
            rw [det2_sub_right, det2_smul_right]
            have h1 : det2 r (v0 c) = orient (a p) (a q) (a c) := det2_segPt_const a p q c t0
            have h2 : det2 r (a c - a d') = orient (a p) (a q) (a c) - orient (a p) (a q) (a d') := by
              simp [r, orient, det2]; ring
            rw [h1, h2]
            simp only [α]
            field_simp [ne_of_gt hden_pos]
            ring
          have hdet_dc : det2 (a c - a d') (v0 c - α • (a c - a d')) = 0 := by
            rw [det2_sub_right, det2_smul_right, det2_self, mul_zero, sub_zero]
            have hnd : ¬ (0 < orient (a p) (a q) (a d')) := by linarith
            have hrel : segPairDet a p q c d' t0 = -det2 (a c - a d') (v0 c) := by
              simp only [segPairDet, repRay, det2_segPt_const, hor_c, hnd, ↓reduceIte, det2_neg_right]
              simp [v0, segPt, det2]
              ring
            linarith
          have hcr := cramer_2d r (a c - a d') (v0 c - α • (a c - a d'))
          rw [hdet_dc, hdet_r, zero_smul, zero_smul, sub_zero, zero_add] at hcr
          have hdet_r_dc : det2 r (a c - a d') ≠ 0 := by
            have h2 : det2 r (a c - a d') = orient (a p) (a q) (a c) - orient (a p) (a q) (a d') := by
              simp [r, orient, det2]; ring
            linarith
          exact sub_eq_zero.mp ((smul_eq_zero.mp hcr).resolve_left hdet_r_dc)
        have hrc0 : repRay r (v0 c) = α • (a c - a d') := by
          rw [← hvec_c]
          simp only [repRay, r, v0, det2_segPt_const, hor_c, ↓reduceIte]
        have hsame_ci : ∀ w, 0 < det2 w ri0 ↔ 0 < det2 w (repRay r (v0 c)) := by
          intro w
          have hc_in : c ∈ ({i, j} : Finset (Fin 10)) := hcd_set ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
          rcases hc_in with rfl | rfl
          · rfl
          · have hpl := plucker_det2 r ri0 w rj0
            have hrij0 : det2 ri0 rj0 = 0 := hroot
            rw [hrij0, mul_zero, det2_antisymm ri0 w] at hpl
            have heq : det2 r ri0 * det2 w rj0 = det2 r rj0 * det2 w ri0 := by linarith
            constructor
            · intro hp
              have hrhs : 0 < det2 r rj0 * det2 w ri0 := mul_pos hrj0_pos hp
              rw [← heq] at hrhs
              exact (mul_pos_iff_of_pos_left hri0_pos).mp hrhs
            · intro hp
              have hlhs : 0 < det2 r ri0 * det2 w rj0 := mul_pos hri0_pos hp
              rw [heq] at hlhs
              exact (mul_pos_iff_of_pos_left hrj0_pos).mp hlhs
        intro z
        constructor
        · rw [hsame_ci (repRay r (v0 z)), hrc0, det2_smul_right]
          exact mul_pos_iff_of_pos_left hα_pos
        · have hflip : ∀ u1 u2 : Pt, 0 < det2 u1 u2 ↔ 0 < det2 (-u2) u1 := by
            intro u1 u2; rw [det2_neg_left, det2_antisymm u2 u1, neg_neg]
          rw [hflip ri0 (repRay r (v0 z)), hflip (a c - a d') (repRay r (v0 z)),
            hsame_ci (-repRay r (v0 z)), hrc0, det2_smul_right]
          exact mul_pos_iff_of_pos_left hα_pos
      have hab_eq : (LA.map (fun u => bitOf r (v0 u)), LB.map (fun u => bitOf r (v0 u))) =
          orientedCrossingSplit a p q d' c := by
        dsimp only [orientedCrossingSplit]
        rw [← hpt0_eq, ← hS6_eq]
        change (LA.map (fun u => bitOf r (v0 u)), LB.map (fun u => bitOf r (v0 u))) =
          ((L6.filter (fun u => decide (0 < det2 (repRay r (v0 u)) (a c - a d')))).map (fun u => bitOf r (v0 u)),
           (L6.filter (fun u => decide (0 < det2 (a c - a d') (repRay r (v0 u))))).map (fun u => bitOf r (v0 u)))
        refine Prod.ext ?_ ?_
        · dsimp only; congr 1
          refine List.filter_congr fun z _ => ?_
          simp only [decide_eq_decide]
          exact (hrc_pos_mult z).1
        · dsimp only; congr 1
          refine List.filter_congr fun z _ => ?_
          simp only [decide_eq_decide]
          exact (hrc_pos_mult z).2
      have hsLo := hsort_at tLo (Or.inl rfl) c d' hcd_set hcd_Lo_pos
      have hsHi := hsort_at tHi (Or.inr rfl) d' c (Finset.pair_comm d' c ▸ hcd_set) hdc_Hi_pos
      have hbc : bitOf r (a c - a p) = true := by
        change decide (0 < orient (a p) (a q) (a c)) = true
        simp [hor_c]
      have hbd : bitOf r (a d' - a p) = false := by
        have hnd : ¬ (0 < orient (a p) (a q) (a d')) := by linarith
        change decide (0 < orient (a p) (a q) (a d')) = false
        simp [hnd]
      have hwLo : angularWord r vLo S =
          LA.map (fun u => bitOf r (v0 u)) ++ [true, false] ++ LB.map (fun u => bitOf r (v0 u)) := by
        change (sortedByRay r (fun u => a u - segPt a p q tLo) S).map (fun u => bitOf r (vLo u)) = _
        rw [hsLo]
        simp only [List.map_append, List.map_cons, List.map_nil]
        have hb_eq : ∀ u, bitOf r (vLo u) = bitOf r (v0 u) := fun u => by
          simp only [r, vLo, v0, bitOf_segPt_const]
        simp_rw [hb_eq]
        have hbc' : bitOf r (v0 c) = true := by
          simpa only [r, v0, bitOf_segPt_const] using hbc
        have hbd' : bitOf r (v0 d') = false := by
          simpa only [r, v0, bitOf_segPt_const] using hbd
        simp [hbc', hbd']
      have hwHi : angularWord r vHi S =
          LA.map (fun u => bitOf r (v0 u)) ++ [false, true] ++ LB.map (fun u => bitOf r (v0 u)) := by
        change (sortedByRay r (fun u => a u - segPt a p q tHi) S).map (fun u => bitOf r (vHi u)) = _
        rw [hsHi]
        simp only [List.map_append, List.map_cons, List.map_nil]
        have hb_eq : ∀ u, bitOf r (vHi u) = bitOf r (v0 u) := fun u => by
          simp only [r, vHi, v0, bitOf_segPt_const]
        simp_rw [hb_eq]
        have hbc' : bitOf r (v0 c) = true := by
          simpa only [r, v0, bitOf_segPt_const] using hbc
        have hbd' : bitOf r (v0 d') = false := by
          simpa only [r, v0, bitOf_segPt_const] using hbd
        simp [hbc', hbd']
      have hXeq : ({{p, q}, {i, j}} : Finset (Finset (Fin 10))) = {{p, q}, {d', c}} := by
        rw [Finset.pair_comm d' c, hcd_set]
      rw [hwHi, hwLo, crossingEdgeJump_eq hF hgen hcard4 rfl hXeq hseg_cd hor_c,
        ← hab_eq, crossingJump]
    rcases lt_or_gt_of_ne hor_i_ne with hi_neg | hi_pos
    · have hj_pos : 0 < orient (a p) (a q) (a j) := by
        by_contra hle
        have hbi : bitOf r (a i - a p) = false := by
          change decide (0 < orient (a p) (a q) (a i)) = false
          simp [show ¬ (0 < orient (a p) (a q) (a i)) by linarith]
        have hbj : bitOf r (a j - a p) = false := by
          change decide (0 < orient (a p) (a q) (a j)) = false
          simp [hle]
        exact hbit_eq (hbi.trans hbj.symm)
      exact hcase_cd j i (Finset.pair_comm j i) hj_pos hi_neg
    · have hj_neg : orient (a p) (a q) (a j) < 0 := by
        by_contra hge
        have hjp : 0 < orient (a p) (a q) (a j) := lt_of_le_of_ne (not_lt.mp hge) hor_j_ne.symm
        have hbi : bitOf r (a i - a p) = true := by
          change decide (0 < orient (a p) (a q) (a i)) = true
          simp [hi_pos]
        have hbj : bitOf r (a j - a p) = true := by
          change decide (0 < orient (a p) (a q) (a j)) = true
          simp [hjp]
        exact hbit_eq (hbi.trans hbj.symm)
      exact hcase_cd i j rfl hi_pos hj_neg

/-- **Per-segment telescoping identity (Section 2.2)**:
For any generic 10-point configuration `a`, any potential `F` with `F (flipWord s) = -F s`
on 8-bit words, and any distinct `p ≠ q`,
`-F (outWord a q p) - F (outWord a p q) = ∑ X ∈ crossings on {p, q}, crossingEdgeJump F a X {p, q}`. -/
theorem segment_telescope {F : List Bool → ℤ}
    (hF : ∀ s : List Bool, s.length = 8 → F (flipWord s) = -F s)
    {a : Fin 10 → Pt} (hgen : IsGeneric a) {p q : Fin 10} (hpq : p ≠ q) :
    -F (outWord a q p) - F (outWord a p q) =
      ∑ X ∈ (properCrossings a).filter (fun X => ({p, q} : Finset (Fin 10)) ∈ X),
        crossingEdgeJump F a X {p, q} := by
  set S : Finset (Fin 10) := (Finset.univ.erase p).erase q
  set r : Pt := a q - a p
  have hr_all : ∀ t, ∀ u ∈ S, det2 r (a u - segPt a p q t) ≠ 0 := by
    intro t u hu
    rw [det2_segPt_const]
    exact hgen.1 p q u hpq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)).symm
      (Finset.ne_of_mem_erase hu).symm
  have hsep0 : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → det2 (a u - a p) (a w - a p) ≠ 0 := fun u hu w hw =>
    point_sep hgen p u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
  have hsep1 : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → det2 (a u - a q) (a w - a q) ≠ 0 := fun u hu w hw =>
    point_sep hgen q u (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hu, Finset.mem_univ _⟩)
      w (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hw, Finset.mem_univ _⟩)
  -- Check endpoint words at `t = 0` and `t = 1`.
  have hw0 : angularWord r (fun u => a u - segPt a p q 0) S = outWord a p q := by
    simp [outWord, segPt, r, S]
  have hw1 : angularWord r (fun u => a u - segPt a p q 1) S = flipWord (outWord a q p) := by
    have hS_comm : S = (Finset.univ.erase q).erase p := by
      ext x; simp [S, and_comm]
    have hr_neg : r = -(a p - a q) := by simp [r]
    have hpt1 : ∀ u, a u - segPt a p q 1 = a u - a q := fun u => by simp [segPt]
    simp_rw [hpt1]
    rw [hr_neg, hS_comm, angularWord_neg_ref]
    · rfl
    · intro u hu
      exact hgen.1 q p u hpq.symm (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)).symm
        (Finset.ne_of_mem_erase hu).symm
    · intro u hu w hw
      exact point_sep hgen q u (Finset.mem_of_mem_erase hu) w (Finset.mem_of_mem_erase hw)
  -- Collect all critical times `t ∈ (0, 1)` where some pair `{u, w} ⊆ S` vanishes.
  let hasRoot (e : Finset (Fin 10)) : Prop :=
    ∃ u w, u ≠ w ∧ e = {u, w} ∧ ∃ t, 0 < t ∧ t < 1 ∧ segPairDet a p q u w t = 0
  let : DecidablePred hasRoot := Classical.decPred _
  let critEdges : Finset (Finset (Fin 10)) := (S.powersetCard 2).filter hasRoot
  let rootTime (e : Finset (Fin 10)) : ℝ :=
    if h : hasRoot e then
      Classical.choose (Classical.choose_spec (Classical.choose_spec h)).2.2
    else 0
  have hroot_spec : ∀ e ∈ critEdges,
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ e = {u, w} ∧
        0 < rootTime e ∧ rootTime e < 1 ∧ segPairDet a p q u w (rootTime e) = 0 := by
    intro e he
    have he1 := Finset.mem_filter.mp he
    have heS : e ⊆ S := (Finset.mem_powersetCard.mp he1.1).1
    have hhas : hasRoot e := he1.2
    set u := Classical.choose hhas
    set w := Classical.choose (Classical.choose_spec hhas)
    have hsp := Classical.choose_spec (Classical.choose_spec hhas)
    have ht := Classical.choose_spec hsp.2.2
    have he_eq : e = {u, w} := hsp.2.1
    have huS : u ∈ S := heS (by rw [he_eq]; simp)
    have hwS : w ∈ S := heS (by rw [he_eq]; simp)
    have hrt : rootTime e = Classical.choose hsp.2.2 := by simp [rootTime, hhas]
    exact ⟨u, huS, w, hwS, hsp.1, he_eq, hrt ▸ ht.1, hrt ▸ ht.2.1, hrt ▸ ht.2.2⟩
  -- `rootTime` is injective on `critEdges` by `segPairDet_unique_pair`!
  have hroot_inj : Set.InjOn rootTime (critEdges : Set (Finset (Fin 10))) := by
    intro e1 he1 e2 he2 heq
    rcases hroot_spec e1 he1 with ⟨u1, hu1, w1, hw1, hne1, he1eq, _, _, h01⟩
    rcases hroot_spec e2 he2 with ⟨u2, hu2, w2, hw2, hne2, he2eq, _, _, h02⟩
    rw [heq] at h01
    rw [he1eq, he2eq]
    exact segPairDet_unique_pair hgen hpq hu1 hw1 hu2 hw2 hne1 hne2 h01 h02
  -- Conversely, ANY vanishing pair at `t ∈ [0, 1]` comes from a unique `e ∈ critEdges` with `rootTime e = t`!
  have hroot_cover : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ∀ t, 0 ≤ t → t ≤ 1 →
      segPairDet a p q u w t = 0 →
      ({u, w} : Finset (Fin 10)) ∈ critEdges ∧ rootTime {u, w} = t := by
    intro u hu w hw huw t ht0 ht1 h0
    -- Cannot vanish at `t = 0` or `t = 1`!
    have h0_ne : segPairDet a p q u w 0 ≠ 0 := by
      have hrep : ∀ k, repRay (a q - a p) (a k - segPt a p q 0) =
          (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - a p) := by
        intro k; simp only [repRay, det2_segPt_const]; simp only [segPt, sub_zero, one_smul, zero_smul, add_zero]
        split_ifs <;> simp
      rw [segPairDet, hrep u, hrep w, det2_smul_left, det2_smul_right]
      have hs1 : (if 0 < orient (a p) (a q) (a u) then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
      have hs2 : (if 0 < orient (a p) (a q) (a w) then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
      exact mul_ne_zero hs1 (mul_ne_zero hs2 (hsep0 u hu w hw huw))
    have h1_ne : segPairDet a p q u w 1 ≠ 0 := by
      have hrep : ∀ k, repRay (a q - a p) (a k - segPt a p q 1) =
          (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - a q) := by
        intro k; simp only [repRay, det2_segPt_const]; simp only [segPt, sub_self, zero_smul, one_smul, zero_add]
        split_ifs <;> simp
      rw [segPairDet, hrep u, hrep w, det2_smul_left, det2_smul_right]
      have hs1 : (if 0 < orient (a p) (a q) (a u) then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
      have hs2 : (if 0 < orient (a p) (a q) (a w) then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
      exact mul_ne_zero hs1 (mul_ne_zero hs2 (hsep1 u hu w hw huw))
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (fun h => h0_ne (h ▸ h0))
    have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 (fun h => h1_ne (h ▸ h0))
    have hmem : ({u, w} : Finset (Fin 10)) ∈ critEdges := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨?_, Finset.card_pair huw⟩, u, w, huw, rfl, t, ht_pos, ht_lt1, h0⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    refine ⟨hmem, ?_⟩
    rcases hroot_spec {u, w} hmem with ⟨u', _, w', _, huw', heq', _, _, h0'⟩
    -- Since `{u', w'} = {u, w}`, `segPairDet a p q u w (rootTime {u, w}) = 0` too!
    have h0_uw : segPairDet a p q u w (rootTime {u, w}) = 0 := by
      have hu'_in : u' ∈ ({u, w} : Finset (Fin 10)) := heq' ▸ by simp
      have hw'_in : w' ∈ ({u, w} : Finset (Fin 10)) := heq' ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_in hw'_in
      rcases hu'_in with rfl | rfl <;> rcases hw'_in with rfl | rfl
      · exact (huw' rfl).elim
      · exact h0'
      · simp only [segPairDet] at h0' ⊢; rw [det2_antisymm]; linarith
      · exact (huw' rfl).elim
    have haff := segPairDet_affine a p q u w
    have hslope_ne : segPairDet a p q u w 1 - segPairDet a p q u w 0 ≠ 0 := by
      intro hs0
      have h01 : segPairDet a p q u w 1 = segPairDet a p q u w 0 := sub_eq_zero.mp hs0
      have := haff t; rw [h0, h01] at this; apply h0_ne; linarith
    have h1 := haff t; have h2 := haff (rootTime {u, w})
    rw [h0] at h1; rw [h0_uw] at h2
    have hmul : (rootTime {u, w} - t) * (segPairDet a p q u w 1 - segPairDet a p q u w 0) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hslope_ne)
  -- Sort `critEdges` in strictly increasing order of `rootTime`!
  obtain ⟨Lcrit, hLnd, hLto, hLpw⟩ :=
    exists_sorted_list_on (lt := fun e1 e2 => rootTime e1 < rootTime e2) critEdges
      (fun _ _ _ _ _ _ h1 h2 => lt_trans h1 h2)
      (fun e1 he1 e2 he2 hne => lt_or_gt_of_ne (fun heq => hne (hroot_inj he1 he2 heq)))
  -- Define the contribution of each `e ∈ critEdges` (0 if same side, crossingEdgeJump if opposite side).
  let edgeContrib (e : Finset (Fin 10)) : ℤ :=
    if ({({p, q} : Finset (Fin 10)), e} : Finset (Finset (Fin 10))) ∈ properCrossings a
    then crossingEdgeJump F a {{p, q}, e} {p, q}
    else 0
  -- Helper: check `edgeContrib e` matches the `if bit i = bit j then 0 else crossingEdgeJump` in `segment_step_crossing`.
  have hedgeContrib_eq : ∀ e ∈ critEdges, ∀ i j, i ∈ S → j ∈ S → i ≠ j → e = {i, j} →
      segPairDet a p q i j (rootTime e) = 0 →
      (if bitOf r (a i - a p) = bitOf r (a j - a p) then (0 : ℤ)
       else crossingEdgeJump F a {{p, q}, {i, j}} {p, q}) = edgeContrib e := by
    intro e he i j hi hj hij heeq h0
    rcases hroot_spec e he with ⟨_, _, _, _, _, _, htpos, htlt1, _⟩
    have hnot_pq : ∀ x ∈ S, x ≠ p ∧ x ≠ q := fun x hx =>
      ⟨Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx), Finset.ne_of_mem_erase hx⟩
    have hor_i_ne : orient (a p) (a q) (a i) ≠ 0 :=
      hgen.1 p q i hpq (hnot_pq i hi).1.symm (hnot_pq i hi).2.symm
    have hor_j_ne : orient (a p) (a q) (a j) ≠ 0 :=
      hgen.1 p q j hpq (hnot_pq j hj).1.symm (hnot_pq j hj).2.symm
    simp only [edgeContrib, heeq]
    by_cases hbeq : bitOf r (a i - a p) = bitOf r (a j - a p)
    · -- Same side of `pq`, so `{{p, q}, {i, j}} ∉ properCrossings a`!
      have hnot_cr : ({{p, q}, {i, j}} : Finset (Finset (Fin 10))) ∉ properCrossings a := by
        intro hmem
        rcases mem_properCrossings_iff.mp hmem with ⟨_, p1, q1, i1, j1, hcard4_1, hX1, hseg1⟩
        -- Either `{p, q} = {p1, q1}` and `{i, j} = {i1, j1}` or swapped; in either case `SegCross (a p) (a q) (a i) (a j)`!
        have hseg_pqij : SegCross (a p) (a q) (a i) (a j) := by
          have hpq_mem : ({p, q} : Finset (Fin 10)) ∈ ({{p1, q1}, {i1, j1}} : Finset (Finset (Fin 10))) :=
            hX1 ▸ by simp
          have hij_mem : ({i, j} : Finset (Fin 10)) ∈ ({{p1, q1}, {i1, j1}} : Finset (Finset (Fin 10))) :=
            hX1 ▸ by simp
          have hpair_seg : ∀ u v x y : Fin 10, ({u, v} : Finset (Fin 10)) = {x, y} →
              ∀ a1 b1 : Pt, SegCross (a x) (a y) a1 b1 → SegCross (a u) (a v) a1 b1 := by
            intro u v x y heq' a1 b1 hs
            have hu : u ∈ ({x, y} : Finset (Fin 10)) := heq' ▸ by simp
            have hv : v ∈ ({x, y} : Finset (Fin 10)) := heq' ▸ by simp
            have hxy_ne : x ≠ y := by
              intro h; subst h
              have := det2_ne_zero_of_segCross hs; simp [det2] at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
            rcases hu with h1 | h1 <;> rcases hv with h2 | h2
            · exfalso
              have hmemy : y ∈ ({x} : Finset (Fin 10)) := by
                have hy2 : y ∈ ({x, y} : Finset (Fin 10)) := by simp
                rw [← heq', h1, h2, Finset.pair_eq_singleton] at hy2
                exact hy2
              exact hxy_ne (Finset.mem_singleton.mp hmemy).symm
            · rw [h1, h2]; exact hs
            · rw [h1, h2]; exact segCross_symm_left hs
            · exfalso
              have hmemx : x ∈ ({y} : Finset (Fin 10)) := by
                have hx2 : x ∈ ({x, y} : Finset (Fin 10)) := by simp
                rw [← heq', h1, h2, Finset.pair_eq_singleton] at hx2
                exact hx2
              exact hxy_ne (Finset.mem_singleton.mp hmemx)
          have hne_pq_ij : ({p, q} : Finset (Fin 10)) ≠ {i, j} := by
            intro h; have hp_in : p ∈ ({i, j} : Finset (Fin 10)) := h ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in
            rcases hp_in with h1 | h2
            · exact (hnot_pq i hi).1 h1.symm
            · exact (hnot_pq j hj).1 h2.symm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hpq_mem hij_mem
          rcases hpq_mem with hp1 | hp2
          · rcases hij_mem with hi1 | hi2
            · exact (hne_pq_ij (hp1.trans hi1.symm)).elim
            · exact segCross_symm (hpair_seg i j i1 j1 hi2 (a p) (a q)
                (segCross_symm (hpair_seg p q p1 q1 hp1 (a i1) (a j1) hseg1)))
          · rcases hij_mem with hi1 | hi2
            · exact segCross_symm (hpair_seg i j p1 q1 hi1 (a p) (a q)
                (segCross_symm (hpair_seg p q i1 j1 hp2 (a p1) (a q1) (segCross_symm hseg1))))
            · exact (hne_pq_ij (hp2.trans hi2.symm)).elim
        have hmul := hseg_pqij.1
        rcases lt_or_gt_of_ne hor_i_ne with hi_neg | hi_pos
        · have hj_pos : 0 < orient (a p) (a q) (a j) := by nlinarith
          have hbi : bitOf r (a i - a p) = false := by
            change decide (0 < orient (a p) (a q) (a i)) = false
            simp [show ¬ (0 < orient (a p) (a q) (a i)) by linarith]
          have hbj : bitOf r (a j - a p) = true := by
            change decide (0 < orient (a p) (a q) (a j)) = true
            simp [hj_pos]
          rw [hbi, hbj] at hbeq; simp at hbeq
        · have hj_neg : orient (a p) (a q) (a j) < 0 := by nlinarith
          have hbi : bitOf r (a i - a p) = true := by
            change decide (0 < orient (a p) (a q) (a i)) = true
            simp [hi_pos]
          have hbj : bitOf r (a j - a p) = false := by
            change decide (0 < orient (a p) (a q) (a j)) = false
            simp [show ¬ (0 < orient (a p) (a q) (a j)) by linarith]
          rw [hbi, hbj] at hbeq; simp at hbeq
      simp [hbeq, hnot_cr]
    · -- Opposite sides of `pq`, so `{{p, q}, {i, j}} ∈ properCrossings a`!
      have hcr_in : ({{p, q}, {i, j}} : Finset (Finset (Fin 10))) ∈ properCrossings a := by
        -- Prove `SegCross (a p) (a q) (a i) (a j)` from opposite signs + root in `(0, 1)`.
        have hor_opp : orient (a p) (a q) (a i) * orient (a p) (a q) (a j) < 0 := by
          rcases lt_or_gt_of_ne hor_i_ne with hi_neg | hi_pos
          · have hj_pos : 0 < orient (a p) (a q) (a j) := by
              by_contra hle
              have hbi : bitOf r (a i - a p) = false := by
                change decide (0 < orient (a p) (a q) (a i)) = false
                simp [show ¬ (0 < orient (a p) (a q) (a i)) by linarith]
              have hbj : bitOf r (a j - a p) = false := by
                change decide (0 < orient (a p) (a q) (a j)) = false
                simp [hle]
              exact hbeq (hbi.trans hbj.symm)
            nlinarith
          · have hj_neg : orient (a p) (a q) (a j) < 0 := by
              by_contra hge
              have hjp : 0 < orient (a p) (a q) (a j) := lt_of_le_of_ne (not_lt.mp hge) hor_j_ne.symm
              have hbi : bitOf r (a i - a p) = true := by
                change decide (0 < orient (a p) (a q) (a i)) = true
                simp [hi_pos]
              have hbj : bitOf r (a j - a p) = true := by
                change decide (0 < orient (a p) (a q) (a j)) = true
                simp [hjp]
              exact hbeq (hbi.trans hbj.symm)
            nlinarith
        have hslope_ne : segPairDet a p q i j 1 - segPairDet a p q i j 0 ≠ 0 := by
          rw [segPairDet_slope]
          have hs1 : (if 0 < orient (a p) (a q) (a i) then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
          have hs2 : (if 0 < orient (a p) (a q) (a j) then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
          have hdiff : orient (a p) (a q) (a i) - orient (a p) (a q) (a j) ≠ 0 := by
            intro h0; have : orient (a p) (a q) (a i) = orient (a p) (a q) (a j) := sub_eq_zero.mp h0
            rw [this] at hor_opp; nlinarith [sq_nonneg (orient (a p) (a q) (a j))]
          exact mul_ne_zero (mul_ne_zero hs1 hs2) hdiff
        have haff := segPairDet_affine a p q i j
        have hprod01 : segPairDet a p q i j 0 * segPairDet a p q i j 1 < 0 := by
          have h0e : segPairDet a p q i j 0 = -rootTime e * (segPairDet a p q i j 1 - segPairDet a p q i j 0) := by
            have := haff (rootTime e); rw [h0] at this; linarith
          have h1e : segPairDet a p q i j 1 = (1 - rootTime e) * (segPairDet a p q i j 1 - segPairDet a p q i j 0) := by
            have := haff (rootTime e); rw [h0] at this; linarith
          have hsq : 0 < (segPairDet a p q i j 1 - segPairDet a p q i j 0) ^ 2 := sq_pos_of_ne_zero hslope_ne
          have htm : 0 < rootTime e * (1 - rootTime e) := mul_pos htpos (by linarith)
          have hfac : segPairDet a p q i j 0 * segPairDet a p q i j 1 =
              -(rootTime e * (1 - rootTime e)) * (segPairDet a p q i j 1 - segPairDet a p q i j 0) ^ 2 := by
            calc segPairDet a p q i j 0 * segPairDet a p q i j 1
                = (-rootTime e * (segPairDet a p q i j 1 - segPairDet a p q i j 0)) *
                  ((1 - rootTime e) * (segPairDet a p q i j 1 - segPairDet a p q i j 0)) :=
                  congrArg₂ (· * ·) h0e h1e
              _ = -(rootTime e * (1 - rootTime e)) *
                  (segPairDet a p q i j 1 - segPairDet a p q i j 0) ^ 2 := by ring
          rw [hfac]
          nlinarith
        have hprod_ij : orient (a i) (a j) (a p) * orient (a i) (a j) (a q) < 0 := by
          have hs_sq : ((if 0 < orient (a p) (a q) (a i) then (1 : ℝ) else -1) *
              (if 0 < orient (a p) (a q) (a j) then (1 : ℝ) else -1)) ^ 2 = 1 := by
            split_ifs <;> norm_num
          have h0_eq : segPairDet a p q i j 0 =
              (if 0 < orient (a p) (a q) (a i) then (1 : ℝ) else -1) *
              (if 0 < orient (a p) (a q) (a j) then (1 : ℝ) else -1) *
              orient (a i) (a j) (a p) := by
            have hrep : ∀ k, repRay (a q - a p) (a k - segPt a p q 0) =
                (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - a p) := by
              intro k; simp only [repRay, det2_segPt_const]
              simp only [segPt, sub_zero, one_smul, zero_smul, add_zero]
              split_ifs <;> simp
            rw [segPairDet, hrep i, hrep j, det2_smul_left, det2_smul_right]
            have : det2 (a i - a p) (a j - a p) = orient (a i) (a j) (a p) := by
              simp [orient, det2]; ring
            rw [this]; ring
          have h1_eq : segPairDet a p q i j 1 =
              (if 0 < orient (a p) (a q) (a i) then (1 : ℝ) else -1) *
              (if 0 < orient (a p) (a q) (a j) then (1 : ℝ) else -1) *
              orient (a i) (a j) (a q) := by
            have hrep : ∀ k, repRay (a q - a p) (a k - segPt a p q 1) =
                (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - a q) := by
              intro k; simp only [repRay, det2_segPt_const]
              simp only [segPt, sub_self, zero_smul, one_smul, zero_add]
              split_ifs <;> simp
            rw [segPairDet, hrep i, hrep j, det2_smul_left, det2_smul_right]
            have : det2 (a i - a q) (a j - a q) = orient (a i) (a j) (a q) := by
              simp [orient, det2]; ring
            rw [this]; ring
          rw [h0_eq, h1_eq] at hprod01
          nlinarith
        have hdisj_pq : Disjoint ({p, q} : Finset (Fin 10)) {i, j} := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          rcases hx2 with rfl | rfl
          · rcases hnot_pq x hi with ⟨h1, h2⟩; rcases hx1 with h | h <;> contradiction
          · rcases hnot_pq x hj with ⟨h1, h2⟩; rcases hx1 with h | h <;> contradiction
        have hcard4 : ({p, q, i, j} : Finset (Fin 10)).card = 4 := by
          have hun : ({p, q, i, j} : Finset (Fin 10)) = ({p, q} : Finset (Fin 10)) ∪ {i, j} := by
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
            constructor
            · rintro (h | h | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr h)
            · rintro ((h | h) | (h | h))
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr h))
          rw [hun, Finset.card_union_of_disjoint hdisj_pq, Finset.card_pair hpq, Finset.card_pair hij]
        have hne_pair : ({p, q} : Finset (Fin 10)) ≠ {i, j} := by
          intro h; exact Finset.disjoint_left.mp hdisj_pq (Finset.mem_insert_self p {q}) (by rw [← h]; simp)
        rw [mem_properCrossings_iff]
        exact ⟨Finset.card_pair hne_pair, p, q, i, j, hcard4, rfl, ⟨hor_opp, hprod_ij⟩⟩
      simp [hbeq, hcr_in]
  -- Telescoping induction on a suffix `M` of `Lcrit` covering all roots in `[tLo, 1]`.
  have htele : ∀ (M : List (Finset (Fin 10))) (tLo : ℝ),
      0 ≤ tLo → tLo ≤ 1 →
      (∀ e ∈ M, e ∈ critEdges ∧ tLo < rootTime e) →
      M.Pairwise (fun e1 e2 => rootTime e1 < rootTime e2) →
      (∀ u ∈ S, ∀ w ∈ S, u ≠ w → ∀ t, tLo ≤ t → t ≤ 1 → segPairDet a p q u w t = 0 →
        ({u, w} : Finset (Fin 10)) ∈ M) →
      F (angularWord r (fun u => a u - segPt a p q 1) S) -
      F (angularWord r (fun u => a u - segPt a p q tLo) S) =
        (M.map edgeContrib).sum := by
    intro M
    induction M with
    | nil =>
      intro tLo htLo0 htLo1 _ _ hcov
      simp only [List.map_nil, List.sum_nil]
      -- No roots in `[tLo, 1]`, so `angularWord` at `1` equals `angularWord` at `tLo`!
      have hno : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → ∀ t, tLo ≤ t → t ≤ 1 → segPairDet a p q u w t ≠ 0 := by
        intro u hu w hw huw t h1 h2 h0
        have := hcov u hu w hw huw t h1 h2 h0
        simp at this
      have hsep_tLo : ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
          det2 (a u - segPt a p q tLo) (a w - segPt a p q tLo) ≠ 0 := by
        intro u hu w hw huw h0
        apply hno u hu w hw huw tLo le_rfl htLo1
        have hrep : ∀ k, repRay (a q - a p) (a k - segPt a p q tLo) =
            (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - segPt a p q tLo) := by
          intro k; simp only [repRay, det2_segPt_const]; split_ifs <;> simp
        rw [segPairDet, hrep u, hrep w, det2_smul_left, det2_smul_right, h0, mul_zero, mul_zero]
      have hsep_1 : ∀ u ∈ S, ∀ w ∈ S, u ≠ w →
          det2 (a u - segPt a p q 1) (a w - segPt a p q 1) ≠ 0 := by
        intro u hu w hw huw
        simpa [segPt] using hsep1 u hu w hw huw
      have hsort_eq : sortedByRay r (fun u => a u - segPt a p q 1) S =
          sortedByRay r (fun u => a u - segPt a p q tLo) S := by
        have hspecLo := sortedByRay_spec (hr_all tLo) hsep_tLo
        apply sortedByRay_eq_of_pairwise (hr_all 1) hsep_1 hspecLo.2.1
        refine List.pairwise_iff_getElem.mpr fun a1 b1 ha1 hb1 hab => ?_
        have hLo := List.pairwise_iff_getElem.mp hspecLo.2.2 a1 b1 ha1 hb1 hab
        have huS : (sortedByRay r (fun u => a u - segPt a p q tLo) S)[a1] ∈ S := by
          have h1 : _ ∈ (sortedByRay r (fun u => a u - segPt a p q tLo) S).toFinset :=
            List.mem_toFinset.mpr (List.getElem_mem ha1)
          rwa [hspecLo.2.1] at h1
        have hwS : (sortedByRay r (fun u => a u - segPt a p q tLo) S)[b1] ∈ S := by
          have h1 : _ ∈ (sortedByRay r (fun u => a u - segPt a p q tLo) S).toFinset :=
            List.mem_toFinset.mpr (List.getElem_mem hb1)
          rwa [hspecLo.2.1] at h1
        have huw : (sortedByRay r (fun u => a u - segPt a p q tLo) S)[a1] ≠
            (sortedByRay r (fun u => a u - segPt a p q tLo) S)[b1] := fun heq =>
          rayLt_irrefl r _ (heq ▸ hLo)
        exact (affine_same_sign_of_no_root (segPairDet_affine a p q _ _) htLo1
          (hno _ huS _ hwS huw)).mp hLo
      have hword_eq : angularWord r (fun u => a u - segPt a p q 1) S =
          angularWord r (fun u => a u - segPt a p q tLo) S := by
        simp only [angularWord, hsort_eq, r, bitOf_segPt_const]
      rw [hword_eq, sub_self]
    | cons e0 tail ih =>
      intro tLo htLo0 htLo1 hM hpw hcov
      have he0_mem : e0 ∈ critEdges := (hM e0 (by simp)).1
      have htLo_lt : tLo < rootTime e0 := (hM e0 (by simp)).2
      rcases hroot_spec e0 he0_mem with ⟨i, hi, j, hj, hij, he0_eq, ht0_pos, ht0_lt1, h0_ij⟩
      -- Choose `mid` strictly between `rootTime e0` and all roots in `tail` (and `≤ 1`).
      let tNext : ℝ := match tail with
        | [] => 1
        | e1 :: _ => rootTime e1
      have htNext_gt : rootTime e0 < tNext := by
        cases tail with
        | nil => exact ht0_lt1
        | cons e1 _ => exact (List.pairwise_cons.mp hpw).1 e1 (by simp)
      have htNext_le1 : tNext ≤ 1 := by
        cases tail with
        | nil => exact le_rfl
        | cons e1 _ =>
          rcases hroot_spec e1 (hM e1 (by simp)).1 with ⟨_, _, _, _, _, _, _, hlt1, _⟩
          exact le_of_lt hlt1
      have htNext_le_tail : ∀ e ∈ tail, tNext ≤ rootTime e := by
        intro e he
        cases tail with
        | nil => simp at he
        | cons e1 rest =>
          rcases List.mem_cons.mp he with rfl | hrest
          · exact le_rfl
          · exact le_of_lt ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 e hrest)
      set mid := (rootTime e0 + tNext) / 2
      have hmid_gt : rootTime e0 < mid := by simp only [mid]; linarith
      have hmid_lt : mid < tNext := by simp only [mid]; linarith
      have hmid_le1 : mid ≤ 1 := by linarith
      have hmid_ge0 : 0 ≤ mid := by linarith
      -- Step A: single crossing across `rootTime e0` on `[tLo, mid]`.
      have hstep := segment_step_crossing hF hgen hpq htLo0 htLo_lt hmid_gt hmid_le1
        hi hj hij h0_ij (by
          intro u hu w hw huw t ht1 ht2 h0
          have huw_in : ({u, w} : Finset (Fin 10)) ∈ e0 :: tail :=
            hcov u hu w hw huw t ht1 (le_trans ht2 hmid_le1) h0
          have hrt_eq := (hroot_cover u hu w hw huw t (le_trans htLo0 ht1)
            (le_trans ht2 hmid_le1) h0).2
          rcases List.mem_cons.mp huw_in with h1 | htail
          · exact ⟨h1.trans he0_eq, hrt_eq.symm.trans (congrArg rootTime h1)⟩
          · have hge := htNext_le_tail {u, w} htail
            linarith)
      -- Step B: induction hypothesis on `tail` over `[mid, 1]`.
      have hih := ih mid hmid_ge0 hmid_le1
        (fun e he => ⟨(hM e (List.mem_cons_of_mem e0 he)).1,
          lt_of_lt_of_le hmid_lt (htNext_le_tail e he)⟩)
        (List.pairwise_cons.mp hpw).2
        (fun u hu w hw huw t ht1 ht2 h0 => by
          have huw_in : ({u, w} : Finset (Fin 10)) ∈ e0 :: tail :=
            hcov u hu w hw huw t (by linarith) ht2 h0
          have hrt_eq := (hroot_cover u hu w hw huw t (by linarith) ht2 h0).2
          rcases List.mem_cons.mp huw_in with h1 | htail
          · rw [h1] at hrt_eq; linarith
          · exact htail)
      rw [List.map_cons, List.sum_cons, ← hedgeContrib_eq e0 he0_mem i j hi hj hij he0_eq h0_ij]
      linarith
  -- Apply `htele` to `Lcrit` on `[0, 1]`!
  have hmain := htele Lcrit 0 le_rfl zero_le_one
    (fun e he => by
      have heC : e ∈ critEdges := by
        have h1 : e ∈ Lcrit.toFinset := List.mem_toFinset.mpr he
        rwa [hLto] at h1
      rcases hroot_spec e heC with ⟨_, _, _, _, _, _, htpos, _, _⟩
      exact ⟨heC, htpos⟩)
    hLpw
    (fun u hu w hw huw t ht0 ht1 h0 => by
      have hm := (hroot_cover u hu w hw huw t ht0 ht1 h0).1
      rw [← hLto, List.mem_toFinset] at hm
      exact hm)
  rw [hw0, hw1, hF (outWord a q p) (outWord_length hgen hpq.symm)] at hmain
  rw [hmain, ← List.sum_toFinset _ hLnd, hLto]
  -- Match `∑ e ∈ critEdges, edgeContrib e` with `∑ X ∈ crossings on {p, q}, crossingEdgeJump F a X {p, q}`!
  let crossOnPQ := (properCrossings a).filter (fun X => ({p, q} : Finset (Fin 10)) ∈ X)
  let pairToCross : Finset (Fin 10) → Finset (Finset (Fin 10)) := fun e => {{p, q}, e}
  -- Filter `critEdges` to those `e` with `pairToCross e ∈ properCrossings a`.
  let : DecidablePred (fun e => pairToCross e ∈ properCrossings a) := Classical.decPred _
  have hsum_filt : ∑ e ∈ critEdges, edgeContrib e =
      ∑ e ∈ critEdges.filter (fun e => pairToCross e ∈ properCrossings a),
        crossingEdgeJump F a (pairToCross e) {p, q} := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hc : pairToCross e ∈ properCrossings a <;> simp [edgeContrib, pairToCross, hc]
  rw [hsum_filt]
  refine Finset.sum_bij (fun e _ => pairToCross e) ?_ ?_ ?_ ?_
  · intro e he
    have he1 := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he1.2, by simp [pairToCross]⟩
  · intro e1 he1 e2 he2 heq
    have h1 := (Finset.mem_filter.mp he1).1
    have h2 := (Finset.mem_filter.mp he2).1
    have hne1 : e1 ≠ {p, q} := by
      have heS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h1).1).1
      intro h; subst h
      have hp_in : p ∈ S := heS (by simp)
      exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp_in) rfl
    have hne2 : e2 ≠ {p, q} := by
      have heS := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h2).1).1
      intro h; subst h
      have hp_in : p ∈ S := heS (by simp)
      exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp_in) rfl
    have hm : e1 ∈ ({{p, q}, e2} : Finset (Finset (Fin 10))) := by
      have h1' : e1 ∈ ({{p, q}, e1} : Finset (Finset (Fin 10))) := by simp
      have heq' : ({{p, q}, e1} : Finset (Finset (Fin 10))) = {{p, q}, e2} := heq
      rwa [heq'] at h1'
    rcases Finset.mem_insert.mp hm with hcontra | hsing
    · exact (hne1 hcontra).elim
    · exact Finset.mem_singleton.mp hsing
  · intro X hX
    rcases Finset.mem_filter.mp hX with ⟨hXcr, hpqX⟩
    -- Write `X = {{p, q}, e}` with `e = {i, j} ⊆ S` and `SegCross (a p) (a q) (a i) (a j)`.
    have hXcard : X.card = 2 := (mem_properCrossings_iff.mp hXcr).1
    have hcard_er : (X.erase {p, q}).card = 1 := by rw [Finset.card_erase_of_mem hpqX, hXcard]
    rcases Finset.card_eq_one.mp hcard_er with ⟨e, he_er⟩
    have hX_eq : X = {{p, q}, e} := by
      rw [← Finset.insert_erase hpqX, he_er]
    have heX : e ∈ X := hX_eq ▸ by simp
    have he_ne_pq : e ≠ {p, q} := by
      intro h
      have : e ∈ X.erase {p, q} := he_er ▸ by simp
      exact (Finset.mem_erase.mp this).1 h
    have hX_props : (∀ f ∈ X, f.card = 2) ∧ (X : Set (Finset (Fin 10))).PairwiseDisjoint id := by
      rcases mem_properCrossings_iff.mp hXcr with ⟨_, p1, q1, i1, j1, hcard4_1, hX1, _⟩
      have hp1q1 : p1 ≠ q1 := by
        intro h; subst h
        have hsub : ({p1, p1, i1, j1} : Finset (Fin 10)) ⊆ {p1, i1, j1} := by intro x hx; simp at hx ⊢; exact hx
        have := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
        omega
      have hi1j1 : i1 ≠ j1 := by
        intro h; subst h
        have hsub : ({p1, q1, i1, i1} : Finset (Fin 10)) ⊆ {p1, q1, i1} := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inr rfl)
        have := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
        omega
      have hdisj12 : Disjoint ({p1, q1} : Finset (Fin 10)) {i1, j1} := by
        have hun : ({p1, q1, i1, j1} : Finset (Fin 10)) = ({p1, q1} : Finset (Fin 10)) ∪ {i1, j1} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
          constructor
          · rintro (h | h | h | h)
            · exact Or.inl (Or.inl h)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h)
          · rintro ((h | h) | (h | h))
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inr (Or.inr h))
        have hle := Finset.card_union_add_card_inter ({p1, q1} : Finset (Fin 10)) {i1, j1}
        rw [← hun, hcard4_1, Finset.card_pair hp1q1, Finset.card_pair hi1j1] at hle
        exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
      refine ⟨fun f hf => ?_, fun f1 hf1 f2 hf2 hne => ?_⟩
      · rw [hX1] at hf
        rcases Finset.mem_insert.mp hf with rfl | h2
        · exact Finset.card_pair hp1q1
        · rw [Finset.mem_singleton.mp h2]; exact Finset.card_pair hi1j1
      · rw [Finset.mem_coe, hX1] at hf1 hf2
        rcases Finset.mem_insert.mp hf1 with rfl | h1 <;> rcases Finset.mem_insert.mp hf2 with rfl | h2
        · exact (hne rfl).elim
        · rw [Finset.mem_singleton.mp h2]; exact hdisj12
        · rw [Finset.mem_singleton.mp h1]; exact hdisj12.symm
        · rw [Finset.mem_singleton.mp h1, Finset.mem_singleton.mp h2] at hne; exact (hne rfl).elim
    have he_card2 : e.card = 2 := hX_props.1 e heX
    rcases Finset.card_eq_two.mp he_card2 with ⟨i, j, hij, he_eq⟩
    have hdisj_e : Disjoint ({p, q} : Finset (Fin 10)) e :=
      hX_props.2 hpqX heX he_ne_pq.symm
    have hnot_pq_e : ∀ x ∈ e, x ≠ p ∧ x ≠ q := fun x hx =>
      ⟨fun h => Finset.disjoint_left.mp hdisj_e (by rw [h]; simp) hx,
       fun h => Finset.disjoint_left.mp hdisj_e (by rw [h]; simp) hx⟩
    have hiS : i ∈ S := by
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
      have h := hnot_pq_e i (by rw [he_eq]; simp)
      exact ⟨h.2, h.1⟩
    have hjS : j ∈ S := by
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
      have h := hnot_pq_e j (by rw [he_eq]; simp)
      exact ⟨h.2, h.1⟩
    -- `SegCross (a p) (a q) (a i) (a j)` holds, so `segPairDet a p q i j` has a root in `(0, 1)`!
    have hseg_pqij : SegCross (a p) (a q) (a i) (a j) := by
      rcases mem_properCrossings_iff.mp hXcr with ⟨_, p1, q1, i1, j1, _, hX1, hseg1⟩
      have hpair_seg : ∀ u v x y : Fin 10, ({u, v} : Finset (Fin 10)) = {x, y} →
          ∀ a1 b1 : Pt, SegCross (a x) (a y) a1 b1 → SegCross (a u) (a v) a1 b1 := by
        intro u v x y heq' a1 b1 hs
        have hu : u ∈ ({x, y} : Finset (Fin 10)) := heq' ▸ by simp
        have hv : v ∈ ({x, y} : Finset (Fin 10)) := heq' ▸ by simp
        have hxy_ne : x ≠ y := by
          intro h; subst h
          have := det2_ne_zero_of_segCross hs; simp [det2] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with h1 | h1 <;> rcases hv with h2 | h2
        · exfalso
          have hmemy : y ∈ ({x} : Finset (Fin 10)) := by
            have hy2 : y ∈ ({x, y} : Finset (Fin 10)) := by simp
            rw [← heq', h1, h2, Finset.pair_eq_singleton] at hy2
            exact hy2
          exact hxy_ne (Finset.mem_singleton.mp hmemy).symm
        · rw [h1, h2]; exact hs
        · rw [h1, h2]; exact segCross_symm_left hs
        · exfalso
          have hmemx : x ∈ ({y} : Finset (Fin 10)) := by
            have hx2 : x ∈ ({x, y} : Finset (Fin 10)) := by simp
            rw [← heq', h1, h2, Finset.pair_eq_singleton] at hx2
            exact hx2
          exact hxy_ne (Finset.mem_singleton.mp hmemx)
      have hpq_mem : ({p, q} : Finset (Fin 10)) ∈ ({{p1, q1}, {i1, j1}} : Finset (Finset (Fin 10))) :=
        hX1 ▸ hpqX
      have hij_mem : ({i, j} : Finset (Fin 10)) ∈ ({{p1, q1}, {i1, j1}} : Finset (Finset (Fin 10))) :=
        hX1 ▸ he_eq ▸ heX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpq_mem hij_mem
      rcases hpq_mem with hp1 | hp2
      · rcases hij_mem with hi1 | hi2
        · exact (he_ne_pq (he_eq.trans (hi1.trans hp1.symm))).elim
        · exact segCross_symm (hpair_seg i j i1 j1 hi2 (a p) (a q)
            (segCross_symm (hpair_seg p q p1 q1 hp1 (a i1) (a j1) hseg1)))
      · rcases hij_mem with hi1 | hi2
        · exact segCross_symm (hpair_seg i j p1 q1 hi1 (a p) (a q)
            (segCross_symm (hpair_seg p q i1 j1 hp2 (a p1) (a q1) (segCross_symm hseg1))))
        · exact (he_ne_pq (he_eq.trans (hi2.trans hp2.symm))).elim
    set t_cr := orient (a i) (a j) (a p) / det2 (a q - a p) (a j - a i)
    have ht_pos : 0 < t_cr := by
      have hdiff : det2 (a q - a p) (a j - a i) = orient (a i) (a j) (a p) - orient (a i) (a j) (a q) :=
        (orient_sub_orient (a p) (a q) (a i) (a j)).symm
      rw [show t_cr = orient (a i) (a j) (a p) / (orient (a i) (a j) (a p) - orient (a i) (a j) (a q))
        by simp only [t_cr, hdiff]]
      have hmul : orient (a i) (a j) (a p) * (orient (a i) (a j) (a p) - orient (a i) (a j) (a q)) > 0 := by
        nlinarith [hseg_pqij.2, sq_nonneg (orient (a i) (a j) (a p))]
      exact div_pos_iff.mpr (by
        rcases mul_pos_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩)
    have ht_lt1 : t_cr < 1 := by
      have hdiff : det2 (a q - a p) (a j - a i) = orient (a i) (a j) (a p) - orient (a i) (a j) (a q) :=
        (orient_sub_orient (a p) (a q) (a i) (a j)).symm
      have hne := det2_ne_zero_of_segCross hseg_pqij
      have hsub : 1 - t_cr = (-orient (a i) (a j) (a q)) / (orient (a i) (a j) (a p) - orient (a i) (a j) (a q)) := by
        simp only [t_cr, hdiff]
        have hab : orient (a i) (a j) (a p) - orient (a i) (a j) (a q) ≠ 0 := hdiff ▸ hne
        field_simp [hab]; ring
      have hmul : (-orient (a i) (a j) (a q)) * (orient (a i) (a j) (a p) - orient (a i) (a j) (a q)) > 0 := by
        nlinarith [hseg_pqij.2, sq_nonneg (orient (a i) (a j) (a q))]
      have hpos : 0 < 1 - t_cr := by
        rw [hsub]
        exact div_pos_iff.mpr (by
          rcases mul_pos_iff.mp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨h1, h2⟩)
      linarith
    have hpt_cr : segPt a p q t_cr = crossPt (a p) (a q) (a i) (a j) := by
      simp [segPt, crossPt, t_cr]
      ext c; simp [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
    have hdet0_cr : segPairDet a p q i j t_cr = 0 := by
      have hor_cr : orient (a i) (a j) (segPt a p q t_cr) = 0 := by
        rw [hpt_cr]; exact orient_crossPt_right (det2_ne_zero_of_segCross hseg_pqij)
      have hrep : ∀ k, repRay (a q - a p) (a k - segPt a p q t_cr) =
          (if 0 < orient (a p) (a q) (a k) then (1 : ℝ) else -1) • (a k - segPt a p q t_cr) := by
        intro k; simp only [repRay, det2_segPt_const]; split_ifs <;> simp
      rw [segPairDet, hrep i, hrep j, det2_smul_left, det2_smul_right]
      have hd : det2 (a i - segPt a p q t_cr) (a j - segPt a p q t_cr) = 0 := by
        rw [orient_cyclic] at hor_cr
        exact hor_cr
      rw [hd, mul_zero, mul_zero]
    have he_crit : e ∈ critEdges := by
      rw [he_eq]
      exact (hroot_cover i hiS j hjS hij t_cr (le_of_lt ht_pos) (le_of_lt ht_lt1) hdet0_cr).1
    have hpair_mem : pairToCross e ∈ properCrossings a := by
      change ({{p, q}, e} : Finset (Finset (Fin 10))) ∈ properCrossings a
      rwa [← hX_eq]
    refine ⟨e, Finset.mem_filter.mpr ⟨he_crit, hpair_mem⟩, hX_eq.symm⟩
  · intro _ _; rfl

/-- **Lemma 2.1 (`lem:cancel`, Segment-cancellation identity)**:
For every generic 10-point drawing `a` in `ℝ^2` and every `F : List Bool → ℤ` satisfying
`F (flipWord s) = -F s` on 8-bit words,
`∑_{p : Fin 10} pointGain F (pointWord p) + ∑_{X ∈ properCrossings a} crossingGain F A_X B_X = 0`. -/
theorem lemma_segment_cancellation {F : List Bool → ℤ}
    (hF : ∀ s : List Bool, s.length = 8 → F (flipWord s) = -F s)
    {a : Fin 10 → Pt} (hgen : IsGeneric a) :
    (∑ p : Fin 10, pointGain F (pointWord a hgen p)) +
    (∑ X ∈ properCrossings a,
      crossingGain F (crossingSplit a hgen X).1 (crossingSplit a hgen X).2) = 0 := by
  -- Sum `segment_telescope` over all 45 unordered edges `e ∈ allEdges10`.
  have hedge_sum : ∀ e ∈ allEdges10,
      (-(∑ p ∈ e, ∑ q ∈ e.erase p, F (outWord a p q))) =
        ∑ X ∈ (properCrossings a).filter (fun X => e ∈ X), crossingEdgeJump F a X e := by
    intro e he
    have hc2 : e.card = 2 := (Finset.mem_powersetCard.mp he).2
    rcases Finset.card_eq_two.mp hc2 with ⟨p, q, hpq, rfl⟩
    have htele := segment_telescope hF hgen hpq
    rw [Finset.sum_pair hpq, Finset.erase_insert (by simp [hpq]), Finset.sum_singleton,
      Finset.pair_comm p q, Finset.erase_insert (by simp [hpq.symm]), Finset.sum_singleton]
    rw [Finset.pair_comm q p]
    linarith
  have htotal := Finset.sum_congr rfl hedge_sum
  -- Evaluate LHS: `-∑ e ∈ allEdges10, (F(out p q) + F(out q p)) = -∑ p, ∑ q ≠ p, F(out p q)`.
  have hlhs :
      ∑ e ∈ allEdges10, (-(∑ p ∈ e, ∑ q ∈ e.erase p, F (outWord a p q))) =
        -(∑ p : Fin 10, pointGain F (pointWord a hgen p)) := by
    rw [Finset.sum_neg_distrib]
    congr 1
    simp_rw [← sum_outWord_eq_pointGain a hgen F]
    -- Double-count ordered pairs `(p, q)` with `p ≠ q` by grouping by unordered edge `e = {p, q}`.
    have hpair_eq :
        ∑ p : Fin 10, ∑ q ∈ Finset.univ.erase p, F (outWord a p q) =
          ∑ p : Fin 10, ∑ q ∈ Finset.univ.erase p,
            ∑ e ∈ allEdges10, if e = {p, q} then F (outWord a p q) else 0 := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q hq => ?_
      have hmem : ({p, q} : Finset (Fin 10)) ∈ allEdges10 := by
        rw [allEdges10, Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, Finset.card_pair (Finset.ne_of_mem_erase hq).symm⟩
      rw [Finset.sum_ite_eq' allEdges10 {p, q} (fun _ => F (outWord a p q))]
      simp [hmem]
    rw [hpair_eq]
    have hswap1 :
        ∑ p : Fin 10, ∑ q ∈ Finset.univ.erase p,
          ∑ e ∈ allEdges10, (if e = {p, q} then F (outWord a p q) else 0) =
        ∑ p : Fin 10, ∑ e ∈ allEdges10,
          ∑ q ∈ Finset.univ.erase p, (if e = {p, q} then F (outWord a p q) else 0) :=
      Finset.sum_congr rfl fun p _ => Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    symm
    refine Finset.sum_congr rfl fun e he => by
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp he).2 with ⟨p0, q0, hpq0, rfl⟩
      rw [Finset.sum_pair hpq0, Finset.erase_insert (by simp [hpq0]), Finset.sum_singleton,
        Finset.pair_comm p0 q0, Finset.erase_insert (by simp [hpq0.symm]), Finset.sum_singleton]
      rw [Finset.pair_comm q0 p0]
      have hsum_inner : ∀ p : Fin 10,
          (∑ q ∈ Finset.univ.erase p, if ({p0, q0} : Finset (Fin 10)) = {p, q} then F (outWord a p q) else 0) =
            if p = p0 then F (outWord a p0 q0) else if p = q0 then F (outWord a q0 p0) else 0 := by
        intro p
        by_cases hp1 : p = p0
        · subst hp1
          have hcond : ∀ q ∈ Finset.univ.erase p,
              (if ({p, q0} : Finset (Fin 10)) = {p, q} then F (outWord a p q) else 0) =
              (if q = q0 then F (outWord a p q) else 0) := by
            intro q hq
            have hiff : ({p, q0} : Finset (Fin 10)) = {p, q} ↔ q = q0 := by
              constructor
              · intro heq
                have hm : q ∈ ({p, q0} : Finset (Fin 10)) := heq ▸ by simp
                rcases Finset.mem_insert.mp hm with h1 | h2
                · exact (Finset.ne_of_mem_erase hq h1).elim
                · exact Finset.mem_singleton.mp h2
              · rintro rfl; rfl
            simp [hiff]
          rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq']
          simp [hpq0.symm]
        · by_cases hp2 : p = q0
          · subst hp2
            have hcond : ∀ q ∈ Finset.univ.erase p,
                (if ({p0, p} : Finset (Fin 10)) = {p, q} then F (outWord a p q) else 0) =
                (if q = p0 then F (outWord a p q) else 0) := by
              intro q hq
              have hiff : ({p0, p} : Finset (Fin 10)) = {p, q} ↔ q = p0 := by
                constructor
                · intro heq
                  have hm : q ∈ ({p0, p} : Finset (Fin 10)) := heq ▸ by simp
                  rcases Finset.mem_insert.mp hm with h1 | h2
                  · exact h1
                  · exact (Finset.ne_of_mem_erase hq (Finset.mem_singleton.mp h2)).elim
                · rintro rfl; exact Finset.pair_comm q p
              simp [hiff]
            rw [Finset.sum_congr rfl hcond, Finset.sum_ite_eq']
            simp [hp1, hpq0]
          · simp only [hp1, hp2, ↓reduceIte]
            apply Finset.sum_eq_zero
            intro q _
            have hne : ({p0, q0} : Finset (Fin 10)) ≠ {p, q} := by
              intro heq
              have hm : p ∈ ({p0, q0} : Finset (Fin 10)) := heq ▸ by simp
              rcases Finset.mem_insert.mp hm with h1 | h2
              · exact hp1 h1
              · exact hp2 (Finset.mem_singleton.mp h2)
            simp [hne]
      rw [Finset.sum_congr rfl fun p _ => hsum_inner p]
      -- Simplify the nested `if` over `Finset.univ` cleanly.
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p0)]
      simp only [↓reduceIte]
      congr 1
      have hcond2 : ∀ p ∈ Finset.univ.erase p0,
          (if p = p0 then F (outWord a p0 q0) else if p = q0 then F (outWord a q0 p0) else 0) =
          (if p = q0 then F (outWord a q0 p0) else 0) := by
        intro p hp; simp [Finset.ne_of_mem_erase hp]
      rw [Finset.sum_congr rfl hcond2, Finset.sum_ite_eq']
      simp [hpq0.symm]
  -- Evaluate RHS: swap sum over `e ∈ allEdges10` and `X ∈ properCrossings a`!
  have hrhs :
      ∑ e ∈ allEdges10, ∑ X ∈ (properCrossings a).filter (fun X => e ∈ X),
          crossingEdgeJump F a X e =
        ∑ X ∈ properCrossings a,
          crossingGain F (crossingSplit a hgen X).1 (crossingSplit a hgen X).2 := by
    calc
      ∑ e ∈ allEdges10, ∑ X ∈ (properCrossings a).filter (fun X => e ∈ X),
          crossingEdgeJump F a X e
        = ∑ e ∈ allEdges10, ∑ X ∈ properCrossings a,
            if e ∈ X then crossingEdgeJump F a X e else 0 := by
          refine Finset.sum_congr rfl fun e _ => Finset.sum_filter ..
      _ = ∑ X ∈ properCrossings a, ∑ e ∈ allEdges10,
            if e ∈ X then crossingEdgeJump F a X e else 0 := Finset.sum_comm
      _ = ∑ X ∈ properCrossings a, ∑ e ∈ X, crossingEdgeJump F a X e := by
          refine Finset.sum_congr rfl fun X hX => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext e
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          intro heX
          rw [allEdges10, Finset.mem_powersetCard]
          refine ⟨Finset.subset_univ _, ?_⟩
          rcases mem_properCrossings_iff.mp hX with ⟨_, p1, q1, i1, j1, hcard4_1, hX1, _⟩
          have hp1q1 : p1 ≠ q1 := by
            intro h; subst h
            have hsub : ({p1, p1, i1, j1} : Finset (Fin 10)) ⊆ {p1, i1, j1} := by intro x hx; simp at hx ⊢; exact hx
            have := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
            omega
          have hi1j1 : i1 ≠ j1 := by
            intro h; subst h
            have hsub : ({p1, q1, i1, i1} : Finset (Fin 10)) ⊆ {p1, q1, i1} := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
              rcases hx with rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inr rfl)
            have := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))
            omega
          rw [hX1] at heX
          rcases Finset.mem_insert.mp heX with rfl | h2
          · exact Finset.card_pair hp1q1
          · rw [Finset.mem_singleton.mp h2]; exact Finset.card_pair hi1j1
      _ = ∑ X ∈ properCrossings a,
            crossingGain F (crossingSplit a hgen X).1 (crossingSplit a hgen X).2 :=
          Finset.sum_congr rfl fun X hX => sum_crossingEdgeJump_eq_crossingGain hF hgen hX
  rw [hlhs, hrhs] at htotal
  linarith

end SierksmaTv42
