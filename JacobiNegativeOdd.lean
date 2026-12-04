module

public import JacobiNegativeInnerRoots

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option backward.isDefEq.respectTransparency false

@[expose] public section

namespace JacobiNegativeGap

open Polynomial JacobiProjective JacobiDiagonalControls

private theorem reciprocal_linear {r : ℝ} (hr : r ≠ 0) :
    X-C r = C (-r)*(1+C (-(1/r))*X) := by
  have h : (-r)*(-(1/r)) = 1 := by field_simp [hr]
  calc
    _ = C (-r)+C ((-r)*(-(1/r)))*X := by rw [h]; simp [sub_eq_add_neg, add_comm]
    _ = _ := by rw [map_mul]; ring

/-- A simple split polynomial with one positive root has the normalized
reciprocal factorization indexed by its negative nodes. -/
theorem reciprocal_factorization_of_one_positive {p : ℝ[X]}
    (hs : p.Splits) (hn : p.roots.Nodup) (hzero : (0 : ℝ) ∉ p.roots)
    (hone : p.roots.countP (0 < ·) = 1) :
    ∃ z : ℝ, z ∈ p.roots ∧ 0 < z ∧ (negativeNodes p).card+1 = p.natDegree ∧
      p = C (p.eval 0)*(1-C (1/z)*X)*∏ r ∈ negativeNodes p, (1+C (-(1/r))*X) := by
  classical
  let R := negativeNodes p
  have hcp : (p.roots.filter (0 < ·)).card = 1 := by
    simpa only [Multiset.countP_eq_card_filter] using hone
  obtain ⟨z,hz⟩ := Multiset.card_eq_one.mp hcp
  have hzmem : z ∈ p.roots ∧ 0 < z := by
    apply Multiset.mem_filter.mp
    rw [hz]
    simp
  have hRval : R.val = p.roots.filter (· < 0) := by
    change (p.roots.toFinset.filter (· < 0)).val = _
    rw [Finset.filter_val, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hn]
  have hnegative : p.roots.filter (fun r => ¬ 0 < r) = p.roots.filter (· < 0) := by
    apply Multiset.filter_congr
    intro r hr
    refine ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (fun he => hzero (he ▸ hr)),
      fun h => not_lt_of_ge h.le⟩
  have hroots : p.roots = ({z} : Multiset ℝ)+R.val := by
    rw [hRval, ← hnegative, ← hz]
    exact (Multiset.filter_add_not _ _).symm
  have hcard : R.card+1 = p.natDegree := by
    have hc := congrArg Multiset.card hroots
    rw [Multiset.card_add, Multiset.card_singleton, ← hs.natDegree_eq_card_roots] at hc
    change p.natDegree = 1+R.card at hc
    omega
  have hp : p = C p.leadingCoeff*(X-C z)*∏ r ∈ R, (X-C r) := by
    calc
      _ = C p.leadingCoeff*(p.roots.map (X-C ·)).prod := hs.eq_prod_roots
      _ = _ := by
        rw [hroots, Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton]
        exact (mul_assoc _ _ _).symm
  have hpz : X-C z = C (-z)*(1-C (1/z)*X) := by
    simpa only [map_neg, neg_mul, ← sub_eq_add_neg] using reciprocal_linear hzmem.2.ne'
  have hneg : (∏ r ∈ R, (X-C r)) = C (∏ r ∈ R, -r)*∏ r ∈ R, (1+C (-(1/r))*X) := by
    calc
      _ = ∏ r ∈ R, C (-r)*(1+C (-(1/r))*X) := by
        refine Finset.prod_congr rfl fun r hr => reciprocal_linear (Finset.mem_filter.mp hr).2.ne
      _ = _ := by rw [Finset.prod_mul_distrib, map_prod]
  let a := p.leadingCoeff*(-z)*(∏ r ∈ R, -r)
  have hf : p = C a*(1-C (1/z)*X)*∏ r ∈ R, (1+C (-(1/r))*X) := by
    calc
      _ = C p.leadingCoeff*(X-C z)*∏ r ∈ R, (X-C r) := hp
      _ = _ := by rw [hpz,hneg]; dsimp [a]; simp only [map_mul]; ring
  have haval : p.eval 0 = a := by
    have h := congrArg (Polynomial.eval 0) hf
    simpa [eval_prod] using h
  exact ⟨z,hzmem.1,hzmem.2,hcard,haval.symm ▸ hf⟩

/-- The largest old negative node selects the largest normalized reciprocal. -/
theorem max_negative_reciprocal {p : ℝ[X]} (hR : (negativeNodes p).Nonempty) :
    let R := negativeNodes p
    let i := R.max' hR
    let s : ℝ → ℝ := fun r => -(1/r)
    i ∈ R ∧ 0 < s i ∧ -(1/s i) = i ∧ (∀ r ∈ R, r ≠ i → s r < s i) := by
  let R := negativeNodes p
  let i := R.max' hR
  let s : ℝ → ℝ := fun r => -(1/r)
  have hi : i ∈ R := R.max'_mem hR
  have hi0 : i < 0 := (Finset.mem_filter.mp hi).2
  have hsi : 0 < s i := neg_pos.mpr (one_div_neg.mpr hi0)
  refine ⟨hi,hsi,?_,?_⟩
  · dsimp [s]
    field_simp [hi0.ne]
  · intro r hr hri
    have hr0 := (Finset.mem_filter.mp hr).2
    have hlt : r < i := lt_of_le_of_ne (R.le_max' r hr) hri
    change -(1/r) < -(1/i)
    rw [← div_neg, ← div_neg]
    exact one_div_lt_one_div_of_lt (neg_pos.mpr hi0) (neg_lt_neg hlt)

/-- At an odd source rank at least three, the simple one-positive root state
implies the simple all-negative state at the next rank. -/
theorem literal_simple_odd_successor (e : ℝ) (he : 0 < e) (he' : e ≤ 21/100)
    (m : ℕ) (hm : 3 ≤ m+1) (ho : Odd (m+1)) :
    let p := inverse (2*m+1) (projective (-1-e) m)
    let r := inverse (2*(m+1)+1) (projective (-1-e) (m+1))
    p.Splits → p.roots.Nodup → (∀ z ∈ p.roots, z < 1 ∧ z ≠ 0) →
      p.roots.countP (0 < ·) = 1 → r.Splits ∧ r.roots.Nodup ∧ ∀ z ∈ r.roots, z < 0 := by
  dsimp only
  let p := inverse (2*m+1) (projective (-1-e) m)
  let R := negativeNodes p
  intro hs hn hbound hone
  have hzero : (0 : ℝ) ∉ p.roots := fun h => (hbound 0 h).2 rfl
  obtain ⟨z,hz,hzp,hcard,hf⟩ := reciprocal_factorization_of_one_positive hs hn hzero hone
  have hd := (negative_source_degree_and_lead e he m).1
  change p.natDegree = 2*m+1 at hd
  change R.card+1 = p.natDegree at hcard
  have hR : R.Nonempty := Finset.card_pos.mp (by omega)
  let i := R.max' hR
  let s : ℝ → ℝ := fun r => -(1/r)
  obtain ⟨hi,hsi,hmatch,hmax⟩ := max_negative_reciprocal hR
  obtain ⟨x,hx,y,hy,hqx,hqy⟩ := literal_odd_final_gap R s m e (p.eval 0) (1/z) hm ho he he'
    (one_div_nonneg.mpr hzp.le)
    (fun r hr => (neg_pos.mpr (one_div_neg.mpr (Finset.mem_filter.mp hr).2)).le)
    hf i hi hsi hmax
  apply literal_simple_two_gaps_successor e he m hs hn hbound hR hcard
  have hl := hx.1
  change -(1/s i) < x at hl
  rw [show -(1/s i) = i from hmatch] at hl
  exact ⟨x,y,hl,hx.2.trans hy.1,hy.2,hqx,hqy⟩

end JacobiNegativeGap
