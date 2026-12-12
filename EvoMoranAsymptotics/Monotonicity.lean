module

public import EvoMoranAsymptotics.Model

@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace EvoMoranAsymptotics
variable {n : ℕ} {G : Graph n} {r : ℝ} {S : State n}

variable {R : ℝ} {T : State n}

private lemma coupled {f g : State n → ℝ} (hr : 0 < r) (hle : r ≤ R)
    (hst : S ⊆ T)
    (hm : ∀ A B, A ⊆ B → f A - g B ≤ f S - g T)
    (hk : ∀ A B, A ⊆ B → A.card < S.card → f A - g B < f S - g T)
    (v u : Fin n) :
    let x := fit r S v * (f (copySite S v u) - f S)
    let y := fit R T v * (g (copySite T v u) - g T)
    x ≤ y ∧ (v ∉ S → u ∈ S → x < y) := by
  dsimp only [fit, copySite]
  have hi := hst.trans (subset_insert u T)
  have he := (erase_subset u S).trans hst
  by_cases hv : v ∈ S
  · rw [ite_eq_left hv, ite_eq_left (hst hv), ite_eq_left hv, ite_eq_left (hst hv)]
    have a := hm _ _ (insert_subset_insert u hst)
    have b := hm _ _ hi
    refine ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith :
      f (insert u S) - f S ≤ g (insert u T) - g T) hr.le)
      (mul_le_mul_of_nonneg_right hle (by linarith)),fun h => (h hv).elim⟩
  rw [ite_eq_right hv, ite_eq_right hv, one_mul]
  by_cases ht : v ∈ T
  · rw [ite_eq_left ht, ite_eq_left ht]
    have b := hm _ _ hi
    have d := mul_nonneg (hr.le.trans hle) (sub_nonneg.mpr (show g T ≤ g (insert u T) by linarith))
    constructor
    · linarith [hm _ _ he]
    · intro _ hu
      linarith [hk _ _ he (card_erase_lt_of_mem hu)]
  · rw [ite_eq_right ht, ite_eq_right ht, one_mul]
    have e := erase_subset_erase u hst
    constructor
    · linarith [hm _ _ e]
    · intro _ hu
      linarith [hk _ _ e (card_erase_lt_of_mem hu)]

/-- A common-arrow comparison at the maximum discrepancy of two populations. -/
theorem fixation_mono (h : Valid G) (hr : 0 < r) (hle : r ≤ R) {A B : State n} (hab : A ⊆ B) :
    fixationProb G r A ≤ fixationProb G R B := by
  let f := fixationProb G r
  let g := fixationProb G R
  let s := univ.filter (fun p : State n × State n => p.1 ⊆ p.2)
  have mem (a b : State n) (ha : a ⊆ b) : (a,b) ∈ s := mem_filter.mpr ⟨mem_univ _,ha⟩
  obtain ⟨⟨S,T⟩,hp,m,k⟩ := extremum s ⟨_,mem A B hab⟩
    (fun p => f p.1 - g p.2) (fun p => p.1.card)
  have st : S ⊆ T := (mem_filter.mp hp).2
  have hm (a b : State n) (ha : a ⊆ b) : f a - g b ≤ f S - g T := m _ (mem a b ha)
  have hk (a b : State n) (ha : a ⊆ b) : a.card < S.card → f a - g b < f S - g T :=
    k _ (mem a b ha)
  have hR := hr.trans_le hle
  by_contra! hbad
  have hpos : g T < f S := sub_pos.mp ((sub_pos.mpr hbad).trans_le (hm A B hab))
  have hs : S ≠ ∅ := by
    rintro rfl
    exact hpos.not_ge ((fixation_spec h hr).1.le.trans (fix_nonneg h hR T))
  have ht : T ≠ univ := by
    rintro rfl
    exact hpos.not_ge ((fix_le_one h hr S).trans (fixation_spec h hR).2.1.ge)
  have iS : Interior S := ⟨hs, fun e => ht (eq_univ_of_forall fun x => st (e ▸ mem_univ x))⟩
  have iT : Interior T := ⟨fun e => hs (Subset.antisymm (e ▸ st) (empty_subset _)), ht⟩
  obtain ⟨v,hv,u,hu,e⟩ := h.cross iS
  have hlt : gen G r S f < gen G R T g := by
    have bd (a b : Fin n) :=
      mul_le_mul_of_nonneg_left (coupled hr hle st hm hk a b).1 (arrow_nonneg G a b)
    refine sum_lt_sum (fun a _ => sum_le_sum fun b _ => bd a b) ⟨u,mem_univ _,?_⟩
    exact sum_lt_sum (fun b _ => bd u b)
      ⟨v,mem_univ _, mul_lt_mul_of_pos_left ((coupled hr hle st hm hk u v).2 hu hv)
        (h.arrow_pos e.symm)⟩
  exact (fix_gen h hr iS).ge.not_gt (hlt.trans_eq (fix_gen h hR iT))

theorem rho_mono (h : Valid G) (hr : 0 < r) (hle : r ≤ R) : rho G r ≤ rho G R := by
  apply mul_le_mul_of_nonneg_left _ (one_div_pos.mpr h.npos).le
  exact sum_le_sum fun _ _ => fixation_mono h hr hle (Subset.refl _)

end EvoMoranAsymptotics
