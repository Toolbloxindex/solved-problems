/-
Copyright (c) 2026 Tomás Correia
SPDX-License-Identifier: MIT
Toolbloxindex lab (AI-assisted; Codex/GPT and Claude)
-/
import FlagDegree
import Mathlib.Data.Finset.Lattice.Fold

namespace RepeatedTableaux
open Finset
variable {α : Type*} [DecidableEq α] [PartialOrder α] [Fintype α]

/-- A finite antichain, in the strict order used by chronological words. -/
def Incomparable (a : Finset α) : Prop := ∀ x ∈ a, ∀ y ∈ a, ¬ x < y

noncomputable def flagHeight (s : Finset α) (w : ℕ) : ℕ :=
  (extensions s).sup fun l => (cornerRates l).count w

private theorem height_attained (s : Finset α) (w : ℕ) :
    ∃ l ∈ extensions s, (cornerRates l).count w = flagHeight s w := by
  obtain ⟨l,hl,_⟩ := realize_ideal_flag s [] trivial
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup (extensions s) ⟨l,hl⟩ (fun k => (cornerRates k).count w)
  exact ⟨k,hk,he.symm⟩

theorem flagHeight_characterization (s : Finset α) (w h : ℕ) :
    h ≤ flagHeight s w ↔ ∃ us : List (Finset α), IdealFlag s us ∧ us.Nodup ∧
        (∀ u ∈ us, u.Nonempty ∧ (corners u).card = w) ∧ h ≤ us.length := by
  rw [← flag_degree_iff]
  constructor
  · intro hh
    obtain ⟨l,hl,he⟩ := height_attained s w
    exact ⟨l,hl,by rwa [he]⟩
  · rintro ⟨l,hl,hh⟩
    exact hh.trans (Finset.le_sup (f := fun k => (cornerRates k).count w) hl)

private theorem rates_le (s : Finset α) (w : ℕ) (hw : ∀ a ⊆ s, Incomparable a → a.card ≤ w)
    {l : List α} (hl : l ∈ extensions s) : ∀ a ∈ cornerRates l, a ≤ w := by
  classical
  induction l generalizing s with
  | nil => simp [cornerRates]
  | cons x l ih =>
    have hs := ((mem_extensions _ _).mp hl).2.1
    have he := ((mem_extensions_cons _ _ _).mp hl).2
    rw [cornerRates, hs]
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · have hsub : corners s ⊆ s := Finset.filter_subset _ _
      exact hw _ hsub (fun u hu v hv => (Finset.mem_filter.mp (show u ∈ s.filter _ from hu)).2 v (hsub hv))
    · exact ih _ (fun b hb => hw b (hb.trans (Finset.erase_subset _ _))) he a ha

/-- An antichain generates a lower ideal with exactly that frontier. -/
theorem ideal_of_antichain {s a : Finset α} (ha : a ⊆ s) (hi : Incomparable a) :
    ∃ u, IdealWithin s u ∧ corners u = a := by
  classical
  let u := s.filter (fun y => ∃ x ∈ a, y ≤ x)
  have au : a ⊆ u := fun x hx => Finset.mem_filter.mpr ⟨ha hx,x,hx,le_rfl⟩
  refine ⟨u,⟨Finset.filter_subset _ _,?_⟩,?_⟩
  · intro x hx y hy hyx
    obtain ⟨z,hz,hxz⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨hy,z,hz,hyx.trans hxz⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨hxu,hm⟩ := Finset.mem_filter.mp (show x ∈ u.filter _ from hx)
      obtain ⟨z,hz,hxz⟩ := (Finset.mem_filter.mp hxu).2
      have he := eq_of_le_of_not_lt hxz (hm z (au hz))
      exact he ▸ hz
    · intro hx
      apply Finset.mem_filter.mpr
      refine ⟨au hx,?_⟩
      intro y hy hxy
      obtain ⟨z,hz,hyz⟩ := (Finset.mem_filter.mp hy).2
      exact hi x hx z hz (hxy.trans_le hyz)

/-- The antichain determines its entire ideal in the induced finite support. -/
theorem mem_ideal_iff_below_corner {s u : Finset α} (hu : IdealWithin s u) (x : α) :
    x ∈ u ↔ x ∈ s ∧ ∃ z ∈ corners u, x ≤ z := by
  classical
  constructor
  · intro hx
    obtain ⟨z,hxz,hz⟩ := Finset.exists_le_maximal u hx
    exact ⟨hu.1 hx,z,Finset.mem_filter.mpr ⟨hz.1,fun v hv hlt =>
      hlt.not_ge (hz.2 hv hlt.le)⟩,hxz⟩
  · rintro ⟨hx,z,hz,hxz⟩
    exact hu.2 z (Finset.mem_filter.mp (show z ∈ u.filter _ from hz)).1 x hx hxz

theorem unique_ideal_of_antichain {s a : Finset α} (ha : a ⊆ s) (hi : Incomparable a) :
    ∃! u, IdealWithin s u ∧ corners u = a := by
  obtain ⟨u,hu,he⟩ := ideal_of_antichain ha hi
  refine ⟨u,⟨hu,he⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  ext x
  rw [mem_ideal_iff_below_corner hv,mem_ideal_iff_below_corner hu,hv',he]

/-- At the positive reciprocal of the poset width the cleared denominator and numerator
are both positive after extraction of precisely the maximum flag length. -/
theorem dominant_pole_of_width (s : Finset α) (w : ℕ) (hw : 0 < w)
    (hub : ∀ a ⊆ s, Incomparable a → a.card ≤ w)
    (hit : ∃ a ⊆ s, Incomparable a ∧ a.card = w) :
    0 < flagHeight s w ∧
    ordinarySeries s * (↑(linearFactor w ^ flagHeight s w * poleRest (extensions s) w) : PowerSeries ℚ) =
      ↑(poleNumerator (extensions s) w (flagHeight s w)) ∧
    0 < (poleRest (extensions s) w).eval (w : ℚ)⁻¹ ∧
    0 < (poleNumerator (extensions s) w (flagHeight s w)).eval (w : ℚ)⁻¹ := by
  obtain ⟨a,hs,hi,ha⟩ := hit
  obtain ⟨u,hu,he⟩ := ideal_of_antichain hs hi
  have hn : u.Nonempty := by
    by_contra! h
    simp [h,corners] at he
    simp [← he] at ha
    omega
  refine ⟨(flagHeight_characterization s w 1).2 ?_, clear_top_pole _ _ _ ?_,
    top_pole_positive hw (fun _ hl => rates_le s w hub hl) (height_attained s w)⟩
  · exact ⟨[u],⟨hu,trivial⟩,by simp,by simpa using And.intro hn (he ▸ ha),by simp⟩
  · intro l hl
    exact Finset.le_sup (f := fun k => (cornerRates k).count w) hl

end RepeatedTableaux
#print axioms RepeatedTableaux.flagHeight_characterization
#print axioms RepeatedTableaux.unique_ideal_of_antichain
#print axioms RepeatedTableaux.dominant_pole_of_width
