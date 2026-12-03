import OMAStatements.S_mo_277192

namespace OMA.Polygon277192

open OMA.S_mo_277192 Finset
open scoped Classical

def turn (a b c : Point) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def sign (s : Bool) : ℝ := if s then 1 else -1

def bends (s : Bool) (a b c : Point) : Prop := 0 < sign s * turn a b c

def chain (s : Bool) (Y : Finset Point) : Prop :=
  ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a 0 < b 0 → b 0 < c 0 → bends s a b c

theorem chain_sub {s : Bool} {Y Z : Finset Point} (h : chain s Z) (hYZ : Y ⊆ Z) :
    chain s Y :=
  fun a ha b hb c hc => h a (hYZ ha) b (hYZ hb) c (hYZ hc)

theorem slope_turn {a b c : Point} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    S_mo_277192.slope a b < S_mo_277192.slope b c ↔ 0 < turn a b c := by
  unfold S_mo_277192.slope turn
  rw [div_lt_div_iff₀ (sub_pos.mpr hab) (sub_pos.mpr hbc)]
  constructor <;> intro h <;> nlinarith only [h]

theorem slope_turn_rev {a b c : Point} (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    S_mo_277192.slope b c < S_mo_277192.slope a b ↔ turn a b c < 0 := by
  unfold S_mo_277192.slope turn
  rw [div_lt_div_iff₀ (sub_pos.mpr hbc) (sub_pos.mpr hab)]
  constructor <;> intro h <;> nlinarith only [h]

theorem turn_ne {X : Finset Point} (gp : GeneralPosition X)
    {a b c : Point} (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : a 0 < b 0) (hbc : b 0 < c 0) : turn a b c ≠ 0 := by
  intro hz
  have hac := hab.trans hbc
  have hne : c 0 - a 0 ≠ 0 := sub_ne_zero.mpr hac.ne'
  have hnab : a ≠ b := fun h => hab.ne (congrArg (fun p : Point => p 0) h)
  have hnac : a ≠ c := fun h => hac.ne (congrArg (fun p : Point => p 0) h)
  have hnbc : b ≠ c := fun h => hbc.ne (congrArg (fun p : Point => p 0) h)
  apply gp.2 a ha b hb c hc hnab hnac hnbc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, c - a, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with h | h | h <;> subst p
  · exact ⟨0, by simp⟩
  · refine ⟨(b 0 - a 0) / (c 0 - a 0), ?_⟩
    funext i
    fin_cases i
    · change b 0 = (b 0 - a 0) / (c 0 - a 0) * (c 0 - a 0) + a 0
      field_simp
      ring
    · change b 1 = (b 0 - a 0) / (c 0 - a 0) * (c 1 - a 1) + a 1
      field_simp
      unfold turn at hz
      nlinarith only [hz]
  · exact ⟨1, by simp⟩

theorem point_eq {X : Finset Point} (gp : GeneralPosition X) {a b : Point}
    (ha : a ∈ X) (hb : b ∈ X) (h : a 0 = b 0) : a = b :=
  gp.1 ha hb h

noncomputable def width (s : Bool) (Y : Finset Point) : ℕ :=
  (Y.powerset.filter (chain s)).sup card

theorem card_le_width {s : Bool} {Y Z : Finset Point} (h : chain s Z) (hZY : Z ⊆ Y) :
    Z.card ≤ width s Y :=
  le_sup (mem_filter.mpr ⟨mem_powerset.mpr hZY, h⟩)

theorem width_attained (s : Bool) (Y : Finset Point) :
    ∃ Z ⊆ Y, chain s Z ∧ Z.card = width s Y := by
  have h : (Y.powerset.filter (chain s)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [chain]⟩⟩
  obtain ⟨Z, hZ, he⟩ := exists_mem_eq_sup _ h card
  exact ⟨Z, mem_powerset.mp (mem_filter.mp hZ).1, (mem_filter.mp hZ).2, he.symm⟩

theorem width_mono (s : Bool) {Y Z : Finset Point} (h : Y ⊆ Z) : width s Y ≤ width s Z := by
  obtain ⟨T, hTY, hT, he⟩ := width_attained s Y
  rw [← he]
  exact card_le_width hT (hTY.trans h)

theorem card_small {Y : Finset Point} (h : Y.card ≤ 2) (s : Bool) : width s Y = Y.card := by
  obtain ⟨T, hTY, _, he⟩ := width_attained s Y
  apply le_antisymm (he ▸ card_le_card hTY)
  apply card_le_width _ (Subset.rfl)
  intro a ha b hb c hc hab hbc
  exfalso
  have hac := hab.trans hbc
  have hne (u v : Point) (huv : u 0 < v 0) : u ≠ v :=
    fun e => huv.ne (congrArg (fun p : Point => p 0) e)
  have ht : ({a,b,c} : Finset Point) ⊆ Y := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hcard := card_le_card ht
  simp [card_insert_of_notMem, hne a b hab, hne a c hac, hne b c hbc] at hcard
  omega

-- Maximize signed height relative to the chord between the extreme points.
theorem pivot {X : Finset Point} (gp : GeneralPosition X) {Y : Finset Point}
    (hYX : Y ⊆ X) (hy : 2 < Y.card)
    (uniform : ∀ (s : Bool) (a b c d : Point), a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      a 0 < b 0 → b 0 < d 0 → a 0 < c 0 → c 0 < d 0 →
      bends s a b d → bends s a c d) :
    ∃ (s : Bool) (p l r : Point), p ∈ Y ∧ l ∈ Y ∧ r ∈ Y ∧
      l 0 < p 0 ∧ p 0 < r 0 ∧
      ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a 0 < p 0 → p 0 < c 0 →
        a 0 < b 0 → b 0 < c 0 → bends s a b c := by
  have hY : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨l, hl, hmin⟩ := exists_min_image Y (fun a : Point => a 0) hY
  obtain ⟨r, hr, hmax⟩ := exists_max_image Y (fun a : Point => a 0) hY
  have hq : ∃ q ∈ Y, q ≠ l ∧ q ≠ r := by
    by_contra! h
    have hsub : Y ⊆ {l,r} := by
      intro q hq
      simpa only [mem_insert, mem_singleton] using (or_iff_not_imp_left.mpr (h q hq))
    have hh := card_le_card hsub
    have hh' : ({l,r} : Finset Point).card ≤ 2 := by
      calc
        _ ≤ ({r} : Finset Point).card + 1 := card_insert_le _ _
        _ = 2 := by simp
    omega
  obtain ⟨q, hq, hql, hqr⟩ := hq
  have hlt : l 0 < q 0 := lt_of_le_of_ne (hmin q hq)
    (fun h => hql (point_eq gp (hYX hl) (hYX hq) h).symm)
  have hrt : q 0 < r 0 := lt_of_le_of_ne (hmax q hq)
    (fun h => hqr (point_eq gp (hYX hq) (hYX hr) h))
  have hs : ∃ s : Bool, 0 < sign s * turn l q r := by
    rcases lt_or_gt_of_ne (turn_ne gp (hYX hl) (hYX hq) (hYX hr) hlt hrt) with h | h
    · exact ⟨false, by simpa [sign] using neg_pos.mpr h⟩
    · exact ⟨true, by simpa [sign] using h⟩
  obtain ⟨s, hs⟩ := hs
  obtain ⟨p, hp, hpmax⟩ := exists_max_image Y (fun b => sign s * turn l b r) hY
  have hpos : 0 < sign s * turn l p r := hs.trans_le (hpmax q hq)
  have hlp : l 0 < p 0 := by
    apply lt_of_le_of_ne (hmin p hp)
    intro he
    have e := point_eq gp (hYX hl) (hYX hp) he
    subst p
    simp [turn] at hpos
  have hpr : p 0 < r 0 := by
    apply lt_of_le_of_ne (hmax p hp)
    intro he
    have e := point_eq gp (hYX hp) (hYX hr) he
    subst p
    have hh : turn l r r = 0 := by unfold turn; ring
    simp [hh] at hpos
  refine ⟨s, p, l, r, hp, hl, hr, hlp, hpr, ?_⟩
  intro a ha b hb c hc hap hpc hab hbc
  apply uniform s a p b c (hYX ha) (hYX hp) (hYX hb) (hYX hc) hap hpc hab hbc
  unfold bends
  have he :
      (r 0 - l 0) * (sign s * turn a p c) =
        (c 0 - p 0) * (sign s * turn l p r - sign s * turn l a r) +
        (p 0 - a 0) * (sign s * turn l p r - sign s * turn l c r) := by
    unfold turn
    ring
  have hnon : 0 ≤ (r 0 - l 0) * (sign s * turn a p c) := by
    rw [he]
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr hpc.le) (sub_nonneg.mpr (hpmax a ha)))
      (mul_nonneg (sub_nonneg.mpr hap.le) (sub_nonneg.mpr (hpmax c hc)))
  have hnz : sign s * turn a p c ≠ 0 := by
    apply mul_ne_zero _ (turn_ne gp (hYX ha) (hYX hp) (hYX hc) hap hpc)
    cases s <;> norm_num [sign]
  have hnon' : 0 ≤ sign s * turn a p c :=
    nonneg_of_mul_nonneg_right hnon (sub_pos.mpr (hlp.trans hpr))
  exact lt_of_le_of_ne hnon' hnz.symm

theorem glue {X : Finset Point} (gp : GeneralPosition X) {s : Bool} {p : Point}
    (hp : p ∈ X) {U V : Finset Point} (hUX : U ⊆ X) (hVX : V ⊆ X)
    (hU : chain s U) (hV : chain s V)
    (hUL : ∀ a ∈ U, a 0 ≤ p 0) (hVR : ∀ a ∈ V, p 0 ≤ a 0)
    (hpUV : p ∈ U ↔ p ∈ V)
    (cross : ∀ a ∈ X, ∀ b ∈ X, ∀ c ∈ X, a 0 < p 0 → p 0 < c 0 →
      a 0 < b 0 → b 0 < c 0 → bends s a b c) :
    chain s (U ∪ V) := by
  have hsub : U ∪ V ⊆ X := union_subset hUX hVX
  have left {a : Point} (ha : a ∈ U ∪ V) (hle : a 0 ≤ p 0) : a ∈ U := by
    rcases mem_union.mp ha with hu | hv
    · exact hu
    · have he := point_eq gp (hVX hv) hp (hle.antisymm (hVR a hv))
      subst a
      exact hpUV.mpr hv
  have right {a : Point} (ha : a ∈ U ∪ V) (hle : p 0 ≤ a 0) : a ∈ V := by
    rcases mem_union.mp ha with hu | hv
    · have he := point_eq gp (hUX hu) hp ((hUL a hu).antisymm hle)
      subst a
      exact hpUV.mp hu
    · exact hv
  intro a ha b hb c hc hab hbc
  by_cases h : a 0 < p 0
  · by_cases h' : p 0 < c 0
    · exact cross a (hsub ha) b (hsub hb) c (hsub hc) h h' hab hbc
    · have hc' := le_of_not_gt h'
      exact hU a (left ha (hab.le.trans (hbc.le.trans hc'))) b (left hb (hbc.le.trans hc'))
        c (left hc hc') hab hbc
  · have ha' := le_of_not_gt h
    exact hV a (right ha ha') b (right hb (ha'.trans hab.le))
      c (right hc (ha'.trans (hab.le.trans hbc.le))) hab hbc

theorem gp_sub {X Y : Finset Point} (gp : GeneralPosition X) (h : Y ⊆ X) :
    GeneralPosition Y :=
  ⟨fun _ ha _ hb => gp.1 (h ha) (h hb),
    fun a ha b hb c hc => gp.2 a (h ha) b (h hb) c (h hc)⟩

theorem glue_card {Y : Finset Point} (gp : GeneralPosition Y) {s : Bool} {p : Point}
    (hp : p ∈ Y)
    (cross : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a 0 < p 0 → p 0 < c 0 →
      a 0 < b 0 → b 0 < c 0 → bends s a b c)
    {U V : Finset Point} (hUY : U ⊆ Y) (hVY : V ⊆ Y)
    (hU : chain s U) (hV : chain s V)
    (hUL : ∀ a ∈ U, a 0 ≤ p 0) (hVR : ∀ a ∈ V, p 0 ≤ a 0)
    (hpUV : p ∈ U ↔ p ∈ V) :
    U.card + V.card ≤ width s Y + (if p ∈ U then 1 else 0) := by
  have hh := card_le_width (glue gp hp hUY hVY hU hV hUL hVR hpUV cross)
    (union_subset hUY hVY)
  have he := card_union_add_card_inter U V
  have hsub : U ∩ V ⊆ {p} := by
    intro a ha
    obtain ⟨hu, hv⟩ := mem_inter.mp ha
    exact mem_singleton.mpr (point_eq gp (hUY hu) hp ((hUL a hu).antisymm (hVR a hv)))
  by_cases hu : p ∈ U
  · have hb := card_le_card hsub
    simp only [card_singleton] at hb
    simp only [if_pos hu]
    omega
  · have hempty : U ∩ V = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      have e := mem_singleton.mp (hsub ha)
      subst a
      exact hu (mem_inter.mp ha).1
    simp only [if_neg hu, hempty, card_empty, Nat.add_zero] at he ⊢
    omega

-- Maximal chains can be joined after making their membership of the pivot agree.
theorem join_width {Y : Finset Point} (gp : GeneralPosition Y) {s : Bool} {p : Point}
    (hp : p ∈ Y)
    (cross : ∀ a ∈ Y, ∀ b ∈ Y, ∀ c ∈ Y, a 0 < p 0 → p 0 < c 0 →
      a 0 < b 0 → b 0 < c 0 → bends s a b c)
    {L R : Finset Point} (hLY : L ⊆ Y) (hRY : R ⊆ Y)
    (hL : ∀ a ∈ L, a 0 ≤ p 0) (hR : ∀ a ∈ R, p 0 ≤ a 0) :
    (width s L + width s R ≤ width s Y + 1) ∧
      (width s (L.erase p) + width s (R.erase p) ≤ width s Y) := by
  have combine {U V : Finset Point} (hU : U ⊆ L) (hV : V ⊆ R)
      (hsU : chain s U) (hsV : chain s V) (he : p ∈ U ↔ p ∈ V) :
      U.card + V.card ≤ width s Y + (if p ∈ U then 1 else 0) :=
    glue_card gp hp cross (hU.trans hLY) (hV.trans hRY) hsU hsV
      (fun a ha => hL a (hU ha)) (fun a ha => hR a (hV ha)) he
  constructor
  · obtain ⟨U, hU, hUs, hUc⟩ := width_attained s L
    obtain ⟨V, hV, hVs, hVc⟩ := width_attained s R
    rw [← hUc, ← hVc]
    by_cases hu : p ∈ U <;> by_cases hv : p ∈ V
    · simpa only [if_pos hu] using combine hU hV hUs hVs (iff_of_true hu hv)
    · have h := combine ((erase_subset p U).trans hU) hV (chain_sub hUs (erase_subset p U))
        hVs (iff_of_false (notMem_erase _ _) hv)
      simp only [if_neg (notMem_erase _ _), Nat.add_zero, card_erase_of_mem hu] at h
      omega
    · have h := combine hU ((erase_subset p V).trans hV) hUs
        (chain_sub hVs (erase_subset p V)) (iff_of_false hu (notMem_erase _ _))
      simp only [if_neg hu, Nat.add_zero, card_erase_of_mem hv] at h
      omega
    · have h := combine hU hV hUs hVs (iff_of_false hu hv)
      simp only [if_neg hu, Nat.add_zero] at h
      omega
  · obtain ⟨U, hU, hUs, hUc⟩ := width_attained s (L.erase p)
    obtain ⟨V, hV, hVs, hVc⟩ := width_attained s (R.erase p)
    have hu : p ∉ U := fun h => (mem_erase.mp (hU h)).1 rfl
    have hv : p ∉ V := fun h => (mem_erase.mp (hV h)).1 rfl
    rw [← hUc, ← hVc]
    simpa only [if_neg hu, Nat.add_zero] using
      combine (hU.trans (erase_subset p L)) (hV.trans (erase_subset p R)) hUs hVs
        (iff_of_false hu hv)

theorem product_bound {X : Finset Point} (gp : GeneralPosition X) (hx : X.card ≠ 1)
    (uniform : ∀ (s : Bool) (a b c d : Point), a ∈ X → b ∈ X → c ∈ X → d ∈ X →
      a 0 < b 0 → b 0 < d 0 → a 0 < c 0 → c 0 < d 0 →
      bends s a b d → bends s a c d) :
    2 * X.card ≤ width true X * width false X := by
  suffices h : ∀ Y ⊆ X, Y.card ≠ 1 → 2 * Y.card ≤ width true Y * width false Y
    from h X Subset.rfl hx
  intro Y
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    intro hYX hyone
    by_cases hy : Y.card ≤ 2
    · rw [card_small hy, card_small hy]
      interval_cases h : Y.card <;> simp_all
    obtain ⟨s, p, a, b, hp, ha, hb, hap, hpb, hcross⟩ :=
      pivot gp hYX (by omega) uniform
    let L := Y.filter (fun q => q 0 ≤ p 0)
    let R := Y.filter (fun q => p 0 ≤ q 0)
    have hLY : L ⊆ Y := filter_subset _ _
    have hRY : R ⊆ Y := filter_subset _ _
    have hL : ∀ q ∈ L, q 0 ≤ p 0 := fun _ h => (mem_filter.mp h).2
    have hR : ∀ q ∈ R, p 0 ≤ q 0 := fun _ h => (mem_filter.mp h).2
    have hgp := gp_sub gp hYX
    have hLlt : L ⊂ Y := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hLY, ?_⟩
      intro he
      exact (not_le_of_gt hpb) (hL b (he ▸ hb))
    have hRlt : R ⊂ Y := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hRY, ?_⟩
      intro he
      exact (not_le_of_gt hap) (hR a (he ▸ ha))
    have hsplitL : L.erase p = Y.filter (fun q => ¬ p 0 ≤ q 0) := by
      ext q
      dsimp only [L, R]
      simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨hne, hq, hle⟩
        refine ⟨hq, fun hge => ?_⟩
        exact hne (point_eq hgp hq hp (hle.antisymm hge))
      · rintro ⟨hq, hn⟩
        exact ⟨fun e => hn (e ▸ le_rfl), hq, (lt_of_not_ge hn).le⟩
    have hsplitR : R.erase p = Y.filter (fun q => ¬ q 0 ≤ p 0) := by
      ext q
      dsimp only [L, R]
      simp only [mem_erase, mem_filter]
      constructor
      · rintro ⟨hne, hq, hle⟩
        refine ⟨hq, fun hge => ?_⟩
        exact hne (point_eq hgp hq hp (hge.antisymm hle))
      · rintro ⟨hq, hn⟩
        exact ⟨fun e => hn (e ▸ le_rfl), hq, (lt_of_not_ge hn).le⟩
    have hcL : (L.erase p).card + R.card = Y.card := by
      rw [hsplitL, Nat.add_comm]
      exact card_filter_add_card_filter_not _
    have hcR : L.card + (R.erase p).card = Y.card := by
      rw [hsplitR]
      exact card_filter_add_card_filter_not _
    obtain ⟨hover, htrim⟩ := join_width hgp hp hcross hLY hRY hL hR
    have hmL := width_mono s (erase_subset p L)
    have hmR := width_mono s (erase_subset p R)
    have estimate (U V : Finset Point) (hU : U ⊂ Y) (hV : V ⊂ Y)
        (hc : U.card + V.card = Y.card) (hw : width s U + width s V ≤ width s Y) :
        2 * Y.card ≤ width true Y * width false Y := by
      have hprod W (hW : W ⊂ Y) : 2 * W.card ≤ width s W * width (!s) Y := by
        have hW' := (Finset.ssubset_iff_subset_ne.mp hW).1
        by_cases hone : W.card = 1
        · rw [card_small (by omega), hone, Nat.one_mul]
          obtain ⟨T, hTY, hT⟩ := exists_subset_card_eq (s := Y) (n := 2) (by omega)
          have hh := width_mono (!s) hTY
          rw [card_small (by omega), hT] at hh
          exact hh
        have h := ih W hW (hW'.trans hYX) hone
        have h' : width true W * width false W = width s W * width (!s) W := by
          cases s <;> simp [Nat.mul_comm]
        rw [h'] at h
        exact h.trans (Nat.mul_le_mul_left _ (width_mono (!s) hW'))
      have h := Nat.add_le_add (hprod U hU) (hprod V hV)
      rw [← Nat.mul_add, hc, ← Nat.add_mul] at h
      have h' := h.trans (Nat.mul_le_mul_right (width (!s) Y) hw)
      cases s <;> simpa [Nat.mul_comm] using h'
    have hLe : L.erase p ⊂ Y := (erase_subset p L).trans_ssubset hLlt
    have hRe : R.erase p ⊂ Y := (erase_subset p R).trans_ssubset hRlt
    -- Delete the pivot from a side whose width drops, if there is one.
    by_cases h : width s (L.erase p) < width s L
    · exact estimate _ _ hLe hRlt hcL (by omega)
    · by_cases h' : width s (R.erase p) < width s R
      · exact estimate _ _ hLlt hRe hcR (by omega)
      · exact estimate _ _ hLe hRlt hcL (by omega)

theorem signed_slopes {a b c : Point} (s : Bool) (hab : a 0 < b 0) (hbc : b 0 < c 0) :
    bends s a b c ↔
      sign s * S_mo_277192.slope a b < sign s * S_mo_277192.slope b c := by
  cases s
  · simpa [bends, sign, neg_lt_neg_iff, neg_pos] using (slope_turn_rev hab hbc).symm
  · simpa [bends, sign] using (slope_turn hab hbc).symm

def exposed (Y : Finset Point) : Prop :=
  ∀ p ∈ Y, ∃ u v : ℝ, ∀ q ∈ Y, q ≠ p →
    u * q 0 + v * q 1 < u * p 0 + v * p 1

theorem convex_of_exposed {Y : Finset Point} (h : exposed Y) :
    ConvexIndependent ℝ (fun p : (Y : Set Point) => (p : Point)) := by
  intro S p hp
  by_contra hn
  obtain ⟨u, v, huv⟩ := h p p.property
  let f : Point →ₗ[ℝ] ℝ := u • LinearMap.proj 0 + v • LinearMap.proj 1
  have hf (a : Point) : f a = u * a 0 + v * a 1 := by simp [f]
  have hsub : ((fun q : (Y : Set Point) => (q : Point)) '' S) ⊆ f ⁻¹' Set.Iio (f p) := by
    rintro q ⟨r, hr, rfl⟩
    change f r < f p
    rw [hf, hf]
    exact huv r r.property (fun e => hn ((Subtype.ext e : r = p) ▸ hr))
  exact (lt_irrefl (f p)) (convexHull_min hsub ((convex_Iio (𝕜 := ℝ) (f p)).linear_preimage f) hp)

theorem chain_exposed {Y : Finset Point} (gp : GeneralPosition Y) {s : Bool}
    (h : chain s Y) : exposed Y := by
  intro p hp
  let A := Y.filter (fun a => a 0 < p 0)
  let B := Y.filter (fun b => p 0 < b 0)
  let sl (a : Point) := sign s * S_mo_277192.slope a p
  let sr (b : Point) := sign s * S_mo_277192.slope p b
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨a, haA, ham⟩ := exists_max_image A sl ha
      obtain ⟨b, hbB, hbm⟩ := exists_min_image B sr hb
      have ha' := mem_filter.mp haA
      have hb' := mem_filter.mp hbB
      have hlt : sl a < sr b :=
        (signed_slopes s ha'.2 hb'.2).mp (h a ha'.1 p hp b hb'.1 ha'.2 hb'.2)
      let m := (sl a + sr b) / 2
      have hma : sl a < m := by dsimp [m]; linarith
      have hmb : m < sr b := by dsimp [m]; linarith
      refine ⟨m, -sign s, ?_⟩
      intro q hq hne
      rcases lt_or_gt_of_ne (fun he => hne (point_eq gp hq hp he)) with hl | hr
      · have hh : sl q < m := (ham q (mem_filter.mpr ⟨hq, hl⟩)).trans_lt hma
        dsimp only [sl, S_mo_277192.slope] at hh
        rw [← mul_div_assoc] at hh
        have hprod := (div_lt_iff₀ (sub_pos.mpr hl)).mp hh
        linarith only [hprod]
      · have hh : m < sr q := hmb.trans_le (hbm q (mem_filter.mpr ⟨hq, hr⟩))
        dsimp only [sr, S_mo_277192.slope] at hh
        rw [← mul_div_assoc] at hh
        have hprod := (lt_div_iff₀ (sub_pos.mpr hr)).mp hh
        linarith only [hprod]
    · refine ⟨1, 0, ?_⟩
      intro q hq hne
      have hn : ¬ p 0 < q 0 := fun hl => hb ⟨q, mem_filter.mpr ⟨hq, hl⟩⟩
      simpa using lt_of_le_of_ne (le_of_not_gt hn) (fun he => hne (point_eq gp hq hp he))
  · refine ⟨-1, 0, ?_⟩
    intro q hq hne
    have hn : ¬ q 0 < p 0 := fun hl => ha ⟨q, mem_filter.mpr ⟨hq, hl⟩⟩
    have hlt := lt_of_le_of_ne (le_of_not_gt hn) (fun he => hne (point_eq gp hq hp he.symm))
    simpa using neg_lt_neg hlt

theorem edge_cons_cons (a b : Point) (L : List Point) :
    edgeSlopes (a :: b :: L) = S_mo_277192.slope a b :: edgeSlopes (b :: L) := rfl

theorem edge_chain {s : Bool} {Y : Finset Point} (h : chain s Y) {L : List Point}
    (hL : L.Pairwise (fun a b => a 0 < b 0)) (hY : ∀ p ∈ L, p ∈ Y) :
    (edgeSlopes L).IsChain (fun a b => sign s * a < sign s * b) := by
  induction L with
  | nil => simp [edgeSlopes]
  | cons a L ih =>
    cases L with
    | nil => simp [edgeSlopes]
    | cons b L =>
      cases L with
      | nil => simp [edgeSlopes, S_mo_277192.slope]
      | cons c L =>
        rw [edge_cons_cons, edge_cons_cons, List.isChain_cons_cons]
        have hab := (List.pairwise_cons.mp hL).1 b (by simp)
        have hL' := (List.pairwise_cons.mp hL).2
        have hbc := (List.pairwise_cons.mp hL').1 c (by simp)
        refine ⟨(signed_slopes s hab hbc).mp
          (h a (hY a (by simp)) b (hY b (by simp)) c (hY c (by simp)) hab hbc), ?_⟩
        rw [← edge_cons_cons]
        exact ih hL' (fun p hp => hY p (List.mem_cons_of_mem _ hp))

theorem slopes_pairwise {s : Bool} {Y : Finset Point} (h : chain s Y) {L : List Point}
    (hL : L.Pairwise (fun a b => a 0 < b 0)) (hY : ∀ p ∈ L, p ∈ Y) :
    (edgeSlopes L).Pairwise (fun a b => sign s * a < sign s * b) := by
  let ht : Trans (fun a b : ℝ => sign s * a < sign s * b)
      (fun a b : ℝ => sign s * a < sign s * b)
      (fun a b : ℝ => sign s * a < sign s * b) := ⟨fun h₁ h₂ => h₁.trans h₂⟩
  exact (@List.isChain_iff_pairwise _ _ _ ht).mp (edge_chain h hL hY)

theorem pair_left_to_right {a d : Point} (h : a 0 < d 0) :
    IsCap [a,d] ∧ IsCup [a,d] := by
  simp [IsCap, IsCup, edgeSlopes, h]

theorem balanced_polygon {X : Finset Point} {a b c d : Point}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a 0 < b 0) (hbd : b 0 < d 0) (hac : a 0 < c 0) (hcd : c 0 < d 0)
    (hcap : turn a b d < 0) (hcup : 0 < turn a c d) :
    HasPolygon X 3 3 := by
  have had := hab.trans hbd
  have hne : b ≠ c := fun he => (not_lt_of_gt (he ▸ hcap)) hcup
  have hc₁ : IsCap [a,b,d] := by
    have h := (slope_turn_rev hab hbd).mpr hcap
    simp [IsCap, edgeSlopes, hab, hbd, had, h]
  have hc₂ : IsCup [a,c,d] := by
    have h := (slope_turn hac hcd).mpr hcup
    simp [IsCup, edgeSlopes, hac, hcd, had, h]
  refine ⟨[a,b,d], [a,c,d], rfl, rfl, hc₁, hc₂, rfl, rfl, ?_, ?_, ?_⟩
  · ext p
    simp only [mem_inter, List.mem_toFinset]
    change p ∈ [a,b,d] ∧ p ∈ [a,c,d] ↔ p ∈ [a,d]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨ha' | hb' | hd', hr⟩
      · exact Or.inl ha'
      · rcases hr with ha' | hc' | hd'
        · exact Or.inl ha'
        · exact (hne (hb'.symm.trans hc')).elim
        · exact Or.inr hd'
      · exact Or.inr hd'
    · tauto
  · intro p hp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> assumption
  · apply convex_of_exposed
    let m := S_mo_277192.slope a d
    let height (p : Point) := p 1 - m * p 0
    have hheight (p : Point) :
        (d 0 - a 0) * (height a - height p) = turn a p d := by
      dsimp [height, m, S_mo_277192.slope, turn]
      have hne' := sub_ne_zero.mpr had.ne'
      field_simp
      ring
    have he : height a = height d := by
      have h := hheight d
      have hz : turn a d d = 0 := by unfold turn; ring
      rw [hz] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr had.ne'))
    have hhbd : height a < height b := by
      have h := hheight b
      rw [← h, mul_comm] at hcap
      exact sub_neg.mp (neg_of_mul_neg_left hcap (sub_nonneg.mpr had.le))
    have hhcd : height c < height a := by
      have h := hheight c
      rw [← h, mul_comm] at hcup
      exact sub_pos.mp (pos_of_mul_pos_left hcup (sub_nonneg.mpr had.le))
    have memFour (p : Point) :
        p ∈ ([a,b,d] ++ [a,c,d]).toFinset ↔ p = a ∨ p = b ∨ p = c ∨ p = d := by
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      tauto
    intro p hp
    rcases (memFour p).mp hp with h | h | h | h <;> subst p
    · refine ⟨-1, 0, ?_⟩
      intro q hq hn
      rcases (memFour q).mp hq with h | h | h | h <;> subst q
      · exact (hn rfl).elim
      · simpa using neg_lt_neg hab
      · simpa using neg_lt_neg hac
      · simpa using neg_lt_neg had
    · refine ⟨-m, 1, ?_⟩
      intro q hq hn
      change -m * q 0 + 1 * q 1 < -m * b 0 + 1 * b 1
      have hqb : height q < height b := by
        rcases (memFour q).mp hq with h | h | h | h <;> subst q
        · exact hhbd
        · exact (hn rfl).elim
        · exact hhcd.trans hhbd
        · exact he ▸ hhbd
      dsimp [height] at hqb
      linarith only [hqb]
    · refine ⟨m, -1, ?_⟩
      intro q hq hn
      have hcq : height c < height q := by
        rcases (memFour q).mp hq with h | h | h | h <;> subst q
        · exact hhcd
        · exact hhcd.trans hhbd
        · exact (hn rfl).elim
        · exact he ▸ hhcd
      dsimp [height] at hcq
      linarith only [hcq]
    · refine ⟨1, 0, ?_⟩
      intro q hq hn
      rcases (memFour q).mp hq with h | h | h | h <;> subst q
      · simpa using had
      · simpa using hbd
      · simpa using hcd
      · exact (hn rfl).elim

theorem uniform_of_no_balanced {X : Finset Point} (gp : GeneralPosition X)
    (hn : ¬ HasPolygon X 3 3) (s : Bool) (a b c d : Point)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a 0 < b 0) (hbd : b 0 < d 0) (hac : a 0 < c 0) (hcd : c 0 < d 0)
    (hs : bends s a b d) : bends s a c d := by
  rcases lt_or_gt_of_ne (turn_ne gp ha hc hd hac hcd) with h | h <;>
    cases s <;> simp [bends, sign] at hs ⊢
  · exact h
  · exact (hn (balanced_polygon ha hc hb hd hac hcd hab hbd h hs)).elim
  · exact (hn (balanced_polygon ha hb hc hd hab hbd hac hcd hs h)).elim
  · exact h

theorem sorted_points {Y : Finset Point} (gp : GeneralPosition Y) :
    ∃ L : List Point, L.Pairwise (fun a b => a 0 < b 0) ∧
      (∀ p, p ∈ L ↔ p ∈ Y) ∧ L.length = Y.card := by
  let r (a b : (Y : Set Point)) : Prop := (a : Point) 0 ≤ (b : Point) 0
  letI : DecidableRel r := fun a b => inferInstanceAs (Decidable ((a : Point) 0 ≤ (b : Point) 0))
  letI : IsTrans (Y : Set Point) r := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩
  letI : Std.Antisymm r := ⟨fun a b h₁ h₂ =>
    Subtype.ext (point_eq gp a.property b.property (le_antisymm h₁ h₂))⟩
  letI : Std.Total r := ⟨fun a b => le_total ((a : Point) 0) ((b : Point) 0)⟩
  let S := (univ : Finset (Y : Set Point)).sort r
  let L : List Point := S.map Subtype.val
  refine ⟨L, ?_, ?_, ?_⟩
  · apply List.pairwise_map.mpr
    have hs : S.Pairwise r := pairwise_sort _ r
    have hn : S.Pairwise (· ≠ ·) := sort_nodup _ r
    rw [List.pairwise_iff_get] at hs hn ⊢
    intro i j hij
    have hle : (S.get i : Point) 0 ≤ (S.get j : Point) 0 := hs i j hij
    exact lt_of_le_of_ne hle (fun he =>
      hn i j hij (Subtype.ext (point_eq gp (S.get i).property (S.get j).property he)))
  · intro p
    change p ∈ S.map Subtype.val ↔ p ∈ Y
    constructor
    · intro h
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp h
      exact q.property
    · intro h
      apply List.mem_map.mpr
      exact ⟨⟨p,h⟩, (mem_sort r).mpr (mem_univ _), rfl⟩
  · change (S.map Subtype.val).length = Y.card
    rw [List.length_map]
    dsimp only [S]
    rw [length_sort, card_univ]
    exact Fintype.card_coe Y

theorem list_ends {L : List Point} (h : 2 ≤ L.length) :
    ∃ a M d, L = a :: (M ++ [d]) := by
  cases L with
  | nil => simp at h
  | cons a R =>
    induction R using List.reverseRecOn with
    | nil => simp at h
    | append_singleton M d _ => exact ⟨a,M,d,rfl⟩

theorem chain_polygon {X Y : Finset Point} (gp : GeneralPosition X)
    (hYX : Y ⊆ X) (hn : 2 ≤ Y.card) {s : Bool} (h : chain s Y) :
    if s then HasPolygon X 2 Y.card else HasPolygon X Y.card 2 := by
  have gy := gp_sub gp hYX
  obtain ⟨L, hL, hm, hlen⟩ := sorted_points gy
  obtain ⟨a, M, d, rfl⟩ := list_ends (by omega : 2 ≤ L.length)
  let P := a :: (M ++ [d])
  change P.Pairwise _ at hL
  change (∀ p, p ∈ P ↔ p ∈ Y) at hm
  change P.length = Y.card at hlen
  have had : a 0 < d 0 := (List.pairwise_cons.mp hL).1 d (by simp)
  have hh : [a,d].toFinset ⊆ P.toFinset := by
    intro p hp
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with he | he <;> subst p <;> simp [P]
  have hlast : P.getLast? = some d := by
    exact List.getLast?_eq_some_iff.mpr ⟨a :: M, rfl⟩
  have hends : (P.take 1 ++ P.reverse.take 1).toFinset = [a,d].toFinset := by
    simp [P, List.reverse_cons, List.reverse_append]
  have hY : P.toFinset = Y := by
    ext p
    simpa only [List.mem_toFinset] using hm p
  have hconv := convex_of_exposed (chain_exposed gy h)
  have hpair := pair_left_to_right had
  have hsp := slopes_pairwise h hL (fun p hp => (hm p).mp hp)
  have hmem {p : Point} (hp : p ∈ P) : p ∈ X := hYX ((hm p).mp hp)
  have hpairmem {p : Point} (hp : p ∈ [a,d]) : p ∈ X :=
    hmem (List.mem_toFinset.mp (hh (List.mem_toFinset.mpr hp)))
  cases s
  · have hcap : IsCap P := ⟨hL, hsp.imp (by simp [sign])⟩
    change HasPolygon X Y.card 2
    refine ⟨P, [a,d], hlen, rfl, hcap, hpair.2, rfl, hlast, ?_, ?_, ?_⟩
    · rw [hends, inter_eq_right.mpr hh]
    · intro p hp
      exact (List.mem_append.mp hp).elim hmem hpairmem
    · rw [List.toFinset_append, union_eq_left.mpr hh, hY]
      exact hconv
  · have hcup : IsCup P := ⟨hL, hsp.imp (by simp [sign])⟩
    change HasPolygon X 2 Y.card
    refine ⟨[a,d], P, rfl, hlen, hpair.1, hcup, rfl, hlast.symm, ?_, ?_, ?_⟩
    · rw [inter_eq_left.mpr hh]
      rfl
    · intro p hp
      exact (List.mem_append.mp hp).elim hpairmem hmem
    · rw [List.toFinset_append, union_eq_right.mpr hh, hY]
      exact hconv

theorem width_forces {X : Finset Point} (gp : GeneralPosition X) {n : ℕ} (hn : 2 ≤ n)
    (s : Bool) (hw : n ≤ width s X) :
    if s then HasPolygon X 2 n else HasPolygon X n 2 := by
  obtain ⟨Y, hYX, hY, he⟩ := width_attained s X
  obtain ⟨Z, hZY, hZ⟩ := exists_subset_card_eq (he.symm ▸ hw)
  have hp := chain_polygon gp (hZY.trans hYX) (hZ.symm ▸ hn) (chain_sub hY hZY)
  simpa only [hZ] using hp

end OMA.Polygon277192

open OMA.S_mo_277192 OMA.Polygon277192 in
theorem OMA.solution : type_of% @OMA.S_mo_277192.main := by
  intro k l hk hl X gp hcard
  by_cases hb : HasPolygon X 3 3
  · exact Or.inr (Or.inl hb)
  by_cases hu : l ≤ width true X
  · exact Or.inl (width_forces gp (by omega) true hu)
  by_cases hd : k ≤ width false X
  · exact Or.inr (Or.inr (width_forces gp (by omega) false hd))
  have hkl := Nat.mul_le_mul (show 2 ≤ k - 1 by omega) (show 2 ≤ l - 1 by omega)
  have hp := product_bound gp (by omega) (uniform_of_no_balanced gp hb)
  have hbound := Nat.mul_le_mul (show width true X ≤ l - 1 by omega)
    (show width false X ≤ k - 1 by omega)
  rw [Nat.mul_comm (l - 1) (k - 1)] at hbound
  omega
