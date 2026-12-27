module

public import SantaClaus134.Defs
public import SantaClaus134.Topology
public import SantaClaus134.Phases

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

noncomputable section

namespace SantaClaus134

open Classical

section ProductAndResidual

variable {P R : Type*} [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R]
variable {R_p : P → Finset R} {v : R → ℝ} {Q : Finset P}

/-- The set `Y_p` of uncovered thin items desired by player `p` outside `W`. -/
def uncoveredThin (R_p : P → Finset R) (v : R → ℝ) (W : Finset R) (p : P) : Finset R :=
  (R_p p).filter (fun i => IsThin v i ∧ i ∉ W)

omit [Fintype P] [DecidableEq P] [Fintype R] in
lemma mem_uncoveredThin {W : Finset R} {p : P} {i : R} :
    i ∈ uncoveredThin R_p v W p ↔ i ∈ R_p p ∧ IsThin v i ∧ i ∉ W := by
  simp [uncoveredThin]

omit [Fintype P] [Fintype R] in
/-- Helper: any bundle contained in `Y ⊆ Y_p` is a thin bundle disjoint from `W`, hence survives
in `G_*`. -/
private lemma bundle_in_Y_mem_verts (_hv : ∀ i, 0 ≤ v i)
    {stC : ThinState R_p v Q} {W : Finset R}
    (hcov : CoversRemoved stC W) {p : P} (hpQ : p ∈ Q)
    {Y : Finset R} (hY : Y ⊆ uncoveredThin R_p v W p)
    {f : Finset R} (hfY : f ⊆ Y) (hf : IsBundle R_p v p f) :
    (⟨(p, f), hpQ, hf, fun _i hi => (mem_uncoveredThin.mp (hY (hfY hi))).2.1⟩ : ThinVert R_p v Q) ∈
      stC.verts := by
  have hdisj : Disjoint f W := by
    rw [Finset.disjoint_left]
    intro i hi
    exact (mem_uncoveredThin.mp (hY (hfY hi))).2.2
  exact survives_of_disjoint hcov hdisj

/-- Lemma 5.1 (Product Lemma): if `Y ⊆ Y_p` has `1 ≤ v(Y) ≤ 2`, then there exists a minimum
cardinality bundle `e ⊆ Y` of `p` and pairwise disjoint nonempty groups `H x ⊆ Y` (`x ∈ e`)
such that the bundles of `p` inside `Y` are precisely the Cartesian product `{ e.image φ | ∀ x ∈ e, φ x ∈ H x }`.
In particular, `v(Y \ H x) < 1` for every `x ∈ e`. -/
theorem product_lemma (hv : ∀ i, 0 ≤ v i)
    {stC : ThinState R_p v Q} {W : Finset R}
    (hfin : stateEta stC < ⊤) (hcov : CoversRemoved stC W)
    (hstop : PhaseStopped P_C stC W)
    {p : P} (hpQ : p ∈ Q) {Y : Finset R}
    (hY : Y ⊆ uncoveredThin R_p v W p)
    (hY_ge : 1 ≤ setVal v Y) (hY_le : setVal v Y ≤ 2) :
    ∃ (e : Finset R) (H : R → Finset R),
      e ⊆ Y ∧
      IsThinBundle R_p v p e ∧
      e.Nonempty ∧
      (∀ x ∈ e, (H x).Nonempty ∧ H x ⊆ Y ∧ x ∈ H x) ∧
      (∀ x1 ∈ e, ∀ x2 ∈ e, x1 ≠ x2 → Disjoint (H x1) (H x2)) ∧
      (∀ φ : R → R, (∀ x ∈ e, φ x ∈ H x) → IsThinBundle R_p v p (e.image φ) ∧ e.image φ ⊆ Y) ∧
      (∀ g : Finset R, g ⊆ Y → IsBundle R_p v p g →
        (∀ x ∈ e, (g ∩ H x).card = 1) ∧ ∃ φ : R → R, (∀ x ∈ e, φ x ∈ H x) ∧ g = e.image φ) ∧
      (∀ x ∈ e, setVal v (Y \ H x) < 1) := by
  have hYR : Y ⊆ R_p p := fun i hi => (mem_uncoveredThin.mp (hY hi)).1
  have hYthin : ∀ i ∈ Y, IsThin v i := fun i hi => (mem_uncoveredThin.mp (hY hi)).2.1
  let B : Finset (Finset R) := Y.powerset.filter (fun f => IsBundle R_p v p f)
  have hBne : B.Nonempty := by
    rcases exists_bundle_subset hYR hY_ge with ⟨f, hfY, hf⟩
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hfY, hf⟩⟩
  -- Pick a minimum-cardinality bundle `e ⊆ Y` of player `p`.
  obtain ⟨e, heB, he_min⟩ := Finset.exists_min_image B Finset.card hBne
  have heY : e ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp heB).1
  have he_bdl : IsBundle R_p v p e := (Finset.mem_filter.mp heB).2
  have he_thin : IsThinBundle R_p v p e := ⟨he_bdl, fun i hi => hYthin i (heY hi)⟩
  have he_card_min : ∀ f : Finset R, f ⊆ Y → IsBundle R_p v p f → e.card ≤ f.card := fun f hfY hf =>
    he_min f (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hfY, hf⟩)
  let mkV : ∀ (f : Finset R), f ⊆ Y → IsBundle R_p v p f → ThinVert R_p v Q := fun f hfY hf =>
    ⟨(p, f), hpQ, hf, fun i hi => hYthin i (hfY hi)⟩
  let eV : ThinVert R_p v Q := mkV e heY he_bdl
  have heV_in : eV ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hY heY he_bdl
  -- For each `x ∈ e`, pick by (P2) a neighbor `h x` of `eV` with `e ∩ (h x) = {x}`.
  have hP2_choice : ∀ x : R, x ∈ e →
      ∃ h : ThinVert R_p v Q, stC.adj eV h ∧ e ∩ h.1.2 = {x} := fun x hx =>
    phaseC_P2 hv hfin hstop heV_in hx
  let hNbr : R → ThinVert R_p v Q := fun x =>
    if hx : x ∈ e then (hP2_choice x hx).choose else eV
  have hhNbr_adj : ∀ x (hx : x ∈ e), stC.adj eV (hNbr x) := fun x hx => by
    simp only [hNbr, hx, ↓reduceDIte]; exact (hP2_choice x hx).choose_spec.1
  have hhNbr_inter : ∀ x (hx : x ∈ e), e ∩ (hNbr x).1.2 = {x} := fun x hx => by
    simp only [hNbr, hx, ↓reduceDIte]; exact (hP2_choice x hx).choose_spec.2
  let H : R → Finset R := fun x => (hNbr x).1.2 ∩ Y
  -- Basic properties of `H x`:
  have hx_in_H : ∀ x ∈ e, x ∈ H x := by
    intro x hx
    have hx_inter : x ∈ e ∩ (hNbr x).1.2 := (hhNbr_inter x hx).symm ▸ Finset.mem_singleton_self x
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx_inter).2, heY hx⟩
  -- Claim 1: every bundle `f ⊆ Y` satisfies `(f ∩ H x).card = 1` for every `x ∈ e`.
  have hclaim1 : ∀ f : Finset R, f ⊆ Y → IsBundle R_p v p f →
      ∀ x ∈ e, (f ∩ H x).card = 1 := by
    intro f hfY hf x hx
    have hEq_inter : f ∩ H x = f ∩ (hNbr x).1.2 := by
      ext z; simp only [H, Finset.mem_inter]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, hfY h1⟩⟩
    rw [hEq_inter]
    by_cases hfe : f = e
    · subst hfe; rw [hhNbr_inter x hx, Finset.card_singleton]
    · let fV := mkV f hfY hf
      have hfV_in : fV ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hY hfY hf
      have hef_ne : eV ≠ fV := fun h => hfe (congrArg (fun u : ThinVert R_p v Q => u.1.2) h).symm
      have hle2 : setVal v (eV.1.2 ∪ fV.1.2) ≤ 2 :=
        le_trans (setVal_mono hv (Finset.union_subset heY hfY)) hY_le
      have hnd := phaseC_P3 hv hfin hstop hef_ne rfl hfV_in hle2 (hhNbr_adj x hx)
      have hge1 : 1 ≤ ((hNbr x).1.2 ∩ f).card := by
        rcases Finset.not_disjoint_iff.mp hnd with ⟨z, hz1, hz2⟩
        exact Finset.one_le_card.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
      have hle1 : ((hNbr x).1.2 ∩ f).card ≤ 1 :=
        phaseC_P1_same_player hv hfin hstop (hhNbr_adj x hx) hfV_in rfl
      rw [Finset.inter_comm]
      omega
  -- Helper: replacement cover lemma: if `fV` is a minimum-cardinality bundle in `Y`, `h` is adjacent to `fV`
  -- with `f ∩ h = {z}`, and `y ∈ h ∩ Y`, then `insert y (f.erase z)` is a bundle of `p` in `Y`!
  have hreplace : ∀ {f : Finset R} (hfY : f ⊆ Y) (hf : IsBundle R_p v p f)
      (hf_card : f.card = e.card)
      {h : ThinVert R_p v Q} (hadj : stC.adj (mkV f hfY hf) h)
      {z : R} (hz : f ∩ h.1.2 = {z}) {y : R} (hyh : y ∈ h.1.2) (hyY : y ∈ Y),
      IsBundle R_p v p (insert y (f.erase z)) ∧ insert y (f.erase z) ⊆ Y := by
    intro f hfY hf hf_card h hadj z hz y hyh hyY
    have hz_in : z ∈ f ∩ h.1.2 := hz.symm ▸ Finset.mem_singleton_self z
    have hzf : z ∈ f := (Finset.mem_inter.mp hz_in).1
    have hzh : z ∈ h.1.2 := (Finset.mem_inter.mp hz_in).2
    have hsubY : insert y (f.erase z) ⊆ Y :=
      Finset.insert_subset hyY (Finset.Subset.trans (Finset.erase_subset z f) hfY)
    by_cases hyz : y = z
    · subst hyz
      rw [Finset.insert_erase hzf]
      exact ⟨hf, hfY⟩
    · have hynf : y ∉ f := by
        intro hyf
        have : y ∈ f ∩ h.1.2 := Finset.mem_inter.mpr ⟨hyf, hyh⟩
        rw [hz, Finset.mem_singleton] at this
        exact hyz this
      have hge1 : 1 ≤ setVal v (insert y (f.erase z)) := by
        by_contra hlt1
        push Not at hlt1
        have hcov_sub : f ∪ h.1.2 ⊆ insert y (f.erase z) ∪ h.1.2.erase y := by
          intro w hw
          rcases Finset.mem_union.mp hw with hwf | hwh
          · by_cases hwz : w = z
            · subst hwz
              exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨Ne.symm hyz, hzh⟩)
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwz, hwf⟩))
          · by_cases hwy : w = y
            · subst hwy
              exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwy, hwh⟩)
        have hlt2 : setVal v (f ∪ h.1.2) < 2 := by
          have h1 := setVal_mono hv hcov_sub
          have h2 := setVal_union_le hv (insert y (f.erase z)) (h.1.2.erase y)
          have h3 : setVal v (h.1.2.erase y) < 1 := h.2.2.1.2.2 _ (Finset.erase_ssubset hyh)
          linarith
        have hexp : AllowedSeq stC (stC.explodeEdge (mkV f hfY hf) h) 1 :=
          AllowedSeq.exp hadj (hstop.1 _ _ hadj) (AllowedSeq.refl _)
        have hgt2 := phaseC_cover_val_gt hv hstop le_rfl hexp (C := f ∪ h.1.2)
          (fun i hi => by
            rcases Finset.mem_union.mp hi with h1 | h2
            · exact hYthin i (hfY h1)
            · exact h.2.2.2 i h2)
          (fun u hu hrem => explode_removed_cover hu hrem)
        push_cast at hgt2
        linarith
      rcases exists_bundle_subset (Finset.Subset.trans hsubY hYR) hge1 with ⟨g, hg_sub, hg_bdl⟩
      have hcard_ins : (insert y (f.erase z)).card = e.card := by
        rw [Finset.card_insert_of_notMem (fun h => hynf (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hzf, hf_card]
        have : 1 ≤ e.card := Finset.one_le_card.mpr (bundle_nonempty he_bdl)
        omega
      have hg_card_ge : e.card ≤ g.card := he_card_min g (Finset.Subset.trans hg_sub hsubY) hg_bdl
      have hg_eq : g = insert y (f.erase z) :=
        Finset.eq_of_subset_of_card_le hg_sub (by omega)
      exact ⟨hg_eq ▸ hg_bdl, hsubY⟩
  -- Claim 2: for every `x ∈ e` and `y ∈ H x`, `insert y (e.erase x)` is a bundle of `p` in `Y`.
  have hclaim2 : ∀ x ∈ e, ∀ y ∈ H x,
      IsBundle R_p v p (insert y (e.erase x)) ∧ insert y (e.erase x) ⊆ Y := fun x hx y hy =>
    hreplace heY he_bdl rfl (hhNbr_adj x hx) (hhNbr_inter x hx)
      (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2
  -- Claim 3: `H x1` and `H x2` are disjoint for `x1 ≠ x2` in `e`.
  have hclaim3 : ∀ x1 ∈ e, ∀ x2 ∈ e, x1 ≠ x2 → Disjoint (H x1) (H x2) := by
    intro x1 hx1 x2 hx2 h12
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    have hx1_not2 : x1 ∉ H x2 := by
      intro hmem
      have : x1 ∈ e ∩ (hNbr x2).1.2 := Finset.mem_inter.mpr ⟨hx1, (Finset.mem_inter.mp hmem).1⟩
      rw [hhNbr_inter x2 hx2, Finset.mem_singleton] at this
      exact h12 this
    have hx2_not1 : x2 ∉ H x1 := by
      intro hmem
      have : x2 ∈ e ∩ (hNbr x1).1.2 := Finset.mem_inter.mpr ⟨hx2, (Finset.mem_inter.mp hmem).1⟩
      rw [hhNbr_inter x1 hx1, Finset.mem_singleton] at this
      exact h12 this.symm
    have hy_ne_x2 : y ≠ x2 := fun h => hx2_not1 (h ▸ hy1)
    rcases hclaim2 x1 hx1 y hy1 with ⟨hbdl', hsub'⟩
    have hc1 := hclaim1 (insert y (e.erase x1)) hsub' hbdl' x2 hx2
    have hsub2 : ({x2, y} : Finset R) ⊆ insert y (e.erase x1) ∩ H x2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h12.symm, hx2⟩), hx_in_H _ hx2⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hy2⟩
    have hge2 : 2 ≤ (insert y (e.erase x1) ∩ H x2).card := by
      have := Finset.card_le_card hsub2
      rwa [Finset.card_pair hy_ne_x2.symm] at this
    omega
  -- Claim 4: one-coordinate swap on any product choice `f = e.image φ` already known to be a bundle!
  have hclaim4 : ∀ (φ : R → R), (∀ x ∈ e, φ x ∈ H x) → IsBundle R_p v p (e.image φ) →
      ∀ x ∈ e, ∀ y ∈ H x, IsBundle R_p v p (e.image (Function.update φ x y)) := by
    intro φ hφ hf_bdl x hx y hy
    have hφ_inj : Set.InjOn φ e := by
      intro a ha b hb hab
      by_contra hne
      exact Finset.disjoint_left.mp (hclaim3 a ha b hb hne) (hφ a ha) (hab ▸ hφ b hb)
    have hfY : e.image φ ⊆ Y := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
      exact (Finset.mem_inter.mp (hφ a ha)).2
    have hf_card : (e.image φ).card = e.card := Finset.card_image_of_injOn hφ_inj
    have hupd_eq : e.image (Function.update φ x y) = insert y ((e.image φ).erase (φ x)) := by
      ext z
      simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨a, ha, rfl⟩
        by_cases hax : a = x
        · subst hax; left; simp
        · right
          refine ⟨fun hEq => hax (hφ_inj ha hx (by simpa [hax] using hEq)), ⟨a, ha, by simp [hax]⟩⟩
      · rintro (rfl | ⟨hne, a, ha, rfl⟩)
        · exact ⟨x, hx, by simp⟩
        · have hax : a ≠ x := fun h => hne (by rw [h])
          exact ⟨a, ha, by simp [hax]⟩
    rw [hupd_eq]
    by_cases hyφ : y = φ x
    · rw [hyφ, Finset.insert_erase (Finset.mem_image.mpr ⟨x, hx, rfl⟩)]
      exact hf_bdl
    · let fV := mkV (e.image φ) hfY hf_bdl
      have hfV_in : fV ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hY hfY hf_bdl
      rcases phaseC_P2 hv hfin hstop hfV_in (Finset.mem_image.mpr ⟨x, hx, rfl⟩) with
        ⟨h', hadj', hinter'⟩
      -- Find `x0 ∈ e` with `e ∩ h'.1.2 = {x0}`!
      have hex0 : ∃ x0 ∈ e, e ∩ h'.1.2 = {x0} := by
        by_cases hfe : e.image φ = e
        · have hx_in_e : φ x ∈ e := hfe ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
          exact ⟨φ x, hx_in_e, hfe ▸ hinter'⟩
        · have hne : fV ≠ eV := fun h => hfe (congrArg (fun u : ThinVert R_p v Q => u.1.2) h)
          have hle2 : setVal v (fV.1.2 ∪ eV.1.2) ≤ 2 :=
            le_trans (setVal_mono hv (Finset.union_subset hfY heY)) hY_le
          have hnd := phaseC_P3 hv hfin hstop hne rfl heV_in hle2 hadj'
          have hge1 : 1 ≤ (h'.1.2 ∩ e).card := by
            rcases Finset.not_disjoint_iff.mp hnd with ⟨z, hz1, hz2⟩
            exact Finset.one_le_card.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
          have hle1 : (h'.1.2 ∩ e).card ≤ 1 :=
            phaseC_P1_same_player hv hfin hstop hadj' heV_in rfl
          have hc1 : (e ∩ h'.1.2).card = 1 := by rw [Finset.inter_comm]; omega
          rcases Finset.card_eq_one.mp hc1 with ⟨x0, hx0⟩
          have hx0e : x0 ∈ e := (Finset.mem_inter.mp (hx0.symm ▸ Finset.mem_singleton_self x0)).1
          exact ⟨x0, hx0e, hx0⟩
      rcases hex0 with ⟨x0, hx0, hx0_inter⟩
      -- Prove `H x0 ⊆ h'.1.2`!
      have hHx0_sub : H x0 ⊆ h'.1.2 := by
        intro w hw
        by_cases hwx0 : w = x0
        · subst hwx0
          exact (Finset.mem_inter.mp (hx0_inter.symm ▸ Finset.mem_singleton_self w)).2
        · rcases hclaim2 x0 hx0 w hw with ⟨he'_bdl, he'_Y⟩
          let e'V := mkV (insert w (e.erase x0)) he'_Y he'_bdl
          have he'V_in : e'V ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hY he'_Y he'_bdl
          have hnd_e' : ¬ Disjoint h'.1.2 (insert w (e.erase x0)) := by
            by_cases hEq : insert w (e.erase x0) = e.image φ
            · rw [hEq]
              exact fun hd => (stC.sub_orig hadj').2 hd.symm
            · have hne : fV ≠ e'V := fun h => hEq (congrArg (fun u : ThinVert R_p v Q => u.1.2) h).symm
              have hle2 : setVal v (fV.1.2 ∪ e'V.1.2) ≤ 2 :=
                le_trans (setVal_mono hv (Finset.union_subset hfY he'_Y)) hY_le
              exact phaseC_P3 hv hfin hstop hne rfl he'V_in hle2 hadj'
          rcases Finset.not_disjoint_iff.mp hnd_e' with ⟨z, hzh', hze'⟩
          rcases Finset.mem_insert.mp hze' with rfl | hz_er
          · exact hzh'
          · exfalso
            have hz_inter : z ∈ e ∩ h'.1.2 := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz_er, hzh'⟩
            rw [hx0_inter, Finset.mem_singleton] at hz_inter
            exact (Finset.mem_erase.mp hz_er).1 hz_inter
      -- Now `φ x0 ∈ H x0 ⊆ h'.1.2` and `φ x0 ∈ e.image φ`, forcing `φ x0 = φ x` and hence `x0 = x`!
      have hφx0_in : φ x0 ∈ e.image φ ∩ h'.1.2 :=
        Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x0, hx0, rfl⟩, hHx0_sub (hφ x0 hx0)⟩
      rw [hinter', Finset.mem_singleton] at hφx0_in
      have hx0_eq : x0 = x := hφ_inj hx0 hx hφx0_in
      subst hx0_eq
      exact (hreplace hfY hf_bdl hf_card hadj' hinter' (hHx0_sub hy) (Finset.mem_inter.mp hy).2).1
  -- Claim 5: by induction on `{ x ∈ e | φ x ≠ x }.card`, EVERY choice `φ` produces a bundle!
  have hclaim5 : ∀ (φ : R → R), (∀ x ∈ e, φ x ∈ H x) →
      IsThinBundle R_p v p (e.image φ) ∧ e.image φ ⊆ Y := by
    have hind : ∀ (d : ℕ) (φ : R → R),
        (∀ x ∈ e, φ x ∈ H x) → (e.filter (fun x => φ x ≠ x)).card = d →
        IsBundle R_p v p (e.image φ) := by
      intro d
      induction d with
      | zero =>
        intro φ _ h0
        have hEq : e.image φ = e := by
          ext z
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hx, rfl⟩
            have hfx : φ x = x := by
              by_contra hne
              have : x ∈ e.filter (fun x => φ x ≠ x) := Finset.mem_filter.mpr ⟨hx, hne⟩
              rw [Finset.card_eq_zero.mp h0] at this
              exact Finset.notMem_empty _ this
            rwa [hfx]
          · intro hz
            have hfz : φ z = z := by
              by_contra hne
              have : z ∈ e.filter (fun x => φ x ≠ x) := Finset.mem_filter.mpr ⟨hz, hne⟩
              rw [Finset.card_eq_zero.mp h0] at this
              exact Finset.notMem_empty _ this
            exact ⟨z, hz, hfz⟩
        rw [hEq]; exact he_bdl
      | succ d ih =>
        intro φ hφ hcard
        have hne : (e.filter (fun x => φ x ≠ x)).Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨x0, hx0_mem⟩
        have hx0 : x0 ∈ e := (Finset.mem_filter.mp hx0_mem).1
        have hφx0 : φ x0 ≠ x0 := (Finset.mem_filter.mp hx0_mem).2
        let φ' : R → R := Function.update φ x0 x0
        have hφ'_H : ∀ x ∈ e, φ' x ∈ H x := by
          intro x hx
          by_cases hxx0 : x = x0
          · subst hxx0; simp [φ', hx_in_H x hx]
          · simp [φ', hxx0, hφ x hx]
        have hfilt_eq : e.filter (fun x => φ' x ≠ x) = (e.filter (fun x => φ x ≠ x)).erase x0 := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, φ']
          by_cases hxx0 : x = x0
          · subst hxx0; simp
          · simp [hxx0]
        have hcard' : (e.filter (fun x => φ' x ≠ x)).card = d := by
          rw [hfilt_eq, Finset.card_erase_of_mem hx0_mem, hcard]; omega
        have hbdl' := ih φ' hφ'_H hcard'
        have hupd : Function.update φ' x0 (φ x0) = φ := by
          ext x
          by_cases hxx0 : x = x0
          · subst hxx0; simp [φ']
          · simp [φ', hxx0]
        rw [← hupd]
        exact hclaim4 φ' hφ'_H hbdl' x0 hx0 (φ x0) (hφ x0 hx0)
    intro φ hφ
    have hsub : e.image φ ⊆ Y := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      exact (Finset.mem_inter.mp (hφ x hx)).2
    have hbdl := hind _ φ hφ rfl
    exact ⟨⟨hbdl, fun i hi => hYthin i (hsub hi)⟩, hsub⟩
  -- Assemble all conclusions!
  refine ⟨e, H, heY, he_thin, bundle_nonempty he_bdl, ?_, hclaim3, hclaim5, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hx_in_H x hx⟩, Finset.inter_subset_right, hx_in_H x hx⟩
  · intro g hgY hg_bdl
    refine ⟨hclaim1 g hgY hg_bdl, ?_⟩
    have hex : ∀ x : R, x ∈ e → ∃ y, y ∈ g ∩ H x := fun x hx =>
      Finset.card_pos.mp (by rw [hclaim1 g hgY hg_bdl x hx]; omega)
    let φ : R → R := fun x => if hx : x ∈ e then (hex x hx).choose else x
    have hφ_H : ∀ x ∈ e, φ x ∈ H x := fun x hx => by
      simp only [φ, hx, ↓reduceDIte]; exact (Finset.mem_inter.mp (hex x hx).choose_spec).2
    have hφ_g : e.image φ ⊆ g := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
      simp only [φ, hx, ↓reduceDIte]
      exact (Finset.mem_inter.mp (hex x hx).choose_spec).1
    have hbdl_img := (hclaim5 φ hφ_H).1.1
    have hg_eq : g = e.image φ := by
      by_contra hne
      have hss : e.image φ ⊂ g := Finset.ssubset_iff_subset_ne.mpr ⟨hφ_g, Ne.symm hne⟩
      have hlt := hg_bdl.2.2 _ hss
      linarith [hbdl_img.2.1]
    exact ⟨φ, hφ_H, hg_eq⟩
  · intro x hx
    by_contra hge1
    push Not at hge1
    have hsubY : Y \ H x ⊆ Y := Finset.sdiff_subset
    rcases exists_bundle_subset (Finset.Subset.trans hsubY hYR) hge1 with ⟨g, hg_sub, hg_bdl⟩
    have hc1 := hclaim1 g (Finset.Subset.trans hg_sub hsubY) hg_bdl x hx
    have hempty : g ∩ H x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact (Finset.mem_sdiff.mp (hg_sub (Finset.mem_inter.mp hz).1)).2 (Finset.mem_inter.mp hz).2
    rw [hempty, Finset.card_empty] at hc1
    omega

/-- Helper: given a finite set `S` of total value `≥ 1` whose two largest items `b, c` satisfy
`v b + v c < 1`, there exists an inclusion-minimal bundle `e ⊆ S` with `b, c ∈ e`, `|e| ≥ 3`,
and `v(e) < 1 + v c`. -/
private lemma exists_greedy_upper_bundle {S : Finset R}
    (hS_ge : 1 ≤ setVal v S) {b c : R} (hb : b ∈ S) (hc : c ∈ S) (hbc : b ≠ c)
    (hb_max : ∀ x ∈ S, v x ≤ v b) (hc_max : ∀ x ∈ S.erase b, v x ≤ v c)
    (hbc_lt : v b + v c < 1) :
    ∃ e ⊆ S, b ∈ e ∧ c ∈ e ∧ 3 ≤ e.card ∧ 1 ≤ setVal v e ∧
      (∀ x ∈ e, setVal v (e.erase x) < 1) ∧ setVal v e < 1 + v c := by
  let U : Finset (Finset R) := S.powerset.filter (fun A =>
    {b, c} ⊆ A ∧ setVal v A < 1 ∧ ∀ x ∈ A, ∀ y ∈ S, y ∉ A → v y ≤ v x)
  have hUne : U.Nonempty := by
    refine ⟨{b, c}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, Finset.Subset.rfl, ?_, ?_⟩⟩
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [setVal_insert v (Finset.notMem_singleton.mpr hbc), setVal_singleton]; exact hbc_lt
    · intro x hx y hy hyA
      have hyb : y ≠ b := fun h => hyA (by rw [h]; exact Finset.mem_insert_self b _)
      have hy_le_c : v y ≤ v c := hc_max y (Finset.mem_erase.mpr ⟨hyb, hy⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact le_trans hy_le_c (hb_max c hc)
      · exact hy_le_c
  obtain ⟨A, hAU, hA_max⟩ := Finset.exists_max_image U Finset.card hUne
  have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hAU).1
  rcases (Finset.mem_filter.mp hAU).2 with ⟨hbcA, hAlt1, hAup⟩
  have hrem_ne : (S \ A).Nonempty := by
    by_contra hE
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hE
    have hEq : A = S := Finset.Subset.antisymm hAS hE
    rw [hEq] at hAlt1
    linarith
  obtain ⟨z, hz_mem, hz_max⟩ := Finset.exists_max_image (S \ A) v hrem_ne
  have hzS : z ∈ S := (Finset.mem_sdiff.mp hz_mem).1
  have hzA : z ∉ A := (Finset.mem_sdiff.mp hz_mem).2
  let e := insert z A
  have heS : e ⊆ S := Finset.insert_subset hzS hAS
  have hbA : b ∈ A := hbcA (Finset.mem_insert_self b _)
  have hcA : c ∈ A := hbcA (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have hcard3 : 3 ≤ e.card := by
    have h2 : 2 ≤ A.card := by
      have := Finset.card_le_card hbcA
      rwa [Finset.card_pair hbc] at this
    rw [Finset.card_insert_of_notMem hzA]; omega
  have he_ge1 : 1 ≤ setVal v e := by
    by_contra hlt1
    push Not at hlt1
    have heU : e ∈ U := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr heS,
        Finset.Subset.trans hbcA (Finset.subset_insert z A), hlt1, ?_⟩
      intro x hx y hy hye
      have hyA : y ∉ A := fun h => hye (Finset.mem_insert_of_mem h)
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact hz_max y (Finset.mem_sdiff.mpr ⟨hy, hyA⟩)
      · exact hAup x hxA y hy hyA
    have hle := hA_max e heU
    rw [Finset.card_insert_of_notMem hzA] at hle
    omega
  have hvz_le_c : v z ≤ v c := hAup c hcA z hzS hzA
  have he_lt : setVal v e < 1 + v c := by
    rw [setVal_insert v hzA]; linarith
  have he_min : ∀ x ∈ e, setVal v (e.erase x) < 1 := by
    intro x hx
    have hsum_e := setVal_erase_add v hx
    have hsum_z : setVal v e = v z + setVal v A := setVal_insert v hzA
    have hvz_le_x : v z ≤ v x := by
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact le_rfl
      · exact hAup x hxA z hzS hzA
    linarith
  exact ⟨e, heS, Finset.mem_insert_of_mem hbA, Finset.mem_insert_of_mem hcA,
    hcard3, he_ge1, he_min, he_lt⟩

/-- Lemma 5.2 (Residual value bound): for every player `p ∈ Q`, `v(Y_p) ≤ 2`. -/
theorem residual_value_bound (hv : ∀ i, 0 ≤ v i)
    {stC : ThinState R_p v Q} {W : Finset R}
    (hfin : stateEta stC < ⊤) (hcov : CoversRemoved stC W)
    (hstop : PhaseStopped P_C stC W)
    {p : P} (hpQ : p ∈ Q) :
    setVal v (uncoveredThin R_p v W p) ≤ 2 := by
  by_contra hgt2
  push Not at hgt2
  let Yp := uncoveredThin R_p v W p
  have hYp_sub : Yp ⊆ uncoveredThin R_p v W p := Finset.Subset.rfl
  have hYpR : ∀ i ∈ Yp, i ∈ R_p p := fun i hi => (mem_uncoveredThin.mp hi).1
  have hYp_thin : ∀ i ∈ Yp, IsThin v i := fun i hi => (mem_uncoveredThin.mp hi).2.1
  -- Pick the three largest items `a ≥ b ≥ c` of `Y_p`.
  have hYp_ne : Yp.Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    change 2 < setVal v Yp at hgt2
    rw [hE, setVal_empty] at hgt2; norm_num at hgt2
  obtain ⟨a, ha_in, ha_max⟩ := Finset.exists_max_image Yp v hYp_ne
  have hva_lt1 : v a < 1 := hYp_thin a ha_in
  have hYa_gt1 : 1 < setVal v (Yp.erase a) := by
    have := setVal_erase_add v ha_in; linarith
  have hYa_ne : (Yp.erase a).Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE, setVal_empty] at hYa_gt1; norm_num at hYa_gt1
  obtain ⟨b, hb_in, hb_max⟩ := Finset.exists_max_image (Yp.erase a) v hYa_ne
  have hba_ne : b ≠ a := Finset.ne_of_mem_erase hb_in
  have hb_Yp : b ∈ Yp := Finset.mem_of_mem_erase hb_in
  have hvb_lt1 : v b < 1 := hYp_thin b hb_Yp
  have hYab_gt0 : 0 < setVal v ((Yp.erase a).erase b) := by
    have := setVal_erase_add v hb_in; linarith
  have hYab_ne : ((Yp.erase a).erase b).Nonempty := by
    by_contra hE; rw [Finset.not_nonempty_iff_eq_empty] at hE
    rw [hE, setVal_empty] at hYab_gt0; norm_num at hYab_gt0
  obtain ⟨c, hc_in, hc_max⟩ := Finset.exists_max_image ((Yp.erase a).erase b) v hYab_ne
  have hcb_ne : c ≠ b := Finset.ne_of_mem_erase hc_in
  have hc_Ya : c ∈ Yp.erase a := Finset.mem_of_mem_erase hc_in
  have hca_ne : c ≠ a := Finset.ne_of_mem_erase hc_Ya
  have hc_Yp : c ∈ Yp := Finset.mem_of_mem_erase hc_Ya
  have hvc_lt1 : v c < 1 := hYp_thin c hc_Yp
  have hvb_le_a : v b ≤ v a := ha_max b hb_Yp
  have hvc_le_b : v c ≤ v b := hb_max c hc_Ya
  -- Helper: make a thin pair `{x, y} ⊆ Yp` with `v x + v y ≥ 1` into a surviving `ThinVert`.
  have hmk_pair : ∀ {x y : R}, x ∈ Yp → y ∈ Yp → x ≠ y → 1 ≤ v x + v y →
      IsThinBundle R_p v p {x, y} := by
    intro x y hx hy hxy hge
    refine ⟨(isBundle_iff_erase_lt hv).mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact hYpR _ (by assumption)
    · rw [setVal_insert v (Finset.notMem_singleton.mpr hxy), setVal_singleton]; exact hge
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz
      · rw [hz, Finset.erase_insert (Finset.notMem_singleton.mpr hxy), setVal_singleton]; exact hYp_thin y hy
      · have h1 : ({x, y} : Finset R).erase y = {x} := by
          ext w
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hwy, hwx | hwy'⟩
            · exact hwx
            · exact (hwy hwy').elim
          · rintro rfl
            exact ⟨hxy, Or.inl rfl⟩
        rw [hz, h1, setVal_singleton]; exact hYp_thin x hx
    · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact hYp_thin _ (by assumption)
  -- Step 1: prove `1 ≤ v b + v c`.
  have hbc_ge1 : 1 ≤ v b + v c := by
    by_contra hbc_lt
    push Not at hbc_lt
    rcases exists_greedy_upper_bundle (le_of_lt hYa_gt1) hb_in hc_Ya hcb_ne.symm
      hb_max hc_max hbc_lt with ⟨e, heYa, hb_e, hc_e, he_card3, he_ge1, he_min, he_lt⟩
    have heYp : e ⊆ Yp := Finset.Subset.trans heYa (Finset.erase_subset a Yp)
    have he_bdl : IsBundle R_p v p e :=
      (isBundle_iff_erase_lt hv).mpr ⟨fun i hi => hYpR i (heYp hi), he_ge1, he_min⟩
    have he_thin : IsThinBundle R_p v p e := ⟨he_bdl, fun i hi => hYp_thin i (heYp hi)⟩
    have ha_not_e : a ∉ e := fun h => (Finset.mem_erase.mp (heYa h)).1 rfl
    by_cases hac_ge1 : 1 ≤ v a + v c
    · -- Case 1a: `a + c ≥ 1`, so `{a, b}` and `{a, c}` are surviving bundles with `v({a, b, c}) < 2`.
      have hab_thin := hmk_pair ha_in hb_Yp hba_ne.symm (by linarith)
      have hac_thin := hmk_pair ha_in hc_Yp hca_ne.symm hac_ge1
      let abV : ThinVert R_p v Q := ⟨(p, {a, b}), hpQ, hab_thin⟩
      let acV : ThinVert R_p v Q := ⟨(p, {a, c}), hpQ, hac_thin⟩
      let eV : ThinVert R_p v Q := ⟨(p, e), hpQ, he_thin⟩
      have habV_in : abV ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hYp_sub
        (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        hab_thin.1
      have hacV_in : acV ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hYp_sub
        (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
        hac_thin.1
      have heV_in : eV ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hYp_sub heYp he_bdl
      rcases phaseC_P2 hv hfin hstop habV_in (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) with
        ⟨h, hadj, hinter⟩
      have hab_ne_ac : abV ≠ acV := by
        intro hEq
        have hb_ac : b ∈ ({a, c} : Finset R) := by
          have : b ∈ abV.1.2 := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          rw [hEq] at this; exact this
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb_ac
        rcases hb_ac with h1 | h2
        · exact hba_ne h1
        · exact hcb_ne h2.symm
      have hunion_le : setVal v (abV.1.2 ∪ acV.1.2) ≤ 2 := by
        have hEq : ({a, b} : Finset R) ∪ {a, c} = insert a (insert b {c}) := by
          ext z; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
        change setVal v (({a, b} : Finset R) ∪ {a, c}) ≤ 2
        rw [hEq, setVal_insert v (by simp [hba_ne.symm, hca_ne.symm]),
          setVal_insert v (Finset.notMem_singleton.mpr hcb_ne.symm), setVal_singleton]
        linarith
      have hnd := phaseC_P3 hv hfin hstop hab_ne_ac rfl hacV_in hunion_le hadj
      rcases Finset.not_disjoint_iff.mp hnd with ⟨z, hzh, hzac⟩
      have ha_nh : a ∉ h.1.2 := by
        intro hah
        have : a ∈ ({a, b} : Finset R) ∩ h.1.2 := Finset.mem_inter.mpr ⟨Finset.mem_insert_self a _, hah⟩
        rw [hinter, Finset.mem_singleton] at this
        exact hba_ne this.symm
      have hc_h : c ∈ h.1.2 := by
        simp only [acV, Finset.mem_insert, Finset.mem_singleton] at hzac
        rcases hzac with rfl | rfl
        · exact (ha_nh hzh).elim
        · exact hzh
      have hb_h : b ∈ h.1.2 :=
        (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self b)).2
      have hle1 : (h.1.2 ∩ e).card ≤ 1 := phaseC_P1_same_player hv hfin hstop hadj heV_in rfl
      have hsub2 : ({b, c} : Finset R) ⊆ h.1.2 ∩ e := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩
      have hge2 : 2 ≤ (h.1.2 ∩ e).card := by
        have := Finset.card_le_card hsub2
        rwa [Finset.card_pair hcb_ne.symm] at this
      omega
    · -- Case 1b: `a + c < 1`. Apply Product Lemma to `Y = insert a e`!
      push Not at hac_ge1
      let Y := insert a e
      have hY_sub : Y ⊆ uncoveredThin R_p v W p := Finset.insert_subset ha_in heYp
      have hY_ge1 : 1 ≤ setVal v Y := by
        rw [setVal_insert v ha_not_e]; linarith [hv a]
      have hY_le2 : setVal v Y ≤ 2 := by
        rw [setVal_insert v ha_not_e]; linarith
      rcases product_lemma hv hfin hcov hstop hpQ hY_sub hY_ge1 hY_le2 with
        ⟨e0, H, he0Y, _, _, _, hdisj, _, hback, _⟩
      -- Since `e ⊆ Y` is a bundle, `e` has cardinality `e0.card`, so `e0.card = e.card ≥ 3`!
      rcases hback e (Finset.subset_insert a e) he_bdl with ⟨he_hits, φ, hφH, he_eq⟩
      have hφ_inj : Set.InjOn φ e0 := by
        intro x1 hx1 x2 hx2 hEq
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj x1 hx1 x2 hx2 hne) (hφH x1 hx1) (hEq ▸ hφH x2 hx2)
      have he0_card : e0.card = e.card := by
        rw [he_eq, Finset.card_image_of_injOn hφ_inj]
      -- Show `a ∈ H x` for EVERY `x ∈ e0`!
      have ha_in_all : ∀ x ∈ e0, a ∈ H x := by
        intro x hx
        have hφx_in_e : φ x ∈ e := he_eq ▸ Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hrep_ge1 : 1 ≤ setVal v (insert a (e.erase (φ x))) := by
          have ha_ner : a ∉ e.erase (φ x) := fun h => ha_not_e (Finset.mem_of_mem_erase h)
          rw [setVal_insert v ha_ner]
          have hsum := setVal_erase_add v hφx_in_e
          have hle_a : v (φ x) ≤ v a := ha_max (φ x) (heYp hφx_in_e)
          linarith
        have hrep_subY : insert a (e.erase (φ x)) ⊆ Y :=
          Finset.insert_subset (Finset.mem_insert_self a e)
            (Finset.Subset.trans (Finset.erase_subset _ e) (Finset.subset_insert a e))
        rcases exists_bundle_subset (fun i hi => hYpR i (hY_sub (hrep_subY hi))) hrep_ge1 with
          ⟨f, hf_sub, hf_bdl⟩
        have hf_hit := (hback f (Finset.Subset.trans hf_sub hrep_subY) hf_bdl).1 x hx
        rcases Finset.card_pos.mp (by omega : 0 < (f ∩ H x).card) with ⟨z, hz⟩
        have hzf : z ∈ f := (Finset.mem_inter.mp hz).1
        have hzH : z ∈ H x := (Finset.mem_inter.mp hz).2
        rcases Finset.mem_insert.mp (hf_sub hzf) with rfl | hz_er
        · exact hzH
        · exfalso
          -- `z ∈ e.erase (φ x)` and `z ∈ H x`, contradicting `e ∩ H x = {φ x}`!
          have h1 : φ x ∈ e ∩ H x := Finset.mem_inter.mpr ⟨hφx_in_e, hφH x hx⟩
          have h2 : z ∈ e ∩ H x := Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz_er, hzH⟩
          have hne_z : z ≠ φ x := (Finset.mem_erase.mp hz_er).1
          have hge2 : 2 ≤ (e ∩ H x).card := by
            have hsub2 : ({z, φ x} : Finset R) ⊆ e ∩ H x := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl <;> assumption
            have := Finset.card_le_card hsub2
            rwa [Finset.card_pair hne_z] at this
          have hc1 := he_hits x hx
          omega
      -- Since `e0.card ≥ 3 ≥ 2`, pick `x1 ≠ x2` in `e0`; `a ∈ H x1 ∩ H x2`, contradicting disjointness!
      rcases Finset.one_lt_card.mp (by omega : 1 < e0.card) with ⟨x1, hx1, x2, hx2, h12⟩
      exact Finset.disjoint_left.mp (hdisj x1 hx1 x2 hx2 h12) (ha_in_all x1 hx1) (ha_in_all x2 hx2)
  -- Step 2: Now `1 ≤ v b + v c`, so `{c, a}`, `{c, b}`, `{a, b}` are surviving thin bundles!
  have hca_thin := hmk_pair hc_Yp ha_in hca_ne (by linarith)
  have hcb_thin := hmk_pair hc_Yp hb_Yp hcb_ne (by linarith)
  have hab_thin := hmk_pair ha_in hb_Yp hba_ne.symm (by linarith)
  let caV : ThinVert R_p v Q := ⟨(p, {c, a}), hpQ, hca_thin⟩
  let cbV : ThinVert R_p v Q := ⟨(p, {c, b}), hpQ, hcb_thin⟩
  let abV : ThinVert R_p v Q := ⟨(p, {a, b}), hpQ, hab_thin⟩
  have hcaV_in : caV ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hYp_sub
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    hca_thin.1
  have hcbV_in : cbV ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hYp_sub
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    hcb_thin.1
  have habV_in : abV ∈ stC.verts := bundle_in_Y_mem_verts hv hcov hpQ hYp_sub
    (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    hab_thin.1
  -- Helper: if `{u, w}` has `v u ≤ v w` and `h` is adjacent to `(p, {u, w})` in `stC` with `w ∈ h, u ∉ h`,
  -- then `h.card = 2`!
  have hnbr_pair : ∀ {u w : R} (huw : u ≠ w) (hvuw : v u ≤ v w)
      (huw_thin : IsThinBundle R_p v p {u, w}) (h : ThinVert R_p v Q),
      stC.adj ⟨(p, {u, w}), hpQ, huw_thin⟩ h → w ∈ h.1.2 → u ∉ h.1.2 → h.1.2.card = 2 := by
    intro u w huw hvuw huw_thin h hadj hwh hunh
    have hc2 : 2 ≤ h.1.2.card := thinBundle_card_ge_two h.2.2
    by_contra hne2
    have hc3 : 3 ≤ h.1.2.card := by omega
    have hne_er : (h.1.2.erase w).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hwh]; omega)
    rcases hne_er with ⟨r, hr_er⟩
    have hr_h : r ∈ h.1.2 := Finset.mem_of_mem_erase hr_er
    have hr_ne_w : r ≠ w := Finset.ne_of_mem_erase hr_er
    have hwr_ss : ({w, r} : Finset R) ⊂ h.1.2 := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      · intro hEq
        have := congrArg Finset.card hEq
        rw [Finset.card_pair hr_ne_w.symm] at this
        omega
    have hwr_lt1 : setVal v ({w, r} : Finset R) < 1 := h.2.2.1.2.2 _ hwr_ss
    have hrest_lt1 : setVal v (insert u ((h.1.2.erase w).erase r)) < 1 := by
      have hu_not : u ∉ (h.1.2.erase w).erase r := fun hm =>
        hunh (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      rw [setVal_insert v hu_not]
      have hcomm : (h.1.2.erase w).erase r = (h.1.2.erase r).erase w := Finset.erase_right_comm
      rw [hcomm]
      have hw_in_er : w ∈ h.1.2.erase r := Finset.mem_erase.mpr ⟨hr_ne_w.symm, hwh⟩
      have hsum := setVal_erase_add v hw_in_er
      have hlt_r : setVal v (h.1.2.erase r) < 1 := h.2.2.1.2.2 _ (Finset.erase_ssubset hr_h)
      linarith
    have hcov_sub : ({u, w} : Finset R) ∪ h.1.2 ⊆ ({w, r} : Finset R) ∪ insert u ((h.1.2.erase w).erase r) := by
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · by_cases hzw : z = w
        · subst hzw; exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        · by_cases hzr : z = r
          · subst hzr; exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
          · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hzr, Finset.mem_erase.mpr ⟨hzw, h2⟩⟩))
    have hlt2 : setVal v (({u, w} : Finset R) ∪ h.1.2) < 2 := by
      have h1 := setVal_mono hv hcov_sub
      have h2 := setVal_union_le hv ({w, r} : Finset R) (insert u ((h.1.2.erase w).erase r))
      linarith
    have hexp : AllowedSeq stC (stC.explodeEdge ⟨(p, {u, w}), hpQ, huw_thin⟩ h) 1 :=
      AllowedSeq.exp hadj (hstop.1 _ _ hadj) (AllowedSeq.refl _)
    have hgt2 := phaseC_cover_val_gt hv hstop le_rfl hexp (C := ({u, w} : Finset R) ∪ h.1.2)
      (fun i hi => by
        rcases Finset.mem_union.mp hi with h1 | h2
        · exact huw_thin.2 i h1
        · exact h.2.2.2 i h2)
      (fun x hx hrem => explode_removed_cover hx hrem)
    push_cast at hgt2
    linarith
  -- Choose by (P2) a neighbor `h` of `caV` with `{c, a} ∩ h = {a}`.
  rcases phaseC_P2 hv hfin hstop hcaV_in (Finset.mem_insert_of_mem (Finset.mem_singleton_self a)) with
    ⟨h, hadj, hinter⟩
  have ha_h : a ∈ h.1.2 := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self a)).2
  have hc_nh : c ∉ h.1.2 := by
    intro hch
    have : c ∈ ({c, a} : Finset R) ∩ h.1.2 := Finset.mem_inter.mpr ⟨Finset.mem_insert_self c _, hch⟩
    rw [hinter, Finset.mem_singleton] at this
    exact hca_ne this
  have hh_card2 : h.1.2.card = 2 := hnbr_pair hca_ne (le_trans hvc_le_b hvb_le_a) hca_thin h hadj ha_h hc_nh
  have hb_nh : b ∉ h.1.2 := by
    intro hbh
    have hle1 : (h.1.2 ∩ {a, b}).card ≤ 1 := phaseC_P1_same_player hv hfin hstop hadj habV_in rfl
    have hsub2 : ({a, b} : Finset R) ⊆ h.1.2 ∩ {a, b} := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by simp⟩
    have hge2 : 2 ≤ (h.1.2 ∩ {a, b}).card := by
      have := Finset.card_le_card hsub2
      rwa [Finset.card_pair hba_ne.symm] at this
    omega
  -- Explode `(caV, h)`: `cbV` survives!
  let st1 := stC.explodeEdge caV h
  have hseq1 : AllowedSeq stC st1 1 := AllowedSeq.exp hadj (hstop.1 caV h hadj) (AllowedSeq.refl _)
  have hcb1 : cbV ∈ st1.verts := by
    rw [mem_explodeEdge_verts]
    refine ⟨hcbV_in, ?_, ?_, ?_, ?_⟩
    · intro hEq
      have hb_ca : b ∈ ({c, a} : Finset R) := by
        have : b ∈ cbV.1.2 := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
        rw [hEq] at this; exact this
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_ca
      rcases hb_ca with h1 | h2
      · exact hcb_ne h1.symm
      · exact hba_ne h2
    · intro hEq
      have hp_ne := (stC.sub_orig hadj).1
      exact hp_ne (by rw [← hEq])
    · intro h1; exact (stC.sub_orig h1).1 rfl
    · intro h1
      apply (stC.sub_orig h1).2
      rw [Finset.disjoint_right]
      intro z hz
      simp only [cbV, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  rcases exists_reduced st1 with ⟨st2, hred_seq, hverts2, hred2⟩
  have hfin2 : stateEta st2 < ⊤ := by
    have hle := (hseq1.trans hred_seq).eta_le
    by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop] at hle
    simp at hle; exact (ne_of_lt hfin) hle
  by_cases hnbr_b : ∃ h' : ThinVert R_p v Q, st2.adj cbV h' ∧ b ∈ h'.1.2
  · -- Subcase B: `cbV` has a neighbor `h'` in `st2` containing `b`! Then `h'` is also a pair,
    -- and `{c} ∪ h ∪ h'` has cardinality `≤ 5`, contradicting Phase C stopping!
    rcases hnbr_b with ⟨h', hadj', hb_h'⟩
    have hadj'_orig : stC.adj cbV h' := (hseq1.trans hred_seq).adj_le hadj'
    have hc_nh' : c ∉ h'.1.2 := by
      intro hch'
      have hc1 := phaseC_P1_adj hv hstop hadj'_orig
      have hsub2 : ({c, b} : Finset R) ⊆ cbV.1.2 ∩ h'.1.2 := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp [cbV], by assumption⟩
      have hge2 : 2 ≤ (cbV.1.2 ∩ h'.1.2).card := by
        have := Finset.card_le_card hsub2
        rwa [Finset.card_pair hcb_ne] at this
      omega
    have hh'_card2 : h'.1.2.card = 2 := hnbr_pair hcb_ne hvc_le_b hcb_thin h' hadj'_orig hb_h' hc_nh'
    let st3 := st2.explodeEdge cbV h'
    have hseq3 : AllowedSeq stC st3 2 := by
      have := hseq1.trans (hred_seq.trans (AllowedSeq.exp hadj' (hred2 cbV h' hadj') (AllowedSeq.refl _)))
      simpa using this
    let C5 : Finset R := insert c (h.1.2 ∪ h'.1.2)
    have hcard_ge6 := phaseC_two_explosions_card_ge_six hv hstop hseq3 (C := C5)
      (fun i hi => by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hYp_thin _ hc_Yp
        · rcases Finset.mem_union.mp hi' with h1 | h2
          · exact h.2.2.2 i h1
          · exact h'.2.2.2 i h2)
      (fun x hx hrem => by
        by_cases hx1 : x ∈ st1.verts
        · have hx2 : x ∈ st2.verts := hverts2 ▸ hx1
          intro hd
          apply explode_removed_cover hx2 hrem
          refine Finset.disjoint_of_subset_right ?_ hd
          intro z hz
          rcases Finset.mem_union.mp hz with hzcb | hzh'
          · simp only [cbV, Finset.mem_insert, Finset.mem_singleton] at hzcb
            rcases hzcb with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hb_h')
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hzh')
        · intro hd
          apply explode_removed_cover hx hx1
          refine Finset.disjoint_of_subset_right ?_ hd
          intro z hz
          rcases Finset.mem_union.mp hz with hzca | hzh
          · simp only [caV, Finset.mem_insert, Finset.mem_singleton] at hzca
            rcases hzca with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ha_h)
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hzh))
    have hcard_le5 : C5.card ≤ 5 := by
      have h1 := Finset.card_insert_le c (h.1.2 ∪ h'.1.2)
      have h2 := Finset.card_union_le h.1.2 h'.1.2
      dsimp only [C5]; omega
    omega
  · -- Subcase A: No neighbor of `cbV` in `st2` contains `b`. Explode `cbV` omitting `b`:
    -- cover `(insert c h) ∪ (h' \ {c, b})` has value `< 3 + 1 = 4`, contradicting Phase C stopping!
    push Not at hnbr_b
    rcases exists_neighbor_of_eta_lt_top hfin2 (hverts2 ▸ hcb1) with ⟨h', hadj'⟩
    let st3 := st2.explodeEdge cbV h'
    have hseq3 : AllowedSeq stC st3 2 := by
      have := hseq1.trans (hred_seq.trans (AllowedSeq.exp hadj' (hred2 cbV h' hadj') (AllowedSeq.refl _)))
      simpa using this
    let C4 : Finset R := insert c h.1.2 ∪ (h'.1.2 \ cbV.1.2)
    have hgt4 := phaseC_cover_val_gt hv hstop (by omega) hseq3 (C := C4)
      (fun i hi => by
        rcases Finset.mem_union.mp hi with h1 | h2
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · exact hYp_thin _ hc_Yp
          · exact h.2.2.2 i h1'
        · exact h'.2.2.2 i (Finset.mem_sdiff.mp h2).1)
      (fun x hx hrem => by
        by_cases hx1 : x ∈ st1.verts
        · have hx2 : x ∈ st2.verts := hverts2 ▸ hx1
          intro hd
          apply explode_removed_cover_omit (Finset.mem_insert_of_mem (Finset.mem_singleton_self b)) hnbr_b hx2 hrem
          refine Finset.disjoint_of_subset_right ?_ hd
          intro z hz
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · have hz_c : z = c := by
              have hm := Finset.mem_erase.mp hz1
              simp only [cbV, Finset.mem_insert, Finset.mem_singleton] at hm
              exact hm.2.resolve_right hm.1
            subst hz_c
            exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
          · by_cases hzcb : z ∈ cbV.1.2
            · simp only [cbV, Finset.mem_insert, Finset.mem_singleton] at hzcb
              rcases hzcb with rfl | rfl
              · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
              · exact (hnbr_b h' hadj' hz2).elim
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz2, hzcb⟩)
        · intro hd
          apply explode_removed_cover hx hx1
          refine Finset.disjoint_of_subset_right ?_ hd
          intro z hz
          rcases Finset.mem_union.mp hz with hzca | hzh
          · simp only [caV, Finset.mem_insert, Finset.mem_singleton] at hzca
            rcases hzca with rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem ha_h)
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hzh))
    have h3_lt : setVal v (insert c h.1.2) < 3 := by
      rw [setVal_insert v hc_nh]
      have hh_lt2 : setVal v h.1.2 < 2 := thinBundle_val_lt_two h.2.2
      linarith
    have hrem_lt1 : setVal v (h'.1.2 \ cbV.1.2) < 1 := by
      apply h'.2.2.1.2.2
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.sdiff_subset, ?_⟩
      intro hEq
      apply (st2.sub_orig hadj').2
      rw [Finset.disjoint_right]
      intro z hzh' hzcb
      exact (Finset.mem_sdiff.mp (hEq.symm ▸ hzh')).2 hzcb
    have hC4_lt4 : setVal v C4 < 4 := by
      have := setVal_union_le hv (insert c h.1.2) (h'.1.2 \ cbV.1.2)
      linarith
    push_cast at hgt4
    linarith

end ProductAndResidual

end SantaClaus134

end
end
