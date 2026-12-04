import OMAStatements.S_mo_77907

namespace OMA.S_mo_77907

open Finset

private lemma ramsey_insert {V : Type*} [DecidableEq V] {P : V → V → Prop}
    (hs : ∀ ⦃x y⦄, P x y → P y x) {S : Finset V} {v : V}
    (hS : PairwiseOn P S) (hv : ∀ w ∈ S, P v w) : PairwiseOn P (insert v S) := by
  intro x hx y hy hxy
  rcases mem_insert.mp hx with hxv | hxS
  · rcases mem_insert.mp hy with hyv | hyS
    · exact (hxy (hxv.trans hyv.symm)).elim
    · rw [hxv]
      exact hv y hyS
  · rcases mem_insert.mp hy with hyv | hyS
    · rw [hyv]
      exact hs (hv x hxS)
    · exact hS x hxS y hyS hxy

private lemma ramsey_neighbor_bound {V : Type*} [DecidableEq V]
    {P : V → V → Prop} [DecidableRel P] (hs : ∀ ⦃x y⦄, P x y → P y x)
    {S T : Finset V} {v : V} {n : ℕ} (hv : v ∈ S)
    (h : ∀ U ⊆ S, PairwiseOn P U → U.card ≤ n + 1)
    (hT : T ⊆ (S.erase v).filter (P v)) (hc : PairwiseOn P T) :
    T.card ≤ n := by
  have hmem : ∀ x ∈ T, x ≠ v ∧ x ∈ S ∧ P v x := by
    intro x hx
    obtain ⟨he, hp⟩ := mem_filter.mp (hT hx)
    exact ⟨(mem_erase.mp he).1, (mem_erase.mp he).2, hp⟩
  have hsub : insert v T ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hv
    · exact (hmem x hx).2.1
  have hn := h _ hsub (ramsey_insert hs hc (fun x hx => (hmem x hx).2.2))
  rw [card_insert_of_notMem (fun hx => (hmem v hx).1 rfl)] at hn
  omega

private lemma ramsey_two {V : Type*} {P : V → V → Prop} (hs : ∀ ⦃x y⦄, P x y → P y x)
    (a b : ℕ) (S : Finset V)
    (ha : ∀ T ⊆ S, PairwiseOn P T → T.card ≤ a)
    (hb : ∀ T ⊆ S, PairwiseOn (fun x y => ¬ P x y) T → T.card ≤ b) :
    S.card ≤ two a b := by
  classical
  have hneg : ∀ ⦃x y⦄, (¬ P x y) → ¬ P y x := by
    intro x y hxy hyx
    exact hxy (hs hyx)
  induction a generalizing b S with
  | zero =>
    rw [two]
    by_contra! h
    obtain ⟨v, hv⟩ := card_pos.mp h
    have := ha {v} (singleton_subset_iff.mpr hv) (by simp [PairwiseOn])
    simp at this
  | succ a iha =>
    induction b generalizing S with
    | zero =>
      rw [two]
      by_contra! h
      obtain ⟨v, hv⟩ := card_pos.mp h
      have := hb {v} (singleton_subset_iff.mpr hv) (by simp [PairwiseOn])
      simp at this
    | succ b ihb =>
      rw [two]
      by_cases hS : S.Nonempty
      · obtain ⟨v, hv⟩ := hS
        let A := (S.erase v).filter (P v)
        let B := (S.erase v).filter (fun x => ¬ P v x)
        have hA : A.card ≤ two a (b + 1) :=
          iha (b + 1) A
            (fun T hT hc => ramsey_neighbor_bound hs hv ha hT hc)
            (fun T hT hc => hb T (hT.trans ((filter_subset _ _).trans (erase_subset _ _))) hc)
        have hB : B.card ≤ two (a + 1) b :=
          ihb B
            (fun T hT hc => ha T (hT.trans ((filter_subset _ _).trans (erase_subset _ _))) hc)
            (fun T hT hc => ramsey_neighbor_bound hneg hv hb hT hc)
        have hpart : A.card + B.card = (S.erase v).card := by
          exact card_filter_add_card_filter_not (P v)
        have herase := card_erase_add_one hv
        omega
      · simp [not_nonempty_iff_eq_empty.mp hS]

private lemma ramsey_palette {V C : Type*} (f : V → V → C)
    (hs : ∀ x y, f x y = f y x) (s : ℕ)
    (hbound : ∀ c T, Mono f c T → T.card ≤ s)
    (A : Finset C) (S : Finset V) (hS : PairwiseOn (fun x y => f x y ∈ A) S) :
    S.card ≤ bucketBound A.card s := by
  classical
  induction A using Finset.induction_on generalizing S with
  | empty =>
    rw [card_empty, bucketBound]
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hxy
    exact notMem_empty _ (hS x hx y hy hxy)
  | insert j A hj ih =>
    rw [card_insert_of_notMem hj, bucketBound]
    apply ramsey_two (P := fun x y => f x y = j)
    · intro x y h
      rwa [hs y x]
    · intro T _ hT
      exact hbound j T hT
    · intro T hTS hT
      apply ih T
      intro x hx y hy hxy
      exact (mem_insert.mp (hS x (hTS hx) y (hTS hy) hxy)).resolve_left (hT x hx y hy hxy)

private lemma card_le_clique {V C : Type*} [Fintype V] {f : V → V → C} {c : C}
    {S : Finset V} (h : Mono f c S) : S.card ≤ cliqueNumber f c := by
  classical
  unfold cliqueNumber
  exact le_sup (mem_filter.mpr ⟨mem_univ _, h⟩)

private lemma clique_le_of_bound {V C : Type*} [Fintype V] {f : V → V → C} {c : C}
    {n : ℕ} (h : ∀ S, Mono f c S → S.card ≤ n) : cliqueNumber f c ≤ n := by
  classical
  unfold cliqueNumber
  exact Finset.sup_le (fun S hS => h S (mem_filter.mp hS).2)

private lemma clique_attained {V C : Type*} [Fintype V] (f : V → V → C) (c : C) :
    ∃ S, Mono f c S ∧ S.card = cliqueNumber f c := by
  classical
  let A := (univ : Finset (Finset V)).filter (Mono f c)
  have hn : A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp [Mono, PairwiseOn]⟩⟩
  obtain ⟨S, hS, he⟩ := exists_mem_eq_sup A hn card
  exact ⟨S, (mem_filter.mp hS).2, he.symm⟩

private lemma clique_product {V W C : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (f : V → V → C) (g : W → W → C) (c : C) :
    cliqueNumber (productColor f g) c = cliqueNumber f c * cliqueNumber g c := by
  classical
  apply le_antisymm
  · apply clique_le_of_bound
    intro S hS
    have hproj : Mono f c (S.image Prod.fst) := by
      intro x hx y hy hxy
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
      have hne : p ≠ q := fun h => hxy (congrArg Prod.fst h)
      simpa only [productColor, if_neg hxy] using hS p hp q hq hne
    have hfiber (x : V) : (S.filter (fun p => p.1 = x)).card ≤ cliqueNumber g c := by
      let F := S.filter (fun p => p.1 = x)
      have hinj : Set.InjOn Prod.snd (F : Set (V × W)) := by
        intro p hp q hq he
        exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he
      have hmono : Mono g c (F.image Prod.snd) := by
        intro a ha b hb hab
        obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
        obtain ⟨hpS, hpx⟩ := mem_filter.mp hp
        obtain ⟨hqS, hqx⟩ := mem_filter.mp hq
        have hne : p ≠ q := fun h => hab (congrArg Prod.snd h)
        simpa only [productColor, if_pos (hpx.trans hqx.symm)] using hS p hpS q hqS hne
      rw [← card_image_of_injOn hinj]
      exact card_le_clique hmono
    calc
      S.card = ∑ x ∈ S.image Prod.fst, (S.filter (fun p => p.1 = x)).card :=
        card_eq_sum_card_image Prod.fst S
      _ ≤ ∑ _x ∈ S.image Prod.fst, cliqueNumber g c := sum_le_sum (fun x _ => hfiber x)
      _ = (S.image Prod.fst).card * cliqueNumber g c := by simp [sum_const]
      _ ≤ cliqueNumber f c * cliqueNumber g c := Nat.mul_le_mul_right _ (card_le_clique hproj)
  · obtain ⟨A, hA, hAc⟩ := clique_attained f c
    obtain ⟨B, hB, hBc⟩ := clique_attained g c
    rw [← hAc, ← hBc, ← card_product]
    apply card_le_clique
    intro p hp q hq hpq
    obtain ⟨hpA, hpB⟩ := mem_product.mp hp
    obtain ⟨hqA, hqB⟩ := mem_product.mp hq
    by_cases he : p.1 = q.1
    · have hne : p.2 ≠ q.2 := fun h => hpq (Prod.ext he h)
      simpa only [productColor, if_pos he] using hB p.2 hpB q.2 hqB hne
    · simpa only [productColor, if_neg he] using hA p.1 hpA q.1 hqA he

private lemma ramsey_words_card {V : Type*} [Fintype V] (t : ℕ) :
    Fintype.card (Words V t) = (Fintype.card V)^t := by
  induction t with
  | zero =>
    change Fintype.card PUnit = _
    rw [Fintype.card_punit, pow_zero]
  | succ t ih =>
    change Fintype.card (V × Words V t) = _
    rw [Fintype.card_prod, ih, pow_succ']

private lemma ramsey_power_symm {V C : Type*} [DecidableEq V] {f : V → V → C}
    (hs : ∀ x y, f x y = f y x) (d : C) (t : ℕ) :
    ∀ x y : Words V t, powerColor f d t x y = powerColor f d t y x := by
  induction t with
  | zero =>
    intro x y
    rfl
  | succ t ih =>
    intro x y
    change productColor f (powerColor f d t) x y = productColor f (powerColor f d t) y x
    by_cases h : x.1 = y.1
    · simpa only [productColor, if_pos h, if_pos h.symm] using ih x.2 y.2
    · simpa only [productColor, if_neg h, if_neg (Ne.symm h)] using hs x.1 y.1

private lemma clique_power {V C : Type*} [Fintype V] [DecidableEq V] (f : V → V → C)
    (d c : C) (t : ℕ) :
    cliqueNumber (powerColor f d t) c = (cliqueNumber f c)^t := by
  induction t with
  | zero =>
    change cliqueNumber (fun _ _ : PUnit => d) c = _
    rw [pow_zero]
    apply le_antisymm
    · apply clique_le_of_bound
      intro S _
      simpa only [Fintype.card_punit] using card_le_univ S
    · have h : Mono (fun _ _ : PUnit => d) c {PUnit.unit} := by simp [Mono, PairwiseOn]
      simpa using card_le_clique h
  | succ t ih =>
    change cliqueNumber (productColor f (powerColor f d t)) c = _
    rw [clique_product, ih, pow_succ']

-- A clique either omits the head or contains it and uses only its neighbors.
private def cliqueCap {V : Type*} (p : V → V → Bool) : ℕ → List V → ℕ
  | 0, _ => 0
  | _ + 1, [] => 0
  | n + 1, v :: L => max (cliqueCap p n L) (1 + cliqueCap p n (L.filter (p v)))

private lemma cliqueCap_upper {V : Type*} [DecidableEq V] (p : V → V → Bool)
    (n : ℕ) (L : List V) (S : Finset V) (hL : L.length ≤ n)
    (hsub : ∀ x ∈ S, x ∈ L) (hS : PairwiseOn (fun x y => p x y = true) S) :
    S.card ≤ cliqueCap p n L := by
  induction n generalizing L S with
  | zero =>
    have he : L = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hL)
    have hS0 : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      simpa [he] using hsub x hx
    simp [hS0, cliqueCap]
  | succ n ih =>
    cases L with
    | nil =>
      have hS0 : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        simpa using hsub x hx
      simp [hS0, cliqueCap]
    | cons v L =>
      have hlen : L.length ≤ n := Nat.le_of_succ_le_succ hL
      rw [cliqueCap]
      by_cases hv : v ∈ S
      · have hb : (S.erase v).card ≤ cliqueCap p n (L.filter (p v)) := by
          apply ih _ _ ((List.length_filter_le _ _).trans hlen)
          · intro x hx
            obtain ⟨hne, hxS⟩ := mem_erase.mp hx
            exact List.mem_filter.mpr
              ⟨(List.mem_cons.mp (hsub x hxS)).resolve_left hne, hS v hv x hxS hne.symm⟩
          · intro x hx y hy hxy
            exact hS x (erase_subset _ _ hx) y (erase_subset _ _ hy) hxy
        have he := card_erase_add_one hv
        exact (show S.card ≤ 1 + cliqueCap p n (L.filter (p v)) by omega).trans
          (Nat.le_max_right _ _)
      · have hb : S.card ≤ cliqueCap p n L := by
          apply ih L S hlen _ hS
          intro x hx
          exact (List.mem_cons.mp (hsub x hx)).resolve_left (fun h => hv (h ▸ hx))
        exact hb.trans (Nat.le_max_left _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma base_cap : ∀ c : Fin 3,
    cliqueCap (fun x y => decide (base x y = c)) 16 (List.finRange 16) ≤ 2 := by
  decide

private lemma base_clique_bound (c : Fin 3) (S : Finset (Fin 16)) (h : Mono base c S) :
    S.card ≤ 2 := by
  apply le_trans _ (base_cap c)
  apply cliqueCap_upper _ _ _ _ (by simp) (fun x _ => List.mem_finRange x)
  intro x hx y hy hxy
  exact decide_eq_true (h x hx y hy hxy)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private lemma merged_cap :
    cliqueCap (fun x y => decide (merged x y = true)) 16 (List.finRange 16) ≤ 5 := by
  decide

private lemma merged_false_clique : cliqueNumber merged false = 2 := by
  apply le_antisymm
  · apply clique_le_of_bound
    intro S hS
    apply base_clique_bound 0 S
    intro x hx y hy hxy
    exact (by decide : ∀ j : Fin 3, merge j = false → j = 0) _ (hS x hx y hy hxy)
  · have h : Mono merged false ({0, 1} : Finset (Fin 16)) := by
      unfold Mono PairwiseOn
      decide
    have hc : ({0, 1} : Finset (Fin 16)).card = 2 := by decide
    simpa only [hc] using card_le_clique h

private lemma merged_true_clique : cliqueNumber merged true = 5 := by
  apply le_antisymm
  · apply clique_le_of_bound
    intro S hS
    apply le_trans _ merged_cap
    apply cliqueCap_upper _ _ _ _ (by simp) (fun x _ => List.mem_finRange x)
    intro x hx y hy hxy
    exact decide_eq_true (hS x hx y hy hxy)
  · have h : Mono merged true ({0, 3, 5, 9, 14} : Finset (Fin 16)) := by
      unfold Mono PairwiseOn
      decide
    have hc : ({0, 3, 5, 9, 14} : Finset (Fin 16)).card = 5 := by decide
    simpa only [hc] using card_le_clique h

end OMA.S_mo_77907

open OMA.S_mo_77907

theorem OMA.solution : type_of% @OMA.S_mo_77907.main := by
  refine ⟨?_, base_clique_bound, ?_⟩
  · intro r k₁ k₂ s f hf hbound g d t
    refine ⟨?_, ramsey_power_symm (fun x y => congrArg g (hf x y)) d t, ?_⟩
    · simpa only [Fintype.card_fin] using ramsey_words_card (V := Fin r) t
    · intro c
      refine ⟨clique_power _ _ _ _, ?_⟩
      rw [clique_power]
      apply Nat.pow_le_pow_left _ t
      apply clique_le_of_bound
      intro S hS
      apply ramsey_palette f hf s hbound
      intro x hx y hy hxy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS x hx y hy hxy⟩
  · intro t
    have hs : ∀ x y, merged x y = merged y x := by
      intro x y
      unfold merged regroup base
      rw [Nat.xor_comm x.val y.val]
    refine ⟨?_, ramsey_power_symm hs false t, ?_, ?_⟩
    · simpa only [Fintype.card_fin] using ramsey_words_card (V := Fin 16) t
    · rw [clique_power, merged_false_clique]
    · rw [clique_power, merged_true_clique]
