import OMAStatements.S_mo_36071

open OMA.S_mo_36071
open scoped BigOperators

namespace Shuffle36071

lemma fix_iff {α : Type} [DecidableEq α] (s : Finset α) (g : Equiv.Perm α) :
    g ∈ permsOfFinset s ↔ ∀ x ∉ s, g x = x := by
  rw [mem_perms_of_finset_iff]
  exact ⟨fun h x hx => not_not.mp (mt h hx), fun h x hx => not_not.mp (mt (h x) hx)⟩

lemma inv_fix {α : Type} (g : Equiv.Perm α) (x : α) (h : g x = x) : g⁻¹ x = x :=
  (g.eq_symm_apply.mpr h).symm

lemma shuffle_empty {M : ℕ} (q : Histogram M) : advance ∅ q = q := by
  have he : permsOfFinset (∅ : Finset (Fin M)) = {1} := by
    ext g
    simp only [fix_iff, Finset.mem_singleton]
    exact ⟨fun h => Equiv.Perm.ext (fun x => h x (by simp)),
      fun h x _ => h ▸ Equiv.Perm.one_apply x⟩
  funext g
  simp [advance, he]

lemma conj_mem {M : ℕ} (u h : Deck M) (s : Finset (Fin M)) :
    u * h * u⁻¹ ∈ permsOfFinset (s.map u.toEmbedding) ↔ h ∈ permsOfFinset s := by
  simp only [fix_iff]
  constructor
  · intro H x hx
    have Hx := H (u x) (by simpa using hx)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply] at Hx
    exact u.injective Hx
  · intro H x hx
    have hx' : u.symm x ∉ s := by
      intro hx'
      exact hx (Finset.mem_map.mpr ⟨u.symm x, hx', u.apply_symm_apply x⟩)
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, H _ hx']

-- Move deterministic permutations through shuffles by relabeling their slots.
lemma translate_shuffle {M : ℕ} (u : Deck M) (s : Finset (Fin M))
    (q : Histogram M) :
    advance s (translate u q) = translate u (advance (s.map u.symm.toEmbedding) q) := by
  funext g
  unfold advance translate
  refine Finset.sum_bij' (fun h _ => u⁻¹ * h * u) (fun h _ => u * h * u⁻¹)
    (fun h hh => (conj_mem u.symm h s).2 hh) ?_ (fun _ _ => by group)
    (fun _ _ => by group) (fun _ _ => by congr 1; group)
  intro h hh
  have H := (conj_mem u h (s.map u.symm.toEmbedding)).2 hh
  simpa [Finset.map_map, Equiv.toEmbedding] using H

lemma translate_translate {M : ℕ} (u v : Deck M) (q : Histogram M) :
    translate u (translate v q) = translate (u * v) q := by
  funext g
  simp [translate, mul_assoc]

lemma mass_translate {M : ℕ} (u : Deck M) (q : Histogram M) :
    mass (translate u q) = mass q :=
  Equiv.sum_comp (Equiv.mulLeft u⁻¹) q

lemma fiber_translate {M r : ℕ} (u : Deck M) (q : Histogram M)
    (a b : Fin r → Fin M) :
    fiber (translate u q) a b = fiber q a (u.symm ∘ b) := by
  unfold fiber
  refine Fintype.sum_equiv (Equiv.mulLeft u⁻¹) _ _ (fun g => ?_)
  have h : (∀ i, g (a i) = b i) ↔ ∀ i, (u⁻¹ * g) (a i) = u.symm (b i) := by
    simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, u.symm.injective.eq_iff]
  change (if (∀ i, g (a i) = b i) then q (u⁻¹ * g) else 0) =
    if (∀ i, (u⁻¹ * g) (a i) = u.symm (b i)) then q (u⁻¹ * g) else 0
  simp only [h]

lemma balanced_translate {M r : ℕ} (u : Deck M) (q : Histogram M) :
    balanced r (translate u q) ↔ balanced r q := by
  constructor
  · intro H a b ha hb
    have hb' : Function.Injective (u ∘ b) := u.injective.comp hb
    specialize H a (u ∘ b) ha hb'
    simpa [fiber_translate, mass_translate, Function.comp_def] using H
  · intro H a b ha hb
    rw [fiber_translate, mass_translate]
    exact H a (u.symm ∘ b) ha (u.symm.injective.comp hb)

lemma run_normal {M n : ℕ} (ops : List (Move M)) (h : legal n (charges ops)) :
    ∃ (u : Deck M) (ss : List (Finset (Fin M))),
      ss.length = (charges ops).length ∧ legal n ss ∧ run ops = translate u (law ss) := by
  induction ops with
  | nil => exact ⟨1, [], rfl, h, by funext g; simp [run, law, translate]⟩
  | cons op ops ih =>
    cases op with
    | fixed v =>
      obtain ⟨u, ss, hl, hs, H⟩ := ih h
      exact ⟨v * u, ss, hl, hs, by rw [run, H, translate_translate]⟩
    | shuffle s =>
      obtain ⟨u, ss, hl, hs, H⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
      refine ⟨u, s.map u.symm.toEmbedding :: ss, by simp [charges, hl], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · rw [Finset.card_map]
          exact h s (List.mem_cons_self ..)
        · exact hs z hz
      · rw [run, H, translate_shuffle, law]

-- The recurrence enumerates exactly the histograms at each length.
lemma reachable_iff {M n k : ℕ} (q : Histogram M) :
    q ∈ reachable M n k ↔
      ∃ ss : List (Finset (Fin M)), ss.length = k ∧ legal n ss ∧ law ss = q := by
  induction k generalizing q with
  | zero =>
    simp [reachable, List.length_eq_zero_iff, legal, law, eq_comm]
  | succ k ih =>
    constructor
    · intro h
      rw [reachable, Finset.mem_biUnion] at h
      obtain ⟨q', hq', hz⟩ := h
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨ss, hl, hlegal, rfl⟩ := (ih _).1 hq'
      refine ⟨s :: ss, by simp [hl], ?_, rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact (Finset.mem_filter.mp hs).2
      · exact hlegal z hz
    · rintro ⟨ss, hl, hh, rfl⟩
      cases ss with
      | nil => simp at hl
      | cons s ss =>
        have hl' : ss.length = k := by simpa using hl
        have hleg : legal n ss := fun z hz => hh z (List.mem_cons_of_mem _ hz)
        rw [reachable, Finset.mem_biUnion]
        refine ⟨law ss, (ih _).2 ⟨ss, hl', hleg, rfl⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hh s (List.mem_cons_self ..)⟩, rfl⟩

lemma test_exact {M n r k : ℕ} :
    test M n r k = true ↔ ∃ ss : List (Finset (Fin M)),
      ss.length = k ∧ legal n ss ∧ balanced r (law ss) := by
  simp only [test, decide_eq_true_eq]
  constructor
  · rintro ⟨q, hq, hb⟩
    obtain ⟨ss, hl, hs, rfl⟩ := (reachable_iff q).1 hq
    exact ⟨ss, hl, hs, hb⟩
  · rintro ⟨ss, hl, hs, hb⟩
    exact ⟨law ss, (reachable_iff _).2 ⟨ss, hl, hs, rfl⟩, hb⟩

lemma test_le {M n r k : ℕ} :
    test M n r k = true ↔ ∃ ss : List (Finset (Fin M)),
      ss.length ≤ k ∧ legal n ss ∧ balanced r (law ss) := by
  constructor
  · rintro h
    obtain ⟨ss, hl, hs, hb⟩ := test_exact.mp h
    exact ⟨ss, hl.le, hs, hb⟩
  · rintro ⟨ss, hl, hs, hb⟩
    induction k, hl using Nat.le_induction with
    | base => exact test_exact.mpr ⟨ss, rfl, hs, hb⟩
    | succ k hk ih =>
      obtain ⟨tt, ht, hleg, hb'⟩ := test_exact.mp ih
      refine test_exact.mpr ⟨∅ :: tt, by simp [ht], ?_, ?_⟩
      · intro s h
        rcases List.mem_cons.mp h with rfl | h
        · simp
        · exact hleg s h
      · simpa only [law, shuffle_empty] using hb'

lemma test_ops (M n r k : ℕ) :
    test M n r k = true ↔ ∃ ops : List (Move M), (charges ops).length ≤ k ∧
        legal n (charges ops) ∧ balanced r (run ops) := by
  rw [test_le]
  constructor
  · rintro ⟨ss, hl, hs, hb⟩
    have H : charges (ss.map Move.shuffle) = ss ∧ run (ss.map Move.shuffle) = law ss := by
      clear hl hs hb
      induction ss with
      | nil => exact ⟨rfl, rfl⟩
      | cons s ss ih => simp [charges, run, law, ih.1, ih.2]
    exact ⟨ss.map Move.shuffle, by simpa [H.1], by simpa [H.1], by simpa [H.2]⟩
  · rintro ⟨ops, hl, hs, hb⟩
    obtain ⟨u, ss, he, hleg, hr⟩ := run_normal ops hs
    exact ⟨ss, he ▸ hl, hleg, (balanced_translate u _).1 (hr ▸ hb)⟩

lemma rank_zero {M : ℕ} (q : Histogram M) : balanced 0 q := by
  intro a b ha hb
  simp [fiber, mass]

lemma zero_attainable (M n : ℕ) : attainable M n 0 :=
  ⟨[], by simp [legal], rank_zero _⟩

lemma stabilization (M n : ℕ) :
    ∃ K, ∀ k ≥ K, IsGreatest {r | r ≤ M ∧ attainable M n r} (bestRank M n k) := by
  classical
  let rs := (Finset.range (M + 1)).filter (attainable M n)
  have hmem : ∀ r, r ∈ rs ↔ r ≤ M ∧ attainable M n r := by
    intro r
    simp [rs, Nat.lt_succ_iff]
  have hne : rs.Nonempty := ⟨0, (hmem 0).2 ⟨Nat.zero_le _, zero_attainable M n⟩⟩
  let r := rs.max' hne
  have hr := (hmem r).1 (Finset.max'_mem rs hne)
  obtain ⟨ss, hs, hb⟩ := hr.2
  refine ⟨ss.length, fun k hk => ?_⟩
  have htest := test_le.mpr ⟨ss, hk, hs, hb⟩
  have he : bestRank M n k = r := by
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      have h := Finset.mem_filter.mp hj
      obtain ⟨tt, _, ht, hb'⟩ := test_exact.mp h.2
      exact Finset.le_max' rs _ ((hmem j).2
        ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h.1), ⟨tt, ht, hb'⟩⟩)
    · apply Finset.le_sup (f := id) (b := r)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hr.1), htest⟩
  rw [he]
  exact ⟨⟨hr.1, ⟨ss, hs, hb⟩⟩, fun j hj => Finset.le_max' rs _ ((hmem j).2 hj)⟩

lemma min_cost (M n r : ℕ) (h : attainable M n r) :
    ∃ t, (∀ k, t ≤ k → costAtMost M n r k = some t) ∧
      IsLeast {l | ∃ ss : List (Finset (Fin M)),
        ss.length = l ∧ legal n ss ∧ balanced r (law ss)} t := by
  obtain ⟨ss, hs, hb⟩ := h
  have hex : ∃ t, test M n r t = true := ⟨ss.length, test_exact.mpr ⟨ss, rfl, hs, hb⟩⟩
  let t := Nat.find hex
  have ht : test M n r t = true := Nat.find_spec hex
  refine ⟨t, fun k hk => ?_, test_exact.mp ht, fun j hj => Nat.find_min' hex (test_exact.mpr hj)⟩
  let ts := (Finset.range (k + 1)).filter (fun j => test M n r j)
  have hm : t ∈ ts := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht⟩
  have hn : ts.Nonempty := ⟨t, hm⟩
  unfold costAtMost
  change (if h : ts.Nonempty then some (ts.min' h) else none) = some t
  rw [dif_pos hn]
  congr 1
  exact le_antisymm (Finset.min'_le _ _ hm) (Finset.le_min' _ _ _ (fun j hj =>
    Nat.find_min' hex (Finset.mem_filter.mp hj).2))

-- Each new shuffle multiplies the number of histories by its factorial.
lemma mass_advance {M : ℕ} (s : Finset (Fin M)) (q : Histogram M) :
    mass (advance s q) = s.card.factorial * mass q := by
  unfold mass advance
  rw [Finset.sum_comm]
  simp_rw [show ∀ h : Deck M, (∑ g : Deck M, q (h⁻¹ * g)) = ∑ g, q g from
    fun h => Equiv.sum_comp (Equiv.mulLeft h⁻¹) q]
  simp [card_perms_of_finset]

lemma mass_start (M : ℕ) : mass (start M) = 1 := by simp [mass, start]

lemma prime_law {M n p : ℕ} (hp : p.Prime) (ss : List (Finset (Fin M)))
    (hs : legal n ss) (hd : p ∣ mass (law ss)) : p ≤ n := by
  induction ss with
  | nil => simp [law, mass_start, hp.ne_one] at hd
  | cons s ss ih =>
    rw [law, mass_advance, hp.dvd_mul] at hd
    rcases hd with hd | hd
    · exact (hp.dvd_factorial.mp hd).trans (hs _ (List.mem_cons_self ..))
    · exact ih (fun z hz => hs z (List.mem_cons_of_mem _ hz)) hd

lemma prime_rank (M n r p : ℕ) (hr : r ≤ M) (ha : attainable M n r)
    (hp : p.Prime) (hd : p ∣ M.descFactorial r) : p ≤ n := by
  obtain ⟨ss, hs, hb⟩ := ha
  have hh : Function.Injective (Fin.castLE hr) := fun i j hij =>
    Fin.ext (congrArg (fun x : Fin M => x.val) hij)
  exact prime_law hp ss hs (hd.trans ⟨_, (hb _ _ hh hh).symm⟩)

lemma dvd_desc (M r : ℕ) (hr : 0 < r) : M ∣ M.descFactorial r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [Nat.descFactorial_succ]
    cases r with
    | zero => simp
    | succ r => exact (ih (Nat.succ_pos _)).trans (Nat.dvd_mul_left _ _)

lemma prime_zero (M n p : ℕ) (hp : p.Prime) (hn : n < p) (hd : p ∣ M) :
    IsGreatest {r | r ≤ M ∧ attainable M n r} 0 := by
  refine ⟨⟨Nat.zero_le _, zero_attainable M n⟩, ?_⟩
  intro r hr
  change r ≤ M ∧ attainable M n r at hr
  by_contra h
  exact (not_le_of_gt hn) (prime_rank _ _ _ _ hr.1 hr.2 hp (hd.trans (dvd_desc _ _ (by omega))))

lemma rank_full_iff {M : ℕ} (q : Histogram M) :
    balanced M q ↔ ∀ g, M.factorial * q g = mass q := by
  constructor
  · intro H g
    have H' := H id g (fun _ _ h => h) (fun _ _ h => g.injective h)
    have Hf : fiber q id g = q g := by
      unfold fiber
      simp only [id_eq, ← Equiv.Perm.ext_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simpa only [Hf, Nat.descFactorial_self] using H'
  · intro H a b ha hb
    let A : Equiv.Perm (Fin M) := Equiv.ofBijective a
      ⟨ha, Finite.injective_iff_surjective.mp ha⟩
    let B : Equiv.Perm (Fin M) := Equiv.ofBijective b
      ⟨hb, Finite.injective_iff_surjective.mp hb⟩
    let g : Deck M := B * A⁻¹
    have Hf : fiber q a b = q g := by
      unfold fiber
      have hh (f : Deck M) : (∀ i, f (a i) = b i) ↔ f = g := by
        constructor
        · intro hf
          apply Equiv.Perm.ext
          intro x
          obtain ⟨i, rfl⟩ := A.surjective x
          exact (hf i).trans (show B i = g (A i) by
            simp [g, Equiv.Perm.mul_apply, Equiv.Perm.inv_def])
        · rintro rfl i
          change g (A i) = B i
          simp [g, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
      simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simpa only [Hf, Nat.descFactorial_self] using H g

lemma mass_const {M c : ℕ} {q : Histogram M} (h : ∀ g, q g = c) :
    mass q = M.factorial * c := by
  simp [mass, h, Fintype.card_perm]

lemma rank_full_const {M c : ℕ} {q : Histogram M} (h : ∀ g, q g = c) :
    balanced M q :=
  (rank_full_iff q).2 (fun g => by rw [mass_const h, h])

lemma rank_full_constant {M : ℕ} {q : Histogram M} (h : balanced M q) :
    ∀ f g, q f = q g := by
  intro f g
  have H := (rank_full_iff q).1 h
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos _) ((H f).trans (H g).symm)

def marg {M : ℕ} (q : Histogram M) (x y : Fin M) : ℕ :=
  ∑ f : Deck M, if f x = y then q f else 0

lemma rank_one_iff {M : ℕ} (q : Histogram M) :
    balanced 1 q ↔ ∀ x y, M * marg q x y = mass q := by
  have hdf : M.descFactorial 1 = M := by simp [Nat.descFactorial_succ]
  constructor
  · intro H x y
    have hinj (z : Fin M) : Function.Injective (fun _ : Fin 1 => z) := fun i j _ =>
      Subsingleton.elim i j
    have h := H (fun _ => x) (fun _ => y) (hinj x) (hinj y)
    simpa [hdf, fiber, marg, Fin.forall_fin_one] using h
  · intro H a b _ _
    simpa [hdf, fiber, marg, Fin.forall_fin_one] using H (a 0) (b 0)

lemma sum_marg {M : ℕ} (q : Histogram M) (x : Fin M) :
    ∑ y, marg q x y = mass q := by
  unfold marg mass
  rw [Finset.sum_comm]
  simp

lemma marg_const {M c : ℕ} {q : Histogram M} (h : ∀ g, q g = c) :
    balanced 1 q := by
  apply (rank_one_iff q).2
  intro x y
  have he (z : Fin M) : marg q x z = marg q x y := by
    unfold marg
    refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap z y)) _ _ (fun g => ?_)
    change (if g x = z then q g else 0) =
      if (Equiv.swap z y * g) x = y then q (Equiv.swap z y * g) else 0
    rw [Equiv.Perm.mul_apply, h, h]
    have heq : Equiv.swap z y (g x) = y ↔ g x = z :=
      (Equiv.swap z y).eq_symm_apply.symm.trans (by simp)
    simp only [heq]
  rw [← sum_marg q x, Finset.sum_congr rfl (fun z _ => he z)]
  simp

lemma marg_start {M : ℕ} (x y : Fin M) :
    marg (start M) x y = if y = x then 1 else 0 := by
  unfold marg start
  rw [Finset.sum_eq_single 1]
  · simp [eq_comm]
  · intro f _ hf
    simp [hf]
  · simp

lemma marg_advance {M : ℕ} (s : Finset (Fin M)) (q : Histogram M) (x y : Fin M) :
    marg (advance s q) x y = ∑ h ∈ permsOfFinset s, marg q x (h⁻¹ y) := by
  unfold marg advance
  calc
    _ = ∑ g : Deck M, ∑ h ∈ permsOfFinset s, if g x = y then q (h⁻¹ * g) else 0 := by
      exact Finset.sum_congr rfl (fun g _ => by by_cases H : g x = y <;> simp [H])
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ (fun g => ?_)
      change (if g x = y then q (h⁻¹ * g) else 0) =
        if (h⁻¹ * g) x = h⁻¹ y then q (h⁻¹ * g) else 0
      simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, h.symm.injective.eq_iff]

lemma marg_outside {M : ℕ} (s : Finset (Fin M)) (q : Histogram M) (x y : Fin M)
    (hy : y ∉ s) : marg (advance s q) x y = s.card.factorial * marg q x y := by
  rw [marg_advance]
  calc
    _ = ∑ _ ∈ permsOfFinset s, marg q x y := Finset.sum_congr rfl fun g hg => by
      rw [inv_fix g y ((fix_iff s g).1 hg y hy)]
    _ = _ := by simp [card_perms_of_finset]

lemma marg_advance_start_outside {M : ℕ} (s : Finset (Fin M)) (x : Fin M)
    (hx : x ∉ s) (y : Fin M) :
    marg (advance s (start M)) x y = s.card.factorial * marg (start M) x y := by
  rw [marg_advance]
  calc
    _ = ∑ _ ∈ permsOfFinset s, marg (start M) x y := Finset.sum_congr rfl fun f hf => by
      have he : f⁻¹ y = x ↔ y = x := by
        have hx' := (fix_iff s f).1 hf x hx
        change f.symm y = x ↔ y = x
        rw [eq_comm, f.eq_symm_apply, hx', eq_comm]
      simp only [marg_start, he]
    _ = _ := by simp [card_perms_of_finset]

-- Histories fixing the anchor correspond to histories with a given preimage.
lemma anchor {M : ℕ} (a : Fin M) (q : Histogram M) (v : ℕ)
    (H : ∀ x : Fin M, (∑ f : Deck M, if f x = a then q f else 0) = v) :
    balanced M (advance (Finset.univ.erase a) q) := by
  apply rank_full_const (c := v)
  intro g
  rw [← H (g⁻¹ a)]
  unfold advance
  rw [← Finset.sum_filter]
  have hfix (f : Deck M) : f ∈ permsOfFinset (Finset.univ.erase a) ↔ f a = a := by
    simp [fix_iff]
  refine Finset.sum_bij' (fun h _ => h⁻¹ * g) (fun f _ => g * f⁻¹)
    ?_ ?_ (fun _ _ => by group) (fun _ _ => by group) (fun _ _ => rfl)
  · intro h hh
    have he := inv_fix h a ((hfix h).mp hh)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simpa [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] using he⟩
  · intro f hf
    have hf' : f (g⁻¹ a) = a := (Finset.mem_filter.mp hf).2
    exact (hfix _).2 (by
      change g (f.symm a) = a
      have he : g.symm a = f.symm a := f.eq_symm_apply.mpr hf'
      rw [← he, g.apply_symm_apply])

-- Track the history counts for a single card at each possible position.
def vecStep {M : ℕ} (s : Finset (Fin M)) (w : Fin M → ℕ) (y : Fin M) : ℕ :=
  ∑ h ∈ permsOfFinset s, w (h⁻¹ y)

def vec {M : ℕ} (ss : List (Finset (Fin M))) (w : Fin M → ℕ) : Fin M → ℕ :=
  ss.foldr vecStep w

lemma vec_append {M : ℕ} (ss tt : List (Finset (Fin M))) (w : Fin M → ℕ) :
    vec (ss ++ tt) w = vec ss (vec tt w) := List.foldr_append

lemma law_marg_vec {M : ℕ} (ss : List (Finset (Fin M))) (x y : Fin M) :
    marg (law ss) x y = vec ss (fun z => if z = x then 1 else 0) y := by
  induction ss generalizing y with
  | nil => exact marg_start x y
  | cons s ss ih =>
    rw [law, marg_advance]
    exact Finset.sum_congr rfl (fun h _ => ih _)

lemma vec_formula {M : ℕ} (ss : List (Finset (Fin M))) (w : Fin M → ℕ) (y : Fin M) :
    vec ss w y = ∑ x, marg (law ss) x y * w x := by
  induction ss generalizing y with
  | nil =>
    change w y = ∑ x, marg (start M) x y * w x
    simp [marg_start]
  | cons s ss ih =>
    change (∑ h ∈ permsOfFinset s, vec ss w (h⁻¹ y)) =
      ∑ x, marg (advance s (law ss)) x y * w x
    simp_rw [ih, marg_advance, Finset.sum_mul]
    exact Finset.sum_comm

lemma vec_balanced {M : ℕ} (ss : List (Finset (Fin M))) (h : balanced 1 (law ss))
    (w : Fin M → ℕ) (y : Fin M) :
    M * vec ss w y = mass (law ss) * ∑ z, w z := by
  rw [vec_formula, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => by rw [← mul_assoc, (rank_one_iff _).1 h x y])

-- Embed a shuffle by extending each permutation by the identity.
lemma vecStep_map {M a : ℕ} (e : Fin a ↪ Fin M) (s : Finset (Fin a))
    (w : Fin M → ℕ) (y : Fin a) :
    vecStep (s.map e) w (e y) = vecStep s (w ∘ e) y := by
  classical
  let B := (Finset.univ : Finset (Fin a)).map e
  have he (z : Fin a) : e z ∈ B := Finset.mem_map.mpr ⟨z, Finset.mem_univ _, rfl⟩
  let E : Fin a ≃ {z // z ∈ B} := Equiv.ofBijective (fun z => ⟨e z, he z⟩) (by
    constructor
    · exact fun _ _ H => e.injective (congrArg Subtype.val H)
    · intro ⟨z, hz⟩
      obtain ⟨v, _, h⟩ := Finset.mem_map.mp hz
      exact ⟨v, Subtype.ext h⟩)
  let lift : Deck a ↪ Deck M := ⟨fun g => Equiv.Perm.ofSubtype (E.permCongr g),
    fun _ _ H => E.permCongr.injective (Equiv.Perm.ofSubtype_injective H)⟩
  have lift_in (g : Deck a) (z : Fin a) : lift g (e z) = e (g z) := by
    change Equiv.Perm.ofSubtype (E.permCongr g) (e z) = _
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (he z)]
    change (E (g (E.symm (E z)))).val = _
    rw [E.symm_apply_apply]
    rfl
  have lift_out (g : Deck a) (z : Fin M) (hz : z ∉ B) : lift g z = z :=
    Equiv.Perm.ofSubtype_apply_of_not_mem _ hz
  have hset : (permsOfFinset s).map lift = permsOfFinset (s.map e) := by
    apply Finset.eq_of_subset_of_card_le
    · intro g hg
      obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hg
      apply (fix_iff _ _).2
      intro z hz
      by_cases hz' : z ∈ B
      · obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz'
        have hx : x ∉ s := fun hx => hz (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [lift_in, (fix_iff s f).1 hf x hx]
      · exact lift_out _ _ hz'
    · simp [card_perms_of_finset]
  unfold vecStep
  rw [← hset, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro g hg
  have H : (lift g)⁻¹ (e y) = e (g⁻¹ y) := by
    apply (lift g).injective
    simp [Equiv.Perm.inv_def, lift_in]
  rw [H]
  rfl

lemma vec_map_inside {M a : ℕ} (e : Fin a ↪ Fin M) (ss : List (Finset (Fin a)))
    (w : Fin M → ℕ) (y : Fin a) :
    vec (ss.map (Finset.map e)) w (e y) = vec ss (w ∘ e) y := by
  induction ss generalizing y with
  | nil => rfl
  | cons s ss ih =>
    change vecStep (s.map e) (vec (ss.map (Finset.map e)) w) (e y) =
      vecStep s (vec ss (w ∘ e)) y
    rw [vecStep_map]
    exact congrArg (fun v => vecStep s v y) (funext ih)

lemma vec_map_outside {M a : ℕ} (e : Fin a ↪ Fin M) (ss : List (Finset (Fin a)))
    (w : Fin M → ℕ) (y : Fin M) (hy : ∀ z, e z ≠ y) :
    vec (ss.map (Finset.map e)) w y = mass (law ss) * w y := by
  induction ss with
  | nil => simp [vec, law, mass_start]
  | cons s ss ih =>
    change (∑ g ∈ permsOfFinset (s.map e), vec (ss.map (Finset.map e)) w (g⁻¹ y)) =
      mass (advance s (law ss)) * w y
    have H (g) (hg : g ∈ permsOfFinset (s.map e)) : g⁻¹ y = y := by
      apply inv_fix
      exact (fix_iff _ _).1 hg y (by
        intro h
        obtain ⟨z, _, he⟩ := Finset.mem_map.mp h
        exact hy z he)
    rw [Finset.sum_congr rfl (fun g hg => congrArg _ (H g hg)), ih, mass_advance]
    simp [card_perms_of_finset, mul_assoc]

-- Apply the same schedule independently on each block.
def sweep {M a : ℕ} {ι : Type} (e : ι → Fin a ↪ Fin M) (ss : List (Finset (Fin a)))
    (is : List ι) : List (Finset (Fin M)) :=
  is.flatMap (fun i => ss.map (Finset.map (e i)))

lemma sweep_legal {M a n : ℕ} {ι : Type} (e : ι → Fin a ↪ Fin M)
    (ss : List (Finset (Fin a))) (is : List ι) (h : legal n ss) :
    legal n (sweep e ss is) := by
  intro s hs
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hs
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
  rw [Finset.card_map]
  exact h t ht

lemma sweep_length {M a : ℕ} {ι : Type} (e : ι → Fin a ↪ Fin M)
    (ss : List (Finset (Fin a))) (is : List ι) :
    (sweep e ss is).length = is.length * ss.length := by
  induction is with
  | nil => simp [sweep]
  | cons i is ih =>
    change (ss.map (Finset.map (e i)) ++ sweep e ss is).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

lemma mass_law_append {M : ℕ} (ss tt : List (Finset (Fin M))) :
    mass (law (ss ++ tt)) = mass (law ss) * mass (law tt) := by
  induction ss with
  | nil => simp [law, mass_start]
  | cons s ss ih =>
    simp only [List.cons_append, law, mass_advance, ih, mul_assoc]

lemma mass_law_map {M a : ℕ} (e : Fin a ↪ Fin M) (ss : List (Finset (Fin a))) :
    mass (law (ss.map (Finset.map e))) = mass (law ss) := by
  induction ss with
  | nil => simp [law, mass_start]
  | cons s ss ih => simp [law, mass_advance, ih]

lemma vec_sweep_outside {M a : ℕ} {ι : Type} (e : ι → Fin a ↪ Fin M)
    (ss : List (Finset (Fin a))) (is : List ι) (w : Fin M → ℕ) (y : Fin M)
    (hy : ∀ i ∈ is, ∀ z, e i z ≠ y) :
    vec (sweep e ss is) w y = mass (law (sweep e ss is)) * w y := by
  induction is with
  | nil => simp [sweep, vec, law, mass_start]
  | cons i is ih =>
    change vec (ss.map (Finset.map (e i)) ++ sweep e ss is) w y =
      mass (law (ss.map (Finset.map (e i)) ++ sweep e ss is)) * w y
    rw [vec_append, vec_map_outside _ _ _ _ (hy _ (List.mem_cons_self ..)),
      ih (fun j hj => hy j (List.mem_cons_of_mem _ hj)), mass_law_append, mass_law_map, mul_assoc]

lemma vec_sweep_inside {M a : ℕ} {ι : Type} (e : ι → Fin a ↪ Fin M)
    (ss : List (Finset (Fin a))) (is : List ι) (w : Fin M → ℕ) (i : ι) (y : Fin a)
    (hdisj : ∀ i j, i ≠ j → ∀ u v, e i u ≠ e j v)
    (hbal : balanced 1 (law ss)) (hi : i ∈ is) (hn : is.Nodup) :
    a * vec (sweep e ss is) w (e i y) =
      mass (law (sweep e ss is)) * ∑ z, w (e i z) := by
  induction is with
  | nil => simp at hi
  | cons j is ih =>
    change a * vec (ss.map (Finset.map (e j)) ++ sweep e ss is) w (e i y) =
      mass (law (ss.map (Finset.map (e j)) ++ sweep e ss is)) * ∑ z, w (e i z)
    rw [vec_append, mass_law_append, mass_law_map]
    rw [List.nodup_cons] at hn
    rcases List.mem_cons.mp hi with rfl | hi
    · rw [vec_map_inside, vec_balanced _ hbal]
      have h (z : Fin a) :
          vec (sweep e ss is) w (e i z) = mass (law (sweep e ss is)) * w (e i z) :=
        vec_sweep_outside _ _ _ _ _ (fun k hk v => hdisj k i (by
          intro H
          exact hn.1 (H ▸ hk)) v z)
      simp only [Function.comp_apply, h, ← Finset.mul_sum, mul_assoc]
    · have hne : j ≠ i := fun H => hn.1 (H.symm ▸ hi)
      rw [vec_map_outside _ _ _ _ (fun z => hdisj j i hne z y)]
      rw [mul_left_comm a, ih hi hn.2, ← mul_assoc]

lemma shuffle_univ {M : ℕ} : ∀ g : Deck M, law [Finset.univ] g = 1 := by
  intro g
  have H : permsOfFinset (Finset.univ : Finset (Fin M)) = Finset.univ := by
    exact Finset.eq_univ_iff_forall.mpr (fun f => (fix_iff _ _).mpr (by simp))
  change (∑ f ∈ permsOfFinset (Finset.univ : Finset (Fin M)), start M (f⁻¹ * g)) = 1
  rw [H]
  simp [start, inv_mul_eq_one, eq_comm]

lemma shuffle_univ_legal {M n : ℕ} (hn : M ≤ n) :
    legal n ([Finset.univ] : List (Finset (Fin M))) := by simpa [legal]

-- Sweep both coordinates of the product deck to uniformize one card.
lemma grid {a b : ℕ} (ss : List (Finset (Fin a))) (tt : List (Finset (Fin b)))
    (hs : balanced 1 (law ss)) (ht : balanced 1 (law tt)) :
    ∃ uu : List (Finset (Fin (a*b))), uu.length = a * tt.length + b * ss.length ∧
      (∀ n, legal n ss → legal n tt → legal n uu) ∧ balanced 1 (law uu) := by
  let E : Fin a × Fin b ≃ Fin (a*b) := finProdFinEquiv
  let e (j : Fin b) : Fin a ↪ Fin (a*b) := ⟨fun i => E (i,j),
    fun _ _ H => congrArg Prod.fst (E.injective H)⟩
  let f (i : Fin a) : Fin b ↪ Fin (a*b) := ⟨fun j => E (i,j),
    fun _ _ H => congrArg Prod.snd (E.injective H)⟩
  have he : ∀ j k, j ≠ k → ∀ u v, e j u ≠ e k v :=
    fun j k hjk u v H => hjk (congrArg Prod.snd (E.injective H))
  have hf : ∀ i k, i ≠ k → ∀ u v, f i u ≠ f k v :=
    fun i k hik u v H => hik (congrArg Prod.fst (E.injective H))
  let S := sweep e ss (List.finRange b)
  let T := sweep f tt (List.finRange a)
  refine ⟨T ++ S, ?_, ?_, (rank_one_iff _).2 (fun x y => ?_)⟩
  · simp [S, T, sweep_length, List.length_append]
  · intro n hn hm u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact sweep_legal f tt _ hm u hu
    · exact sweep_legal e ss _ hn u hu
  · obtain ⟨⟨i,j⟩, rfl⟩ := E.surjective y
    let w : Fin (a*b) → ℕ := fun z => if z = x then 1 else 0
    rw [law_marg_vec, vec_append, mass_law_append]
    change a * b * vec T (vec S w) (f i j) = mass (law T) * mass (law S)
    have hT := vec_sweep_inside f tt (List.finRange a) (vec S w) i j hf ht
      (by simp) (List.nodup_finRange _)
    change b * vec T (vec S w) (f i j) =
      mass (law T) * ∑ z, vec S w (f i z) at hT
    have hS (z : Fin b) :
        a * vec S w (f i z) = mass (law S) * ∑ v, w (e z v) :=
      vec_sweep_inside e ss (List.finRange b) w z i he hs (by simp) (List.nodup_finRange _)
    rw [mul_assoc, hT, mul_left_comm a, Finset.mul_sum]
    simp_rw [hS, ← Finset.mul_sum]
    have hsum : ∑ z : Fin b, ∑ v : Fin a, w (e z v) = 1 := by
      calc
        _ = ∑ v : Fin a, ∑ z : Fin b, w (e z v) := Finset.sum_comm
        _ = ∑ p : Fin a × Fin b, w (E p) := (Fintype.sum_prod_type (fun p => w (E p))).symm
        _ = 1 := by rw [Equiv.sum_comp E w]; simp [w]
    rw [hsum, mul_one]

lemma smooth_rank_one (M n : ℕ) (hM : 0 < M) :
    attainable M n 1 ↔ ∀ p, p.Prime → p ∣ M → p ≤ n := by
  constructor
  · intro h p hp hd
    exact prime_rank M n 1 p hM h hp (by simpa [Nat.descFactorial_succ] using hd)
  · revert hM
    induction M using Nat.strong_induction_on with
    | h M ih =>
      intro hpos h
      by_cases h1 : M = 1
      · subst M
        refine ⟨[], by simp [legal], marg_const (c := 1) (fun g => ?_)⟩
        have hg : g = 1 := Equiv.Perm.ext (fun x => Subsingleton.elim _ _)
        simp [law, start, hg]
      · obtain ⟨p, hp, b, hb⟩ := Nat.exists_prime_and_dvd h1
        have hbp : 0 < b := by
          by_contra hb0
          have : b = 0 := by omega
          simp [this] at hb
          omega
        have hbl : b < M := by
          rw [hb]
          simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hbp
        obtain ⟨tt, ht, hbt⟩ := ih b hbl hbp (fun q hq hqb =>
          h q hq (hqb.trans (by rw [hb]; exact Nat.dvd_mul_left _ _)))
        have hpn := h p hp ⟨b, hb⟩
        obtain ⟨uu, _, hu, hbu⟩ := grid [Finset.univ] tt (marg_const (shuffle_univ (M := p))) hbt
        rw [hb]
        exact ⟨uu, hu n (shuffle_univ_legal hpn) ht, hbu⟩

lemma grid_test (a b n : ℕ) (_ : 0 < a) (_ : 0 < b) (ha : a ≤ n) (hb : b ≤ n) :
    test (a*b) n 1 (a+b) = true := by
  obtain ⟨ss, hl, hs, hbal⟩ := grid [Finset.univ] [Finset.univ]
    (marg_const (shuffle_univ (M := a))) (marg_const (shuffle_univ (M := b)))
  exact test_exact.mpr ⟨ss, by simpa using hl, hs n (shuffle_univ_legal ha) (shuffle_univ_legal hb), hbal⟩

lemma four_outside (s : Finset (Fin 4)) (h : s.card ≤ 3) : ∃ x, x ∉ s := by
  by_contra! H
  have E := Finset.eq_univ_iff_forall.mpr H
  simp [E] at h

lemma marg_two_first_fixed {M : ℕ} (s t : Finset (Fin M))
    (x y : Fin M) (hx : x ∉ s) :
    marg (law [t,s]) x y = s.card.factorial * marg (law [t]) x y := by
  simp only [law, marg_advance (q := advance s (start M)),
    marg_advance (s := t) (q := start M),
    marg_advance_start_outside s x hx, Finset.mul_sum]

def four_schedule : List (Finset (Fin 4)) := [{0, 1, 3}, {0, 2}, {2, 3}, {0, 1}]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1200000 in
lemma four_schedule_counts : ∀ g, law four_schedule g = 2 := by decide

lemma four_schedule_legal : legal 3 four_schedule := by
  intro s hs
  simp only [four_schedule, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  all_goals decide

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
lemma four_middle : ∀ (s : Finset (Fin 4)) (x y : Fin 4), s.card ≤ 3 →
    4 * marg (law [s]) x y ≠ s.card.factorial := by decide

-- The outer shuffles fix an input and an output respectively.
lemma four_not_three : test 4 3 4 3 ≠ true := by
  intro h
  obtain ⟨ss, hl, hs, hb⟩ := test_exact.mp h
  have he : ∃ u v w : Finset (Fin 4), ss = [u,v,w] := by
    rcases ss with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨z, zs⟩⟩⟩⟩
    · simp at hl
    · simp at hl
    · simp at hl
    · exact ⟨u,v,w,rfl⟩
    · simp at hl
  obtain ⟨u,v,w,rfl⟩ := he
  have hleg (s : Finset (Fin 4)) (hm : s ∈ [u,v,w]) : s.card ≤ 3 := hs s hm
  obtain ⟨x, hx⟩ := four_outside w (hleg w (by simp))
  obtain ⟨y, hy⟩ := four_outside u (hleg u (by simp))
  have h1 := marg_const (c := law [u,v,w] 1) (fun g => rank_full_constant hb g 1)
  have H := (rank_one_iff _).1 h1 x y
  have E : marg (law [u,v,w]) x y =
      u.card.factorial * (w.card.factorial * marg (law [v]) x y) := by
    change marg (advance u (law [v,w])) x y = _
    rw [marg_outside _ _ _ _ hy, marg_two_first_fixed _ _ _ _ hx]
  have hm : mass (law [u,v,w]) =
      u.card.factorial * (v.card.factorial * w.card.factorial) := by
    simp only [law, mass_advance, mass_start, mul_one]
  rw [E, hm] at H
  have H' : (u.card.factorial * w.card.factorial) * (4 * marg (law [v]) x y) =
      (u.card.factorial * w.card.factorial) * v.card.factorial := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using H
  exact four_middle v x y (hleg v (by simp))
    (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) H')

lemma four_cost : costAtMost 4 3 4 4 = some 4 := by
  have hb : balanced 4 (law four_schedule) := rank_full_const four_schedule_counts
  obtain ⟨t, ht, hleast⟩ := min_cost 4 3 4 ⟨four_schedule, four_schedule_legal, hb⟩
  have hle : t ≤ 4 := hleast.2 ⟨four_schedule, rfl, four_schedule_legal, hb⟩
  obtain ⟨ss, hl, hs, hbal⟩ := hleast.1
  have hge : 4 ≤ t := by
    by_contra h
    exact four_not_three (test_le.mpr ⟨ss, by omega, hs, hbal⟩)
  have he : t = 4 := by omega
  simpa only [he] using ht 4 hle

end Shuffle36071

open Shuffle36071

theorem OMA.solution : type_of% @OMA.S_mo_36071.main := by
  exact ⟨test_ops, stabilization, min_cost, prime_rank, prime_zero, @anchor,
    smooth_rank_one, grid_test, four_cost⟩
