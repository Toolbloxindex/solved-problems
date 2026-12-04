import OMAStatements.S_mo_364189

namespace OMA.Mo364189

open MvPolynomial
open scoped BigOperators

variable {K σ ι κ : Type} [Field K]
variable (o : MonomialOrder σ)

noncomputable abbrev piece (d : (σ →₀ ℕ)) (g : (MvPolynomial σ K)) : (MvPolynomial σ K) := monomial d 1 * g

-- Filter the span of monomial multiples by their exponents.
noncomputable def cut (g : ι → (MvPolynomial σ K)) (s : Set (σ →₀ ℕ)) : Submodule K (MvPolynomial σ K) :=
  Submodule.span K {f | ∃ d i, d + o.degree (g i) ∈ s ∧ f = piece d (g i)}

noncomputable abbrev below (g : ι → (MvPolynomial σ K)) (a : (σ →₀ ℕ)) :=
  cut o g {d | o.toSyn d < o.toSyn a}

noncomputable abbrev atMost (g : ι → (MvPolynomial σ K)) (a : (σ →₀ ℕ)) :=
  cut o g {d | o.toSyn d ≤ o.toSyn a}

lemma piece_lc (g : (MvPolynomial σ K)) (hg : o.leadingCoeff g = 1) (d : (σ →₀ ℕ)) :
    o.leadingCoeff (piece d g) = 1 := by
  simp [piece, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_monomial, hg]

lemma piece_degree (g : (MvPolynomial σ K)) (hg : o.leadingCoeff g = 1) (d : (σ →₀ ℕ)) :
    o.degree (piece d g) = d + o.degree g := by
  classical
  have hn : g ≠ 0 := by
    intro h
    simpa [h] using hg
  rw [piece, MonomialOrder.degree_mul (by simp) hn, MonomialOrder.degree_monomial]
  simp

lemma belongs_cut {g : ι → (MvPolynomial σ K)} {d : (σ →₀ ℕ)} {i : ι} {s : Set (σ →₀ ℕ)}
    (h : d + o.degree (g i) ∈ s) : piece d (g i) ∈ cut o g s :=
  Submodule.subset_span ⟨d, i, h, rfl⟩

lemma cut_mono {g : ι → (MvPolynomial σ K)} {s t : Set (σ →₀ ℕ)} (h : s ⊆ t) : cut o g s ≤ cut o g t := by
  apply Submodule.span_mono
  rintro _ ⟨d, i, hd, rfl⟩
  exact ⟨d, i, h hd, rfl⟩

lemma expand_ideal (g : ι → (MvPolynomial σ K)) {f : (MvPolynomial σ K)} (hf : f ∈ Ideal.span (Set.range g)) :
    ∃ a, f ∈ atMost o g a := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    refine ⟨o.degree (g i), ?_⟩
    convert belongs_cut o (g := g) (d := 0) (i := i)
      (s := {b | o.toSyn b ≤ o.toSyn (o.degree (g i))}) (by simp) using 1
    simp [piece, monomial_zero']
  | zero => exact ⟨0, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    rcases le_total (o.toSyn a) (o.toSyn b) with h | h
    · exact ⟨b, Submodule.add_mem _ (cut_mono o (fun _ hd => le_trans hd h) ha) hb⟩
    · exact ⟨a, Submodule.add_mem _ ha (cut_mono o (fun _ hd => le_trans hd h) hb)⟩
  | smul p x _ hx =>
    obtain ⟨a, ha⟩ := hx
    have translate (e : (σ →₀ ℕ)) : ∀ {y : (MvPolynomial σ K)}, y ∈ atMost o g a →
        monomial e (1 : K) * y ∈ atMost o g (e + a) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨d, i, hd, rfl⟩ := hz
        rw [piece, ← mul_assoc, monomial_mul, one_mul]
        apply belongs_cut o (g := g) (i := i)
        change o.toSyn ((e + d) + o.degree (g i)) ≤ o.toSyn (e + a)
        rw [add_assoc, map_add o.toSyn e, map_add o.toSyn e]
        exact add_le_add_right hd _
      | zero => simp
      | add u v _ _ hu hv => rw [mul_add]; exact Submodule.add_mem _ hu hv
      | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
    refine ⟨o.degree p + a, ?_⟩
    change p * x ∈ _
    rw [congrArg (fun q => q * x) p.as_sum, Finset.sum_mul]
    apply Submodule.sum_mem
    intro e he
    have hde : o.toSyn e ≤ o.toSyn (o.degree p) :=
      (MonomialOrder.degree_le_iff.mp le_rfl) e he
    have ht := cut_mono o (g := g)
      (s := {b | o.toSyn b ≤ o.toSyn (e + a)})
      (t := {b | o.toSyn b ≤ o.toSyn (o.degree p + a)})
      (by intro b hb; exact le_trans hb (by rw [map_add, map_add]; exact add_le_add_left hde _))
      (translate e ha)
    have hc := Submodule.smul_mem _ (coeff e p) ht
    rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one] at hc
    exact hc

lemma below_bound {g : ι → (MvPolynomial σ K)} {a : (σ →₀ ℕ)} {f : (MvPolynomial σ K)} (hf : f ∈ below o g a) :
    f = 0 ∨ ∃ b, o.toSyn b < o.toSyn a ∧ f ∈ atMost o g b := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, i, hd, rfl⟩ := hx
    exact Or.inr ⟨_, hd, belongs_cut o (g := g) (i := i) le_rfl⟩
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | ⟨b, hb, hxb⟩
    · simpa using hy
    rcases hy with rfl | ⟨c, hc, hyc⟩
    · exact Or.inr ⟨b, hb, by simpa using hxb⟩
    rcases le_total (o.toSyn b) (o.toSyn c) with h | h
    · exact Or.inr ⟨c, hc, Submodule.add_mem _ (cut_mono o (fun _ hd => le_trans hd h) hxb) hyc⟩
    · exact Or.inr ⟨b, hb, Submodule.add_mem _ hxb (cut_mono o (fun _ hd => le_trans hd h) hyc)⟩
  | smul c x _ hx =>
    rcases hx with rfl | ⟨b, hb, hxb⟩
    · simp
    · exact Or.inr ⟨b, hb, Submodule.smul_mem _ c hxb⟩

def HasReduction (g : ι → (MvPolynomial σ K)) : Prop :=
  ∀ i j (d e : (σ →₀ ℕ)), d + o.degree (g i) = e + o.degree (g j) →
    piece d (g i) - piece e (g j) ∈ below o g (d + o.degree (g i))

lemma degree_bound {g : ι → MvPolynomial σ K} (hg : ∀ i, o.leadingCoeff (g i) = 1)
    {a : σ →₀ ℕ} {f : MvPolynomial σ K} (hf : f ∈ atMost o g a) :
    o.toSyn (o.degree f) ≤ o.toSyn a := by
  classical
  have hz : o.toSyn 0 ≤ o.toSyn a := o.toSyn_monotone bot_le
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨d, i, hd, rfl⟩ := hp
    change o.toSyn (d + o.degree (g i)) ≤ o.toSyn a at hd
    simpa only [piece_degree o _ (hg i)] using hd
  | zero => simpa using hz
  | add x y _ _ hx hy =>
    exact MonomialOrder.degree_add_le.trans (max_le hx hy)
  | smul c x _ hx =>
    by_cases hc : c = 0
    · simp [hc, hz]
    by_cases hxz : x = 0
    · simp [hxz, hz]
    rw [← C_mul', MonomialOrder.degree_mul (C_ne_zero.mpr hc) hxz]
    simpa using hx

-- Cancellation at the largest exponent can be replaced by lower terms.
lemma leading_dvd (g : ι → (MvPolynomial σ K)) (hg : ∀ i, o.leadingCoeff (g i) = 1)
    (hs : HasReduction o g) {f : (MvPolynomial σ K)} (hf : f ∈ Ideal.span (Set.range g)) (hn : f ≠ 0) :
    ∃ i, o.degree (g i) ≤ o.degree f := by
  classical
  obtain ⟨a, ha⟩ := expand_ideal o g hf
  letI := o.wf
  have hmain (b : o.syn) : f ∈ atMost o g (o.toSyn.symm b) →
      ∃ i, o.degree (g i) ≤ o.degree f := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      let a := o.toSyn.symm b
      change f ∈ atMost o g a → _
      intro hfa
      have descend (hl : f ∈ below o g a) : ∃ i, o.degree (g i) ≤ o.degree f := by
        obtain hz | ⟨d, hd, hfd⟩ := below_bound o hl
        · exact (hn hz).elim
        · exact ih (o.toSyn d) (by simpa [a] using hd) (by simpa using hfd)
      by_cases ht : ∃ i d, d + o.degree (g i) = a
      · obtain ⟨j, e, he⟩ := ht
        have hquot : ∀ {p : (MvPolynomial σ K)}, p ∈ atMost o g a →
            p - coeff a p • piece e (g j) ∈ below o g a := by
          intro p hp
          induction hp using Submodule.span_induction with
          | mem p hp =>
            obtain ⟨d, i, hd, rfl⟩ := hp
            rcases lt_or_eq_of_le hd with h | h
            · have hz := MonomialOrder.coeff_eq_zero_of_lt
                (show o.toSyn (o.degree (piece d (g i))) < o.toSyn a by
                  rw [piece_degree o _ (hg i)]; exact h)
              simpa [hz] using belongs_cut o (g := g) (i := i) (s := {b | o.toSyn b < o.toSyn a}) h
            · have h' := o.toSyn.injective h
              have hc : coeff a (piece d (g i)) = 1 := by
                have hdeg := piece_degree o (g i) (hg i) d
                rw [← h', ← hdeg]
                exact piece_lc o (g i) (hg i) d
              simpa [hc, h'] using hs i j d e (h'.trans he.symm)
          | zero => simp
          | add x y _ _ hx hy =>
            rw [coeff_add, add_smul, add_sub_add_comm]
            exact Submodule.add_mem _ hx hy
          | smul c x _ hx =>
            rw [coeff_smul, smul_eq_mul, mul_smul, ← smul_sub]
            exact Submodule.smul_mem _ c hx
        by_cases hd : o.toSyn a ≤ o.toSyn (o.degree f)
        · exact ⟨j, by
            have hle := degree_bound o hg hfa
            rw [o.toSyn.injective (le_antisymm hle hd), ← he]
            exact le_add_left le_rfl⟩
        · have hz := MonomialOrder.coeff_eq_zero_of_lt (lt_of_not_ge hd)
          exact descend (by simpa [hz] using hquot hfa)
      · apply descend
        refine cut_mono o (g := g) (s := {d | o.toSyn d ≤ o.toSyn a ∧ ∃ i e, e + o.degree (g i) = d}) ?_ ?_
        · intro d hd
          exact lt_of_le_of_ne hd.1 (fun h => ht (by simpa [o.toSyn.injective h] using hd.2))
        · apply (Submodule.span_le.2 ?_) hfa
          rintro _ ⟨d, i, hd, rfl⟩
          exact belongs_cut o (g := g) (i := i) ⟨hd, i, d, rfl⟩
  exact hmain (o.toSyn a) (by simpa using ha)

-- Disjoint leading supports allow a product to cancel each leading term.
lemma intersection_of_disjoint
    (g : ι → MvPolynomial σ K) (h : κ → MvPolynomial σ K)
    (hg : ∀ i, o.leadingCoeff (g i) = 1)
    (hh : ∀ i, o.leadingCoeff (h i) = 1)
    (dg : HasReduction o g) (dh : HasReduction o h)
    (disj : ∀ i j v, o.degree (g i) v = 0 ∨ o.degree (h j) v = 0) :
    Ideal.span (Set.range g) ⊓ Ideal.span (Set.range h) =
      Ideal.span (Set.range g) * Ideal.span (Set.range h) := by
  classical
  apply le_antisymm _ Ideal.mul_le_inf
  let I := Ideal.span (Set.range g)
  let J := Ideal.span (Set.range h)
  letI := o.wellFoundedLT_syn
  suffices ∀ b : o.syn, ∀ f : MvPolynomial σ K, o.toSyn (o.degree f) = b →
      f ∈ I → f ∈ J → f ∈ I * J by
    intro f hf
    exact this _ f rfl hf.1 hf.2
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro f hb hfI hfJ
    by_cases hz : f = 0
    · simp [hz]
    obtain ⟨i, hi⟩ := leading_dvd o g hg dg hfI hz
    obtain ⟨j, hj⟩ := leading_dvd o h hh dh hfJ hz
    have hmul : o.degree (g i) + o.degree (h j) ≤ o.degree f := by
      intro v
      change (o.degree (g i) + o.degree (h j)) v ≤ o.degree f v
      rcases disj i j v with hl | hr
      · simpa only [Finsupp.add_apply, hl, zero_add] using hj v
      · simpa only [Finsupp.add_apply, hr, add_zero] using hi v
    let a := o.degree f - (o.degree (g i) + o.degree (h j))
    let t := monomial a (o.leadingCoeff f) * (g i * h j)
    have ht : t ∈ I * J :=
      Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul (Ideal.subset_span ⟨i, rfl⟩)
        (Ideal.subset_span ⟨j, rfl⟩))
    have hg' : g i ≠ 0 := MonomialOrder.Monic.ne_zero (hg i)
    have hh' : h j ≠ 0 := MonomialOrder.Monic.ne_zero (hh j)
    have hc : o.leadingCoeff f ≠ 0 := MonomialOrder.coeff_degree_ne_zero_iff.mpr hz
    have htd : o.degree t = o.degree f := by
      dsimp [t]
      rw [MonomialOrder.degree_mul (by simpa using hc) (mul_ne_zero hg' hh'),
        MonomialOrder.degree_mul hg' hh', MonomialOrder.degree_monomial, if_neg hc]
      exact tsub_add_cancel_of_le hmul
    have htc : o.leadingCoeff t = o.leadingCoeff f := by
      simp [t, MonomialOrder.leadingCoeff_mul, hg, hh]
    have hft : f - t ∈ I * J := by
      by_cases hzero : f - t = 0
      · simpa [hzero] using (I * J).zero_mem
      have hle := (MonomialOrder.degree_sub_le (m := o) (f := f) (g := t))
      rw [htd, max_self] at hle
      have hlt : o.toSyn (o.degree (f - t)) < b := by
        rw [← hb]
        refine lt_of_le_of_ne hle fun he => ?_
        have hcoeff := (MonomialOrder.coeff_degree_ne_zero_iff (m := o)).mpr hzero
        rw [o.toSyn.injective he, coeff_sub] at hcoeff
        apply hcoeff
        change o.leadingCoeff f - coeff (o.degree f) t = 0
        rw [← htd]
        change o.leadingCoeff f - o.leadingCoeff t = 0
        rw [htc]
        exact sub_self _
      exact ih _ hlt _ rfl (I.sub_mem hfI (Ideal.mul_le_left ht))
        (J.sub_mem hfJ (Ideal.mul_le_right ht))
    simpa using (I * J).add_mem hft ht

lemma translate_below {g : ι → MvPolynomial σ K} {a : σ →₀ ℕ}
    (e : σ →₀ ℕ) {f : MvPolynomial σ K} (hf : f ∈ below o g a) :
    monomial e (1 : K) * f ∈ below o g (e + a) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨d, i, hd, rfl⟩ := hf
    rw [piece, ← mul_assoc, monomial_mul, one_mul]
    apply belongs_cut o (g := g) (i := i)
    change o.toSyn ((e + d) + o.degree (g i)) < o.toSyn (e + a)
    rw [add_assoc, map_add o.toSyn e, map_add o.toSyn e]
    exact add_lt_add_right hd _
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

end OMA.Mo364189

namespace OMA.Mo364189

open MvPolynomial
open scoped BigOperators

variable {K σ α β ι : Type} [Field K] [LinearOrder α] [LinearOrder β]
variable (o : MonomialOrder σ) (x : α → β → σ)

noncomputable abbrev entry (i : α) (j : β) : σ →₀ ℕ := Finsupp.single (x i j) 1

noncomputable def diagonal {r : ℕ} (a : Fin r → α) (b : Fin r → β) : σ →₀ ℕ :=
  ∑ i, entry x (a i) (b i)

def DiagonalOrder : Prop :=
  ∀ ⦃i i' j j'⦄, i < i' → j < j' →
    o.toSyn (entry x i j' + entry x i' j) < o.toSyn (entry x i j + entry x i' j')

lemma monotone_perm {r : ℕ} (a : Fin r → α) (ha : Monotone a)
    (p : Equiv.Perm (Fin r)) (hp : Monotone (a ∘ p)) : a ∘ p = a := by
  classical
  have hcount (c : α) : (∑ i, if a (p i) < c then 1 else 0 : ℕ) =
      ∑ i, if a i < c then 1 else 0 :=
    Equiv.sum_comp p (fun i => if a i < c then 1 else 0)
  funext j
  change a (p j) = a j
  apply le_antisymm
  · by_contra! h
    have H (i : Fin r) : (if a (p i) < a (p j) then 1 else 0 : ℕ) ≤
        (if a i < a (p j) then 1 else 0) := by
      split_ifs with h₁ h₂
      · rfl
      · exfalso
        have hij : i < j := lt_of_not_ge (fun hij => (not_lt_of_ge (hp hij)) h₁)
        exact h₂ ((ha hij.le).trans_lt h)
      · omega
      · rfl
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => H i)
      ⟨j, Finset.mem_univ _, by simp [h]⟩
    exact (ne_of_lt hh) (hcount _)
  · by_contra! h
    have H (i : Fin r) : (if a i < a j then 1 else 0 : ℕ) ≤
        (if a (p i) < a j then 1 else 0) := by
      split_ifs with h₁ h₂
      · rfl
      · exfalso
        have hij : i < j := lt_of_not_ge (fun hij => (not_lt_of_ge (ha hij)) h₁)
        exact h₂ ((hp hij.le).trans_lt h)
      · omega
      · rfl
    have hh := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => H i)
      ⟨j, Finset.mem_univ _, by simp [h]⟩
    exact (ne_of_gt hh) (hcount _)

lemma diagonal_exchange (hx : DiagonalOrder o x) {r : ℕ}
    (a : Fin r → α) (b : Fin r → β) {i j : Fin r} (ha : a j < a i) (hb : b i < b j) :
    o.toSyn (diagonal x a b) <
      o.toSyn (diagonal x (a ∘ Equiv.swap i j) b) := by
  classical
  have hij : i ≠ j := fun h => by subst j; exact (lt_irrefl _) ha
  let S := (Finset.univ.erase i).erase j
  have H (f : Fin r → σ →₀ ℕ) : ∑ k, f k = (∑ k ∈ S, f k) + (f j + f i) := by
    rw [← add_assoc, Finset.sum_erase_add _ _ (by simp [Ne.symm hij]), Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rw [diagonal, diagonal, H, H]
  have hs : (∑ k ∈ S, entry x (a k) (b k)) =
      ∑ k ∈ S, entry x ((a ∘ Equiv.swap i j) k) (b k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    simp [Equiv.swap_apply_of_ne_of_ne hk.2 hk.1]
  rw [← hs, map_add o.toSyn (∑ k ∈ S, entry x (a k) (b k)),
    map_add o.toSyn (∑ k ∈ S, entry x (a k) (b k))]
  apply add_lt_add_right
  simpa only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    add_comm (entry x (a j) (b i)) (entry x (a i) (b j))] using hx ha hb

-- Any inversion with unequal rows admits a strictly increasing exchange.
lemma diagonal_rearrange (hx : DiagonalOrder o x) {r : ℕ}
    (a : Fin r → α) (b : Fin r → β) (ha : Monotone a) (hb : StrictMono b)
    (p : Equiv.Perm (Fin r)) :
    o.toSyn (diagonal x (a ∘ p) b) ≤ o.toSyn (diagonal x a b) ∧
      (o.toSyn (diagonal x (a ∘ p) b) = o.toSyn (diagonal x a b) → a ∘ p = a) := by
  classical
  let w (q : Equiv.Perm (Fin r)) := o.toSyn (diagonal x (a ∘ q) b)
  obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ w ⟨1, Finset.mem_univ _⟩
  have mono_of_max (u : Equiv.Perm (Fin r)) (hu : ∀ v, w v ≤ w u) :
      Monotone (a ∘ u) := by
    intro i j hij
    by_contra! h
    have hij' : i < j := lt_of_le_of_ne hij (fun e => by subst j; exact (lt_irrefl _) h)
    have hlt : w u < w ((Equiv.swap i j).trans u) :=
      diagonal_exchange o x hx (a ∘ u) b h (hb hij')
    exact not_lt_of_ge (hu _) hlt
  have hq' : a ∘ q = a := monotone_perm a ha q (mono_of_max q (fun v => hq v (Finset.mem_univ _)))
  have hbnd : ∀ v : Equiv.Perm (Fin r), w v ≤ o.toSyn (diagonal x a b) := by
    intro v
    simpa only [w, hq'] using hq v (Finset.mem_univ _)
  exact ⟨hbnd p, fun h => monotone_perm a ha p (mono_of_max p (fun v => (hbnd v).trans_eq h.symm))⟩

noncomputable def minor {r : ℕ} (a : Fin r → α) (b : Fin r → β) : MvPolynomial σ K :=
  (Matrix.of fun i j => X (x (a i) (b j))).det

lemma prod_entries (s : Finset ι) (v : ι → σ) :
    (∏ i ∈ s, (X (v i) : MvPolynomial σ K)) =
      monomial (∑ i ∈ s, Finsupp.single (v i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero']
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    change monomial _ 1 * monomial _ 1 = _
    rw [monomial_mul, one_mul]

lemma minor_expansion {r : ℕ} (a : Fin r → α) (b : Fin r → β) :
    (minor x a b : MvPolynomial σ K) =
      ∑ p : Equiv.Perm (Fin r), monomial (diagonal x (a ∘ p) b)
        (((Equiv.Perm.sign p : ℤˣ) : ℤ) : K) := by
  classical
  rw [minor, Matrix.det_apply']
  apply Finset.sum_congr rfl
  intro p _
  simp only [Matrix.of_apply, prod_entries, diagonal, Function.comp_apply]
  rw [← map_intCast (C : K →+* MvPolynomial σ K), ← monomial_zero', monomial_mul]
  simp

lemma minor_top (hx : DiagonalOrder o x) {r : ℕ} (a : Fin r → α) (b : Fin r → β)
    (ha : StrictMono a) (hb : StrictMono b) :
    o.degree (minor x a b : MvPolynomial σ K) = diagonal x a b ∧
      o.leadingCoeff (minor x a b : MvPolynomial σ K) = 1 := by
  classical
  have hstrict (p : Equiv.Perm (Fin r)) (hp : p ≠ 1) :
      o.toSyn (diagonal x (a ∘ p) b) < o.toSyn (diagonal x a b) := by
    have H := diagonal_rearrange o x hx a b ha.monotone hb p
    refine lt_of_le_of_ne H.1 (fun h => hp ?_)
    apply Equiv.ext
    intro i
    exact ha.injective (congrFun (H.2 h) i)
  have hc : coeff (diagonal x a b) (minor x a b : MvPolynomial σ K) = 1 := by
    rw [minor_expansion, coeff_sum, Finset.sum_eq_single 1]
    · simp [coeff_monomial]
    · intro p _ hp
      have hne := (hstrict p hp).ne
      rw [coeff_monomial, if_neg (fun h => hne (congrArg o.toSyn h))]
    · simp
  have hle : o.toSyn (o.degree (minor x a b : MvPolynomial σ K)) ≤ o.toSyn (diagonal x a b) := by
    rw [minor_expansion]
    apply MonomialOrder.degree_sum_le.trans
    apply Finset.sup_le
    intro p _
    rw [MonomialOrder.degree_monomial]
    split_ifs
    · exact o.toSyn_monotone bot_le
    · exact (diagonal_rearrange o x hx a b ha.monotone hb p).1
  have he : o.degree (minor x a b : MvPolynomial σ K) = diagonal x a b := by
    apply o.toSyn.injective
    refine le_antisymm hle (le_of_not_gt fun h => ?_)
    exact one_ne_zero (hc.symm.trans (MonomialOrder.coeff_eq_zero_of_lt h))
  exact ⟨he, by change coeff _ _ = _; rwa [he]⟩

end OMA.Mo364189
namespace OMA.Mo364189

open MvPolynomial
open scoped BigOperators

lemma insert_mono {α : Type} [LinearOrder α] {r : ℕ} (p : Fin (r + 1))
    (z : α) (a : Fin r → α) (ha : Monotone a)
    (hleft : ∀ i, i.castSucc < p → a i ≤ z)
    (hright : ∀ i, p ≤ i.castSucc → z ≤ a i) :
    Monotone (p.insertNth z a) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  by_cases hi : i = p
  · subst i
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hij.ne'
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    apply hright
    exact le_of_not_gt (fun h => (not_lt_of_ge (Fin.succAbove_of_castSucc_lt p j h ▸ h.le)) hij)
  by_cases hj : j = p
  · subst j
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hij.ne
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    apply hleft
    exact lt_of_not_ge (fun h => by
      rw [Fin.succAbove_of_le_castSucc p i h] at hij
      exact (not_lt_of_ge (h.trans (Fin.castSucc_lt_succ_iff.mpr le_rfl).le)) hij)
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  exact ha (Fin.succAbove_lt_succAbove_iff.mp hij).le

lemma insert_strictMono {α : Type} [LinearOrder α] {r : ℕ} (p : Fin (r + 1))
    (z : α) (a : Fin r → α) (ha : StrictMono a)
    (hleft : ∀ i, i.castSucc < p → a i < z)
    (hright : ∀ i, p ≤ i.castSucc → z < a i) :
    StrictMono (p.insertNth z a) := by
  intro i j hij
  by_cases hi : i = p
  · subst i
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hij.ne'
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    apply hright
    exact le_of_not_gt (fun h => (not_lt_of_ge (Fin.succAbove_of_castSucc_lt p j h ▸ h.le)) hij)
  by_cases hj : j = p
  · subst j
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hij.ne
    rw [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    apply hleft
    exact lt_of_not_ge (fun h => by
      rw [Fin.succAbove_of_le_castSucc p i h] at hij
      exact (not_lt_of_ge (h.trans (Fin.castSucc_lt_succ_iff.mpr le_rfl).le)) hij)
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  exact ha (Fin.succAbove_lt_succAbove_iff.mp hij)

lemma adjacent_insert {α : Type} {r : ℕ} (a b : Fin r → α) (t : Fin r)
    (h : ∀ i, i ≠ t → a i = b i) :
    (t.castSucc.insertNth (a t) b : Fin (r + 1) → α) ∘ t.succ.succAbove = a := by
  funext i
  change (t.castSucc.insertNth (a t) b : Fin (r + 1) → α) (t.succ.succAbove i) = a i
  rcases lt_trichotomy i t with hi | rfl | hi
  · rw [Fin.succAbove_succ_of_le t i hi.le, ← Fin.succAbove_castSucc_of_lt t i hi,
      Fin.insertNth_apply_succAbove, h i hi.ne]
  · rw [Fin.succAbove_succ_of_le _ _ le_rfl, Fin.insertNth_apply_same]
  · rw [Fin.succAbove_succ_of_lt t i hi, ← Fin.succAbove_castSucc_of_le t i hi.le,
      Fin.insertNth_apply_succAbove, h i hi.ne']

lemma insert_permute {α : Type} {r : ℕ} (a : Fin r → α) (z : α)
    (p q : Fin (r + 1)) :
    ∃ π : Equiv.Perm (Fin (r + 1)), q.insertNth z a = p.insertNth z a ∘ π := by
  refine ⟨(finSuccEquiv' q).trans (finSuccEquiv' p).symm, ?_⟩
  funext i
  by_cases hi : i = q
  · subst i
    simp [finSuccEquiv']
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [finSuccEquiv']

end OMA.Mo364189

namespace OMA.Mo364189

open MvPolynomial
open scoped BigOperators

variable {K σ α β : Type} [Field K] [LinearOrder α] [LinearOrder β]
variable (o : MonomialOrder σ) (x : α → β → σ)

abbrev Selection (B : Set β) (r : ℕ) :=
  {b : Fin r → β // StrictMono b ∧ ∀ i, b i ∈ B}

noncomputable def generator {r : ℕ} (a : Fin r → α) {B : Set β}
    (b : Selection B r) : MvPolynomial σ K :=
  minor x a b.val

lemma generator_degree (hx : DiagonalOrder o x) {r : ℕ}
    (a : Fin r → α) (ha : StrictMono a) {B : Set β} (b : Selection B r) :
    o.degree (generator x a b : MvPolynomial σ K) = diagonal x a b.val :=
  (minor_top o x hx a b.val ha b.property.1).1

lemma generator_monic (hx : DiagonalOrder o x) {r : ℕ}
    (a : Fin r → α) (ha : StrictMono a) {B : Set β} (b : Selection B r) :
    o.leadingCoeff (generator x a b : MvPolynomial σ K) = 1 :=
  (minor_top o x hx a b.val ha b.property.1).2

lemma diagonal_apply [DecidableEq σ] (inj : Function.Injective (Function.uncurry x)) {r : ℕ}
    (a : Fin r → α) (ha : StrictMono a) (b : Fin r → β) (v : σ) :
    diagonal x a b v = if ∃ i, x (a i) (b i) = v then 1 else 0 := by
  classical
  rw [diagonal, Finsupp.finsetSum_apply]
  by_cases hv : ∃ i, x (a i) (b i) = v
  · obtain ⟨i, hi⟩ := hv
    rw [if_pos ⟨i, hi⟩, Finset.sum_eq_single i]
    · simp [entry, hi]
    · intro j _ hj
      have hne : x (a j) (b j) ≠ v := by
        intro h
        have hpair := inj (a₁ := (a j, b j)) (a₂ := (a i, b i)) (h.trans hi.symm)
        exact hj (ha.injective (congrArg Prod.fst hpair))
      simp [entry, Finsupp.single_apply, hne]
    · simp
  · rw [if_neg hv]
    apply Finset.sum_eq_zero
    intro i _
    have hn : x (a i) (b i) ≠ v := fun h => hv ⟨i, h⟩
    simp [entry, hn]

lemma diagonal_insert {r : ℕ} (a : Fin r → α) (u : Fin (r + 1) → β)
    (z : α) (j : Fin (r + 1)) :
    diagonal x (j.insertNth z a) u = entry x z (u j) + diagonal x a (u ∘ j.succAbove) := by
  rw [diagonal, Fin.sum_univ_succAbove _ j]
  simp [diagonal]

lemma laplace_zero {r : ℕ} (a : Fin r → α) (t : Fin r) (u : Fin (r + 1) → β) :
    ∑ j : Fin (r + 1), (-1 : K) ^ j.val •
      piece (entry x (a t) (u j)) (minor x a (u ∘ j.succAbove) : MvPolynomial σ K) = 0 := by
  let row : Fin (r + 1) → α := (0 : Fin (r + 1)).insertNth (a t) a
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) (MvPolynomial σ K) :=
    Matrix.of fun i j => X (x (row i) (u j))
  have hr0 : row 0 = a t := Fin.insertNth_apply_same _ _ _
  have hrs (i : Fin r) : row i.succ = a i := by
    simpa only [Fin.succAbove_zero] using Fin.insertNth_apply_succAbove
      (α := fun _ => α) (0 : Fin (r + 1)) (a t) a i
  have hm : M.det = 0 := Matrix.det_zero_of_row_eq (i := 0) (j := t.succ)
    (Fin.succ_ne_zero _).symm (by funext j; simp [M, hr0, hrs])
  rw [Matrix.det_succ_row_zero] at hm
  convert hm using 1
  apply Finset.sum_congr rfl
  intro j _
  have he : M.submatrix Fin.succ j.succAbove =
      Matrix.of (fun i l : Fin r => X (x (a i) ((u ∘ j.succAbove) l))) := by
    ext i l
    simp [M, hrs]
  rw [he, ← C_mul']
  simp [M, hr0, piece, entry, minor, X, map_pow, mul_assoc]

-- Laplace expansion along a repeated row supplies the relations for one column change.
lemma adjacent_reduction (hx : DiagonalOrder o x)
    (inj : Function.Injective (Function.uncurry x)) {r : ℕ}
    (a : Fin r → α) (ha : StrictMono a) {B : Set β} (b c : Selection B r)
    (t : Fin r) (hlt : b.val t < c.val t) (hc : ∀ i, i ≠ t → b.val i = c.val i)
    (D : σ →₀ ℕ) (hbD : diagonal x a b.val ≤ D) (hcD : diagonal x a c.val ≤ D) :
    piece (D - diagonal x a b.val) (generator x a b : MvPolynomial σ K) -
      piece (D - diagonal x a c.val) (generator x a c) ∈ below o (generator x a (B := B)) D := by
  classical
  let p := t.castSucc
  let q := t.succ
  let u : Fin (r + 1) → β := p.insertNth (b.val t) c.val
  let ar : Fin (r + 1) → α := p.insertNth (a t) a
  let A := diagonal x ar u
  have hu : StrictMono u := by
    apply insert_strictMono _ _ _ c.property.1
    · intro i hi
      have hit : i < t := Fin.castSucc_lt_castSucc_iff.mp hi
      rw [← hc i hit.ne]
      exact b.property.1 hit
    · intro i hi
      exact hlt.trans_le (c.property.1.monotone (Fin.castSucc_le_castSucc_iff.mp hi))
  have har : Monotone ar := by
    apply insert_mono _ _ _ ha.monotone
    · intro i hi
      exact ha.monotone (Fin.castSucc_lt_castSucc_iff.mp hi).le
    · intro i hi
      exact ha.monotone (Fin.castSucc_le_castSucc_iff.mp hi)
  have huP : u ∘ p.succAbove = c.val := Fin.insertNth_comp_succAbove _ _ _
  have huQ : u ∘ q.succAbove = b.val := adjacent_insert b.val c.val t hc
  have hup : u p = b.val t := Fin.insertNth_apply_same _ _ _
  have hpq : p ≠ q := by
    intro h
    have := congrArg Fin.val h
    simp [p, q] at this
  have huv (j : Fin (r + 1)) : u j ∈ B := by
    by_cases hj : j = p
    · subst j
      rw [hup]
      exact b.property.2 t
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      change (u ∘ p.succAbove) i ∈ B
      rw [huP]
      exact c.property.2 i
  let sel (j : Fin (r + 1)) : Selection B r :=
    ⟨u ∘ j.succAbove, hu.comp (Fin.strictMono_succAbove j), fun i => huv _⟩
  have hselP : sel p = c := Subtype.ext huP
  have hselQ : sel q = b := Subtype.ext huQ
  have harQ : (q.insertNth (a t) a : Fin (r + 1) → α) = ar := by
    funext j
    by_cases hj : j = q
    · subst j
      rw [Fin.insertNth_apply_same]
      have h : p.succAbove t = q := Fin.succAbove_castSucc_of_le t t le_rfl
      rw [← h]
      exact (Fin.insertNth_apply_succAbove (α := fun _ => α) p (a t) a t).symm
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      rw [Fin.insertNth_apply_succAbove]
      exact (congrFun (adjacent_insert a a t (fun _ _ => rfl)) i).symm
  have huq : u q = c.val t := by
    have h : p.succAbove t = q := Fin.succAbove_castSucc_of_le t t le_rfl
    exact h ▸ congrFun huP t
  have other_row (j : Fin (r + 1)) (hjp : j ≠ p) (hjq : j ≠ q) :
      ar j ≠ a t := by
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjp
    intro h
    have hit : i = t := ha.injective ((congrFun (Fin.insertNth_comp_succAbove p (a t) a) i).symm.trans h)
    subst i
    exact hjq (Fin.succAbove_castSucc_of_le t t le_rfl)
  let F (j : Fin (r + 1)) : MvPolynomial σ K := piece (entry x (a t) (u j)) (generator x a (sel j))
  have hsum : ∑ j, (-1 : K) ^ j.val • F j = 0 := laplace_zero x a t u
  have htopP : entry x (a t) (u p) + diagonal x a c.val = A := by
    simpa only [A, ar, huP] using (diagonal_insert x a u (a t) p).symm
  have htopQ : entry x (a t) (u q) + diagonal x a b.val = A := by
    simpa only [A, harQ, huQ] using (diagonal_insert x a u (a t) q).symm
  let S := (Finset.univ.erase p).erase q
  have hrest : (∑ j ∈ S, (-1 : K) ^ j.val • F j) ∈ below o (generator x a (B := B)) A := by
    apply Submodule.sum_mem
    intro j hj
    have hjq : j ≠ q := (Finset.mem_erase.mp hj).1
    have hjp : j ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    apply Submodule.smul_mem
    apply belongs_cut o (g := generator x a (B := B)) (i := sel j)
    change o.toSyn (entry x (a t) (u j) + o.degree (generator x a (sel j) : MvPolynomial σ K)) < o.toSyn A
    rw [generator_degree o x hx a ha]
    change o.toSyn (entry x (a t) (u j) + diagonal x a (u ∘ j.succAbove)) < o.toSyn A
    rw [← diagonal_insert x a u (a t) j]
    obtain ⟨π, hπ⟩ := insert_permute a (a t) p j
    rw [hπ]
    obtain ⟨hle, heq⟩ := diagonal_rearrange o x hx ar u har hu π
    refine lt_of_le_of_ne hle fun h => other_row j hjp hjq ?_
    have he := congrFun ((heq h).symm.trans hπ.symm) j
    simpa only [Fin.insertNth_apply_same] using he
  have split_sum (f : Fin (r + 1) → MvPolynomial σ K) :
      (∑ j ∈ S, f j) + (f q + f p) = ∑ j, f j := by
    rw [← add_assoc, Finset.sum_erase_add _ _ (by simp [Ne.symm hpq]),
      Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  rw [← split_sum] at hsum
  have hsign : (-1 : K) ^ q.val = -((-1 : K) ^ p.val) := by
    change (-1 : K) ^ (p.val + 1) = _
    simp [pow_succ]
  rw [hsign, neg_smul, add_comm (-((( -1 : K) ^ p.val) • F q)), ← sub_eq_add_neg, ← smul_sub] at hsum
  have hbase : F p - F q ∈ below o (generator x a (B := B)) A := by
    have hh : (-1 : K) ^ p.val • (F p - F q) ∈ below o (generator x a (B := B)) A := by
      have h := eq_neg_of_add_eq_zero_right hsum
      rw [h]
      exact Submodule.neg_mem _ hrest
    have hne : (-1 : K) ^ p.val ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    have hh' := Submodule.smul_mem _ ((-1 : K) ^ p.val)⁻¹ hh
    simpa [smul_smul, inv_mul_cancel₀ hne] using hh'
  have hA : A ≤ D := by
    intro v
    by_cases hv : x (a t) (b.val t) = v
    · subst v
      have hz : diagonal x a c.val (x (a t) (b.val t)) = 0 := by
        rw [diagonal_apply x inj a ha, if_neg]
        rintro ⟨i, hi⟩
        have hpair := inj (a₁ := (a i, c.val i)) (a₂ := (a t, b.val t)) hi
        have hit := ha.injective (congrArg Prod.fst hpair)
        subst i
        exact hlt.ne (congrArg Prod.snd hpair).symm
      rw [← htopP, hup, Finsupp.add_apply, hz, add_zero, entry]
      simpa only [Finsupp.single_eq_same, diagonal_apply x inj a ha, if_pos (show ∃ i, x (a i) (b.val i) = x (a t) (b.val t) from ⟨t, rfl⟩)] using hbD (x (a t) (b.val t))
    · rw [← htopP, hup, Finsupp.add_apply, entry, Finsupp.single_apply, if_neg hv, zero_add]
      exact hcD v
  have hdiff (d e : σ →₀ ℕ) (h : e + d = A) :
      D - A + e = D - d := by
    have hle : d ≤ D := (le_add_left le_rfl : d ≤ e + d).trans (h ▸ hA)
    apply add_right_cancel (b := d)
    rw [add_assoc, h, tsub_add_cancel_of_le hA, tsub_add_cancel_of_le hle]
  have hfinal := translate_below o (D - A) (Submodule.neg_mem _ hbase)
  rw [tsub_add_cancel_of_le hA, neg_sub, mul_sub] at hfinal
  dsimp only [F] at hfinal
  rw [hselP, hselQ] at hfinal
  simp only [piece, ← mul_assoc, monomial_mul, one_mul, hdiff _ _ htopP, hdiff _ _ htopQ] at hfinal
  exact hfinal

end OMA.Mo364189

namespace OMA.Mo364189

open MvPolynomial
open scoped BigOperators

variable {K σ α β : Type} [Field K] [LinearOrder α] [LinearOrder β]
variable (o : MonomialOrder σ) (x : α → β → σ)

lemma diagonal_choice_le (inj : Function.Injective (Function.uncurry x))
    {r : ℕ} (a : Fin r → α) (ha : StrictMono a) (b c d : Fin r → β)
    (h : ∀ i, d i = b i ∨ d i = c i) {D : σ →₀ ℕ}
    (hb : diagonal x a b ≤ D) (hc : diagonal x a c ≤ D) :
    diagonal x a d ≤ D := by
  classical
  intro v
  rw [diagonal_apply x inj a ha]
  split_ifs with hv
  · obtain ⟨i, hi⟩ := hv
    rcases h i with he | he
    · have h := hb v
      rwa [diagonal_apply x inj a ha, if_pos ⟨i, by simpa only [he] using hi⟩] at h
    · have h := hc v
      rwa [diagonal_apply x inj a ha, if_pos ⟨i, by simpa only [he] using hi⟩] at h
  · exact Nat.zero_le _

-- Change one entry at a time toward the smaller column selection.
lemma reduction_of_le (hx : DiagonalOrder o x)
    (inj : Function.Injective (Function.uncurry x)) {r : ℕ}
    (a : Fin r → α) (ha : StrictMono a) {B : Set β} (b c : Selection B r)
    (D : σ →₀ ℕ) (hbD : diagonal x a b.val ≤ D)
    (hcD : diagonal x a c.val ≤ D) (hbc : b.val ≤ c.val) :
    piece (D - diagonal x a b.val) (generator x a b : MvPolynomial σ K) -
      piece (D - diagonal x a c.val) (generator x a c) ∈ below o (generator x a (B := B)) D := by
  classical
  let diff (d : Selection B r) := Finset.univ.filter fun i => b.val i ≠ d.val i
  have main (c : Selection B r) : diagonal x a c.val ≤ D → b.val ≤ c.val →
      piece (D - diagonal x a b.val) (generator x a b : MvPolynomial σ K) -
        piece (D - diagonal x a c.val) (generator x a c) ∈ below o (generator x a (B := B)) D := by
    induction c using (measure (fun c => (diff c).card)).wf.induction with
    | h c ih =>
      intro hcD hbc
      by_cases h : b = c
      · subst c
        simp
      have hd : (diff c).Nonempty := by
        by_contra! h'
        apply h
        apply Subtype.ext
        funext i
        by_contra! hi
        exact Finset.notMem_empty i (h' ▸ (show i ∈ diff c from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      let t := (diff c).min' hd
      have htm : t ∈ diff c := Finset.min'_mem _ _
      have ht : b.val t ≠ c.val t := (Finset.mem_filter.mp htm).2
      have hprev (i : Fin r) (hi : i < t) : b.val i = c.val i := by
        by_contra! hn
        exact hi.not_ge (Finset.min'_le (diff c) i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
      let u := Function.update c.val t (b.val t)
      have hut : u t = b.val t := Function.update_self _ _ _
      have hu (i : Fin r) (hi : i ≠ t) : u i = c.val i := Function.update_of_ne hi _ _
      have hus : StrictMono u := by
        intro i j hij
        by_cases hi : i = t
        · subst i
          rw [hut, hu j hij.ne']
          exact (hbc t).trans_lt (c.property.1 hij)
        by_cases hj : j = t
        · subst j
          rw [hut, hu i hi, ← hprev i hij]
          exact b.property.1 hij
        rw [hu i hi, hu j hj]
        exact c.property.1 hij
      let d : Selection B r := ⟨u, hus, fun i => by
        by_cases hi : i = t
        · subst i
          rw [hut]
          exact b.property.2 _
        · rw [hu i hi]
          exact c.property.2 _⟩
      have hdD : diagonal x a d.val ≤ D := by
        apply diagonal_choice_le x inj a ha b.val c.val d.val _ hbD hcD
        intro i
        by_cases hi : i = t
        · subst i
          exact Or.inl hut
        · exact Or.inr (hu i hi)
      have hbd : b.val ≤ d.val := by
        intro i
        change b.val i ≤ u i
        by_cases hi : i = t
        · subst i
          rw [hut]
        · rw [hu i hi]; exact hbc i
      have hreduce : (diff d).card < (diff c).card := by
        have he : diff d = (diff c).erase t := by
          ext i
          by_cases hi : i = t
          · subst i
            simp [diff, d, hut]
          · simp [diff, d, hu i hi, hi]
        rw [he]
        exact Finset.card_erase_lt_of_mem (Finset.min'_mem _ _)
      have hleft := ih d hreduce hdD hbd
      have hright := adjacent_reduction (K := K) o x hx inj a ha d c t
        (show d.val t < c.val t by change u t < c.val t; rw [hut]; exact lt_of_le_of_ne (hbc t) ht)
        hu D hdD hcD
      simpa only [sub_add_sub_cancel] using Submodule.add_mem _ hleft hright
  exact main c hcD hbc

-- Join two selections through their pointwise minimum.
lemma maximal_minor_reduction (hx : DiagonalOrder o x)
    (inj : Function.Injective (Function.uncurry x)) {r : ℕ}
    (a : Fin r → α) (ha : StrictMono a) (B : Set β) :
    HasReduction o (generator x a (B := B) : Selection B r → MvPolynomial σ K) := by
  intro b c d e he
  rw [generator_degree o x hx a ha, generator_degree o x hx a ha] at he
  let D := d + diagonal x a b.val
  have hbD : diagonal x a b.val ≤ D := le_add_left le_rfl
  have hcD : diagonal x a c.val ≤ D := by
    change diagonal x a c.val ≤ d + diagonal x a b.val
    rw [he]
    exact le_add_left le_rfl
  have hD₁ : D - diagonal x a b.val = d := add_tsub_cancel_right _ _
  have hD₂ : D - diagonal x a c.val = e := by
    change d + _ - _ = _
    rw [he, add_tsub_cancel_right]
  let w : Selection B r := ⟨fun i => min (b.val i) (c.val i), by
    intro i j hij
    exact lt_min ((min_le_left _ _).trans_lt (b.property.1 hij))
      ((min_le_right _ _).trans_lt (c.property.1 hij)), by
    intro i
    change min (b.val i) (c.val i) ∈ B
    rcases min_choice (b.val i) (c.val i) with h | h
    · rw [h]; exact b.property.2 i
    · rw [h]; exact c.property.2 i⟩
  have hwD : diagonal x a w.val ≤ D :=
    diagonal_choice_le x inj a ha b.val c.val w.val (fun _ => min_choice _ _) hbD hcD
  have hl := reduction_of_le (K := K) o x hx inj a ha w b D hwD hbD (fun _ => min_le_left _ _)
  have hr := reduction_of_le (K := K) o x hx inj a ha w c D hwD hcD (fun _ => min_le_right _ _)
  have hsub := Submodule.sub_mem _ hr hl
  have heq : piece d (generator x a b : MvPolynomial σ K) - piece e (generator x a c) =
      (piece (D - diagonal x a w.val) (generator x a w) - piece (D - diagonal x a c.val) (generator x a c)) -
      (piece (D - diagonal x a w.val) (generator x a w) - piece (D - diagonal x a b.val) (generator x a b)) := by
    rw [hD₁, hD₂]
    abel
  rw [generator_degree o x hx a ha, heq]
  exact hsub

end OMA.Mo364189

namespace OMA.Mo364189

open MvPolynomial
open scoped BigOperators

variable {K σ α β : Type} [Field K] [LinearOrder α] [LinearOrder β]

lemma minor_permute_columns (x : α → β → σ) {r : ℕ}
    (a : Fin r → α) (b : Fin r → β) (π : Equiv.Perm (Fin r)) :
    (minor x a (b ∘ π) : MvPolynomial σ K) =
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : MvPolynomial σ K) * minor x a b :=
  Matrix.det_permute' π (Matrix.of fun i j => X (x (a i) (b j)))

lemma minor_transpose (x : α → β → σ) {r : ℕ} (a : Fin r → α) (b : Fin r → β) :
    (minor x a b : MvPolynomial σ K) = minor (fun j i => x i j) b a :=
  (Matrix.det_transpose _).symm

lemma minor_repeated_columns (x : α → β → σ) {r : ℕ}
    (a : Fin r → α) (b : Fin r → β) (hb : ¬ Function.Injective b) :
    (minor x a b : MvPolynomial σ K) = 0 := by
  change ¬ ∀ i j, b i = b j → i = j at hb
  push Not at hb
  obtain ⟨i, j, he, hn⟩ := hb
  exact Matrix.det_zero_of_column_eq (M := Matrix.of fun z l => X (x (a z) (b l))) hn (fun z => by simp [he])

lemma minor_mem_sorted (x : α → β → σ) {r : ℕ}
    (a : Fin r → α) {B : Set β} (b : Fin r → β) (hb : ∀ i, b i ∈ B) :
    (minor x a b : MvPolynomial σ K) ∈ Ideal.span (Set.range (generator x a (B := B))) := by
  classical
  by_cases hi : Function.Injective b
  · let S := Finset.univ.image b
    have hc : S.card = r := by
      rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
    let c := S.orderEmbOfFin hc
    let j : Selection B r := ⟨c, c.strictMono, fun i => by
      have hm := Finset.orderEmbOfFin_mem S hc i
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hm
      exact hl ▸ hb l⟩
    have hcov (i : Fin r) : ∃ l, c l = b i := by
      change b i ∈ Set.range c
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_image_of_mem b (Finset.mem_univ _)
    choose u hu using hcov
    have huinj : Function.Injective u := fun i j he => hi ((hu i).symm.trans (he ▸ hu j))
    let π : Equiv.Perm (Fin r) := Equiv.ofBijective u ⟨huinj, Finite.surjective_of_injective huinj⟩
    have hπ : c ∘ π = b := funext hu
    rw [← hπ, minor_permute_columns]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · rw [minor_repeated_columns x a b hi]
    exact Ideal.zero_mem _

-- Transfer the lexicographic order through the chosen permutation of the columns.
noncomputable def gridOrder {n m : ℕ} (s : Fin m ≃ Fin m) : MonomialOrder (Fin n × Fin m) := by
  let e : (Fin n × Fin m) ≃ Lex (Fin n × Fin m) :=
    (Equiv.prodCongr (Equiv.refl _) s.symm).trans toLex
  let lex : MonomialOrder (Lex (Fin n × Fin m)) := MonomialOrder.lex
  refine {
    syn := lex.syn
    addCommMonoidSyn := lex.addCommMonoidSyn
    linearOrderSyn := lex.linearOrderSyn
    isOrderedAddMonoid_syn := lex.isOrderedAddMonoid_syn
    wellFoundedLT_syn := lex.wellFoundedLT_syn
    toSyn := (Finsupp.domCongr e).trans lex.toSyn
    toSyn_monotone := ?_ }
  intro a b hab
  change lex.toSyn ((Finsupp.domCongr e) a) ≤ lex.toSyn ((Finsupp.domCongr e) b)
  refine lex.toSyn_monotone (show (Finsupp.domCongr e) a ≤ (Finsupp.domCongr e) b from ?_)
  intro j
  simpa only [Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply] using hab (e.symm j)

lemma grid_diagonal {n m : ℕ} (s : Fin m ≃ Fin m) :
    DiagonalOrder (gridOrder (n := n) s) (fun i j => (i, s j)) := by
  classical
  let e : (Fin n × Fin m) ≃ Lex (Fin n × Fin m) :=
    (Equiv.prodCongr (Equiv.refl _) s.symm).trans toLex
  intro i i' j j' hi hj
  change toLex ((Finsupp.domCongr e) (entry (fun i j => (i, s j)) i j' +
      entry (fun i j => (i, s j)) i' j)) <
    toLex ((Finsupp.domCongr e) (entry (fun i j => (i, s j)) i j +
      entry (fun i j => (i, s j)) i' j'))
  have hmap (i : Fin n) (j : Fin m) :
      (Finsupp.domCongr e) (entry (fun i j => (i, s j)) i j) =
        Finsupp.single (toLex (i, j)) 1 := by
    rw [entry, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
    simp [e, Equiv.prodCongr_apply]
  simp only [map_add, hmap]
  let v : Lex (Fin n × Fin m) := toLex (i, j)
  let v₁ : Lex (Fin n × Fin m) := toLex (i, j')
  let v₂ : Lex (Fin n × Fin m) := toLex (i', j)
  let v₃ : Lex (Fin n × Fin m) := toLex (i', j')
  have h₁ : v < v₁ := by
    change toLex (i, j) < toLex (i, j')
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hj⟩)
  have h₂ : v < v₂ := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hi)
  have h₃ : v < v₃ := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hi)
  rw [Finsupp.Lex.lt_iff]
  refine ⟨v, ?_, ?_⟩
  · intro l hl
    change l < v at hl
    change (Finsupp.single v₁ 1 + Finsupp.single v₂ 1 : Lex (Fin n × Fin m) →₀ ℕ) l =
      (Finsupp.single v 1 + Finsupp.single v₃ 1 : Lex (Fin n × Fin m) →₀ ℕ) l
    simp [Finsupp.add_apply, Finsupp.single_apply, ne_of_gt hl,
      ne_of_gt (hl.trans h₁), ne_of_gt (hl.trans h₂), ne_of_gt (hl.trans h₃)]
  · change (Finsupp.single v₁ 1 + Finsupp.single v₂ 1 : Lex (Fin n × Fin m) →₀ ℕ) v <
      (Finsupp.single v 1 + Finsupp.single v₃ 1 : Lex (Fin n × Fin m) →₀ ℕ) v
    simp [Finsupp.add_apply, Finsupp.single_apply, ne_of_gt h₁, ne_of_gt h₂, ne_of_gt h₃]

lemma grid_diagonal_flip {n m : ℕ} (s : Fin m ≃ Fin m) :
    DiagonalOrder (gridOrder (n := n) s) (fun j i => (i, s j)) := by
  intro j j' i i' hj hi
  simpa only [entry, add_comm (Finsupp.single (i', s j) 1) (Finsupp.single (i, s j') 1)] using
    grid_diagonal (n := n) s hi hj

lemma strict_nat_lower {r : ℕ} (b : Fin r → ℕ) (hb : StrictMono b) (p : ℕ)
    (hp : ∀ i, p ≤ b i) (i : Fin r) : p + i.val ≤ b i := by
  have h : ∀ j (hj : j < r), p + j ≤ b ⟨j, hj⟩ := by
    intro j
    induction j with
    | zero => intro hj; simpa using hp ⟨0, hj⟩
    | succ j ih =>
      intro hj
      have hj' : j < r := by omega
      have hlt : b ⟨j, hj'⟩ < b ⟨j + 1, hj⟩ := hb (show (⟨j, hj'⟩ : Fin r) < ⟨j + 1, hj⟩ by
        exact Fin.lt_def.mpr (Nat.lt_succ_self j))
      have hh := ih hj'
      omega
  exact h i.val i.isLt

lemma swap_below {m k : ℕ} (t z j : Fin m) (ht : t.val < k) (hz : z.val < k) :
    ((Equiv.swap t z) j).val < k ↔ j.val < k := by
  by_cases h : j = t
  · subst j
    simp [ht, hz]
  by_cases h' : j = z
  · subst j
    simp [ht, hz]
  rw [Equiv.swap_apply_of_ne_of_ne h h']

end OMA.Mo364189

open OMA.Mo364189 MvPolynomial in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_364189.main := by
  classical
  intro K _ n m k hnm hk hkn
  have hkm := hkn.trans hnm
  have hm : 0 < m := by omega
  letI : NeZero m := ⟨by omega⟩
  -- Put the distinguished column first within the first k columns.
  let t : Fin m := ⟨k - 1, by omega⟩
  let s := Equiv.swap t (0 : Fin m)
  let x (i : Fin n) (j : Fin m) := (i, s j)
  let y (j : Fin m) (i : Fin n) := (i, s j)
  let o := gridOrder (n := n) s
  let a : Fin n → Fin n := id
  let b : Fin k → Fin m := Fin.castLE hkm
  let B : Set (Fin m) := {j | j ≠ 0}
  let g : Selection B n → MvPolynomial (Fin n × Fin m) K := generator x a
  let h : Selection (Set.univ : Set (Fin n)) k → MvPolynomial (Fin n × Fin m) K := generator y b
  have ha : StrictMono a := fun _ _ hab => hab
  have hb : StrictMono b := Fin.strictMono_castLE _
  have hx : DiagonalOrder o x := grid_diagonal s
  have hy : DiagonalOrder o y := grid_diagonal_flip s
  have sx : Function.Injective (Function.uncurry x) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hh
    change (i, s j) = (i', s j') at hh
    have hi : i = i' := congrArg (fun q : Fin n × Fin m => q.1) hh
    have hj : s j = s j' := congrArg (fun q : Fin n × Fin m => q.2) hh
    exact Prod.ext hi (s.injective hj)
  have sy : Function.Injective (Function.uncurry y) := by
    rintro ⟨j, i⟩ ⟨j', i'⟩ hh
    change (i, s j) = (i', s j') at hh
    have hi : i = i' := congrArg (fun q : Fin n × Fin m => q.1) hh
    have hj : s j = s j' := congrArg (fun q : Fin n × Fin m => q.2) hh
    exact Prod.ext (s.injective hj) hi
  have st : s 0 = t := Equiv.swap_apply_right _ _
  have hscol (j : Fin m) : (j.val + 1 ≠ k) ↔ s.symm j ≠ 0 := by
    have ht : j.val + 1 = k ↔ j = t := by
      constructor
      · intro hh
        apply Fin.ext
        change j.val = k - 1
        omega
      · rintro rfl
        change k - 1 + 1 = k
        omega
    rw [ne_eq, ht]
    constructor
    · intro h he
      apply h
      rw [← s.apply_symm_apply j, he, st]
    · intro h he
      apply h
      rw [he, ← st, s.symm_apply_apply]
  have sbound (j : Fin m) : (s j).val < k ↔ j.val < k :=
    swap_below t 0 j (by change k - 1 < k; omega) (by change 0 < k; omega)
  let I₁ : Ideal (MvPolynomial (Fin n × Fin m) K) := Ideal.span
    {p | ∃ c : Fin n → Fin m, (∀ j, (c j : ℕ) + 1 ≠ k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin n => X (i, c j))}
  let I₂ : Ideal (MvPolynomial (Fin n × Fin m) K) := Ideal.span
    {p | ∃ (r : Fin k → Fin n) (c : Fin k → Fin m), (∀ j, (c j : ℕ) < k) ∧
        p = Matrix.det (Matrix.of fun i j : Fin k => X (r i, c j))}
  change I₁ ⊓ I₂ = I₁ * I₂
  have e₁ : I₁ = Ideal.span (Set.range g) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨c, hc, rfl⟩
      have hh := minor_mem_sorted (K := K) x a (B := B) (s.symm ∘ c)
        (fun i => (hscol (c i)).mp (hc i))
      simpa [minor, x, a, g] using hh
    · apply Ideal.span_le.mpr
      rintro _ ⟨c, rfl⟩
      apply Ideal.subset_span
      refine ⟨s ∘ c.val, fun i => (hscol _).mpr ?_, rfl⟩
      change s.symm (s (c.val i)) ≠ 0
      rw [s.symm_apply_apply]
      exact c.property.2 i
  have e₂ : I₂ = Ideal.span (Set.range h) := by
    apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨r, c, hc, rfl⟩
      let c' := s.symm ∘ c
      have he : (Matrix.of fun i j : Fin k => X (r i, c j)).det =
          (minor x r c' : MvPolynomial (Fin n × Fin m) K) := by
        simp [minor, x, c']
      rw [he]
      by_cases hinj : Function.Injective c'
      · let d (i : Fin k) : Fin k := ⟨(c' i).val,
          (sbound (c' i)).mp (by simpa [c'] using hc i)⟩
        have hd : Function.Injective d := by
          intro i j hh
          exact hinj (Fin.ext (congrArg (fun q : Fin k => q.val) hh))
        let π : Equiv.Perm (Fin k) := Equiv.ofBijective d ⟨hd, Finite.surjective_of_injective hd⟩
        have hπ : c' = b ∘ π := by funext i; apply Fin.ext; rfl
        rw [hπ, minor_permute_columns, minor_transpose]
        apply Ideal.mul_mem_left
        exact minor_mem_sorted y b (B := Set.univ) r (fun _ => Set.mem_univ _)
      · rw [minor_repeated_columns x r c' hinj]
        exact Ideal.zero_mem _
    · apply Ideal.span_le.mpr
      rintro _ ⟨r, rfl⟩
      change (minor y b r.val : MvPolynomial (Fin n × Fin m) K) ∈ I₂
      rw [minor_transpose]
      exact Ideal.subset_span ⟨r.val, s ∘ b, fun i => (sbound (b i)).mpr i.isLt, rfl⟩
  rw [e₁, e₂]
  apply intersection_of_disjoint o g h
    (generator_monic o x hx a ha) (generator_monic o y hy b hb)
    (maximal_minor_reduction o x hx sx a ha B)
    (maximal_minor_reduction o y hy sy b hb Set.univ)
  -- A diagonal cell on the left has row index below its column index.
  -- On the right the row index is at least the column index.
  intro c r v
  change o.degree (generator x a c : MvPolynomial (Fin n × Fin m) K) v = 0 ∨
    o.degree (generator y b r : MvPolynomial (Fin n × Fin m) K) v = 0
  rw [generator_degree o x hx a ha, generator_degree o y hy b hb,
    diagonal_apply x sx a ha, diagonal_apply y sy b hb]
  by_cases hc : ∃ i, x (a i) (c.val i) = v
  · obtain ⟨i, hi⟩ := hc
    right
    apply if_neg
    rintro ⟨j, hj⟩
    have hpair := hi.trans hj.symm
    have hrow : i = r.val j := congrArg Prod.fst hpair
    have hcol : c.val i = b j := s.injective (congrArg Prod.snd hpair)
    have hlow₁ (l : Fin n) : 1 ≤ (c.val l).val := by
      have hh : c.val l ≠ 0 := c.property.2 l
      by_contra! hlt
      apply hh
      apply Fin.ext
      rw [Fin.val_zero]
      omega
    have L := strict_nat_lower (fun l => (c.val l).val)
      (fun _ _ hlt => Fin.lt_def.mp (c.property.1 hlt)) 1 hlow₁ i
    have R := strict_nat_lower (fun l => (r.val l).val)
      (fun _ _ hlt => Fin.lt_def.mp (r.property.1 hlt)) 0 (fun _ => Nat.zero_le _) j
    have hhrow : i.val = (r.val j).val := congrArg Fin.val hrow
    have hhcol : (c.val i).val = j.val := congrArg Fin.val hcol
    omega
  · exact Or.inl (if_neg hc)
