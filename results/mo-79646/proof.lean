import OMAStatements.S_mo_79646

open Set
open scoped BigOperators
open OMA.S_mo_79646

namespace OMA.Mo79646

lemma orderPolytope_closed (ι : Type) [PartialOrder ι] : IsClosed (polytope ι) := by
  rw [show polytope ι =
      (⋂ i : ι, (fun x : ι → ℝ => x i) ⁻¹' Icc 0 1) ∩
        (⋂ i : ι, ⋂ j : ι, {x : ι → ℝ | i ≤ j → x i ≤ x j}) by
      ext x
      simp [polytope]]
  refine (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter ?_
  refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
  by_cases hij : i ≤ j
  · simpa only [hij, true_implies] using
      isClosed_le (continuous_apply i : Continuous fun x : ι → ℝ => x i)
        (continuous_apply j)
  · simp [hij]

def strictPolytope (ι : Type) [PartialOrder ι] : Set (ι → ℝ) :=
  {x | (∀ i, x i ∈ Ioo 0 1) ∧ ∀ i j, i < j → x i < x j}

lemma strictPolytope_open (ι : Type) [Fintype ι] [PartialOrder ι] :
    IsOpen (strictPolytope ι) := by
  rw [show strictPolytope ι =
      (⋂ i : ι, (fun x : ι → ℝ => x i) ⁻¹' Ioo 0 1) ∩
        (⋂ i : ι, ⋂ j : ι, {x : ι → ℝ | i < j → x i < x j}) by
      ext x
      simp [strictPolytope]]
  refine (isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)).inter ?_
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simpa only [hij, true_implies] using
      isOpen_lt (continuous_apply i : Continuous fun x : ι → ℝ => x i)
        (continuous_apply j)
  · simp [hij]

lemma strictPolytope_subset (ι : Type) [PartialOrder ι] :
    strictPolytope ι ⊆ polytope ι := by
  intro x hx
  refine ⟨fun i => ⟨(hx.1 i).1.le, (hx.1 i).2.le⟩, ?_⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · exact (hx.2 i j hij).le

lemma frontier_equalities {ι : Type} [Fintype ι] [PartialOrder ι] {x : ι → ℝ}
    (hx : x ∈ frontier (polytope ι)) :
    (∃ i, x i = 0 ∨ x i = 1) ∨ ∃ i j, i < j ∧ x i = x j := by
  have hxpoly := (orderPolytope_closed ι).frontier_subset hx
  by_contra h
  have hxstrict : x ∈ strictPolytope ι := by
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · exact lt_of_le_of_ne (hxpoly.1 i).1 fun he => h (Or.inl ⟨i, Or.inl he.symm⟩)
    · exact lt_of_le_of_ne (hxpoly.1 i).2 fun he => h (Or.inl ⟨i, Or.inr he⟩)
    · intro i j hij
      exact lt_of_le_of_ne (hxpoly.2 i j hij.le) fun he => h (Or.inr ⟨i, j, hij, he⟩)
  exact hx.2 (interior_maximal (strictPolytope_subset ι) (strictPolytope_open ι) hxstrict)

lemma ncard_of_coordinate {ι : Type} [Fintype ι] {d k : ℕ}
    (hd : Fintype.card ι = d + 1) (i : ι) (s : Set (ι → Fin k))
    (h : ∀ a ∈ s, ∀ b ∈ s, (∀ j, j ≠ i → a j = b j) → a i = b i) :
    s.ncard ≤ k ^ d := by
  classical
  have hcard : Fintype.card {j : ι // j ≠ i} = d := by
    rw [Fintype.card_subtype_compl (fun j => j = i), hd, Fintype.card_subtype_eq]
    <;> omega
  calc
    _ ≤ (univ : Set ({j : ι // j ≠ i} → Fin k)).ncard := by
      refine Set.ncard_le_ncard_of_injOn (fun a j => a j.val) (fun _ _ => mem_univ _) ?_
      intro a ha b hb hab
      have hother (j : ι) (hj : j ≠ i) : a j = b j := congrFun hab ⟨j, hj⟩
      funext j
      by_cases hj : j = i
      · subst j
        exact h a ha b hb hother
      · exact hother j hj
    _ = _ := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, hcard]

lemma ncard_iUnion_uniform {α β : Type} [Fintype α] [Fintype β]
    (s : β → Set α) (m : ℕ) (h : ∀ i, (s i).ncard ≤ m) :
    (⋃ i, s i).ncard ≤ Fintype.card β * m := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  have hfin : (Set.toFinite (⋃ i, s i)).toFinset =
      Finset.univ.biUnion (fun i => (Set.toFinite (s i)).toFinset) := by
    ext x
    simp
  rw [hfin]
  calc
    _ ≤ ∑ i : β, (Set.toFinite (s i)).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _i : β, m := Finset.sum_le_sum fun i _ =>
      by
        rw [← Set.ncard_eq_toFinset_card (s i) (Set.toFinite (s i))]
        exact h i
    _ = _ := Finset.sum_const_nat fun _ _ => rfl

lemma boundary_cells {ι : Type} [Fintype ι] [PartialOrder ι] {d k : ℕ}
    (hd : Fintype.card ι = d + 1) (hk : 0 < k) :
    ({a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty}).ncard
      ≤ (2 * (d + 1) + 3 * (d + 1) ^ 2) * k ^ d := by
  classical
  let sides (p : ι × Bool) : Set (ι → Fin k) :=
    {a | (a p.1 : ℕ) = if p.2 then k - 1 else 0}
  let diagonals (p : ι × ι × Fin 3) : Set (ι → Fin k) :=
    {a | p.1 ≠ p.2.1 ∧ (a p.1 : ℕ) + (p.2.2 : ℕ) = (a p.2.1 : ℕ) + 1}
  have hside (p : ι × Bool) : (sides p).ncard ≤ k ^ d := by
    apply ncard_of_coordinate hd p.1
    intro a ha b hb _
    apply Fin.val_inj.mp
    exact ha.trans hb.symm
  have hdiag (p : ι × ι × Fin 3) : (diagonals p).ncard ≤ k ^ d := by
    apply ncard_of_coordinate hd p.1
    intro a ha b hb hother
    have he := congrArg Fin.val (hother p.2.1 (Ne.symm ha.1))
    have ha' := ha.2
    have hb' := hb.2
    apply Fin.val_inj.mp
    omega
  have hcover :
      {a : ι → Fin k | (cell a ∩ frontier (polytope ι)).Nonempty} ⊆
        (⋃ p, sides p) ∪ (⋃ p, diagonals p) := by
    rintro a ⟨x, hcell, hfront⟩
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    have hlo (i : ι) : ((a i : ℕ) : ℝ) ≤ x i * k := (div_le_iff₀ hkR).mp (hcell i).1
    have hhi (i : ι) : x i * k ≤ ((a i : ℕ) : ℝ) + 1 := (le_div_iff₀ hkR).mp (hcell i).2
    rcases frontier_equalities hfront with ⟨i, hi | hi⟩ | ⟨i, j, hij, he⟩
    · left
      apply mem_iUnion.mpr
      refine ⟨(i, false), ?_⟩
      have hlow := hlo i
      rw [hi, zero_mul] at hlow
      have hlow' : (a i : ℕ) ≤ 0 := by exact_mod_cast hlow
      change (a i : ℕ) = 0
      omega
    · left
      apply mem_iUnion.mpr
      refine ⟨(i, true), ?_⟩
      have hhigh := hhi i
      rw [hi, one_mul] at hhigh
      have hhigh' : k ≤ (a i : ℕ) + 1 := by exact_mod_cast hhigh
      have hlt := (a i).isLt
      change (a i : ℕ) = k - 1
      omega
    · right
      have hab : (a i : ℕ) ≤ (a j : ℕ) + 1 := by
        have hlow := hlo i
        rw [he] at hlow
        exact_mod_cast hlow.trans (hhi j)
      have hba : (a j : ℕ) ≤ (a i : ℕ) + 1 := by
        have hhigh := hhi i
        rw [he] at hhigh
        exact_mod_cast (hlo j).trans hhigh
      let z : Fin 3 := ⟨(a j : ℕ) + 1 - (a i : ℕ), by omega⟩
      refine mem_iUnion.mpr ⟨(i, j, z), hij.ne, ?_⟩
      change (a i : ℕ) + ((a j : ℕ) + 1 - (a i : ℕ)) = (a j : ℕ) + 1
      omega
  calc
    _ ≤ ((⋃ p, sides p) ∪ (⋃ p, diagonals p)).ncard := Set.ncard_mono hcover
    _ ≤ (⋃ p, sides p).ncard + (⋃ p, diagonals p).ncard := Set.ncard_union_le _ _
    _ ≤ Fintype.card (ι × Bool) * k ^ d + Fintype.card (ι × ι × Fin 3) * k ^ d :=
      Nat.add_le_add (ncard_iUnion_uniform _ _ hside) (ncard_iUnion_uniform _ _ hdiag)
    _ = _ := by
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, hd]
      ring

lemma contained_cells {ι : Type} [Fintype ι] [PartialOrder ι] {d k : ℕ}
    (hd : Fintype.card ι = d + 1) (hk : 0 < k) :
    (k / (d + 1)) ^ (d + 1) ≤ ({a : ι → Fin k | cell a ⊆ polytope ι}).ncard := by
  classical
  let pred (i : ι) := Finset.univ.filter (fun j : ι => j < i)
  have hrank_lt (i : ι) : (pred i).card < d + 1 := by
    rw [← hd, ← Finset.card_univ]
    apply Finset.card_lt_card
    exact (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨i, Finset.mem_univ _, by simp [pred]⟩
  have hrank_mono {i j : ι} (hij : i < j) : (pred i).card < (pred j).card := by
    apply Finset.card_lt_card
    have hs : pred i ⊆ pred j := by
      intro q hq
      simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq.trans hij
    exact (Finset.ssubset_iff_of_subset hs).mpr ⟨i, by simp [pred, hij], by simp [pred]⟩
  let m := k / (d + 1)
  have hblock (f : ι → Fin m) (i : ι) :
      (pred i).card * m + (f i : ℕ) + 1 ≤ ((pred i).card + 1) * m := by
    rw [Nat.add_mul, Nat.one_mul]
    have hf := (f i).isLt
    omega
  let encode (f : ι → Fin m) (i : ι) : Fin k :=
    ⟨(pred i).card * m + (f i : ℕ), by
      have hbd := (hblock f i).trans ((Nat.mul_le_mul_right m (hrank_lt i)).trans
        (Nat.mul_div_le k (d + 1)))
      omega⟩
  have hencode : Function.Injective encode := by
    intro f g hfg
    funext i
    have he := congrArg Fin.val (congrFun hfg i)
    change (pred i).card * m + (f i : ℕ) = (pred i).card * m + (g i : ℕ) at he
    exact Fin.val_inj.mp (Nat.add_left_cancel he)
  have hinside (f : ι → Fin m) : cell (encode f) ⊆ polytope ι := by
    intro x hx
    have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · exact (by positivity : 0 ≤ ((encode f i : ℕ) : ℝ) / (k : ℝ)).trans (hx i).1
    · refine (hx i).2.trans ((div_le_iff₀ hkR).mpr ?_)
      have hlt := (encode f i).isLt
      rw [one_mul]
      exact_mod_cast (show (encode f i : ℕ) + 1 ≤ k by omega)
    · intro i j hij
      rcases hij.eq_or_lt with rfl | hij
      · exact le_rfl
      · refine (hx i).2.trans ((div_le_div_iff_of_pos_right hkR).mpr ?_ |>.trans (hx j).1)
        have hnat : (encode f i : ℕ) + 1 ≤ (encode f j : ℕ) := by
          change (pred i).card * m + (f i : ℕ) + 1 ≤ (pred j).card * m + (f j : ℕ)
          exact (hblock f i).trans ((Nat.mul_le_mul_right m (hrank_mono hij)).trans
            (Nat.le_add_right _ _))
        exact_mod_cast hnat
  calc
    _ = (range encode).ncard := by
      rw [Set.ncard_range_of_injective hencode, Nat.card_eq_fintype_card, Fintype.card_fun,
        Fintype.card_fin, hd]
    _ ≤ _ := Set.ncard_mono (by rintro _ ⟨f, rfl⟩; exact hinside f)

end OMA.Mo79646

theorem OMA.solution : type_of% @OMA.S_mo_79646.main := by
  intro ι _ _ d k hd hk
  exact ⟨OMA.Mo79646.boundary_cells hd hk, OMA.Mo79646.contained_cells hd hk⟩
