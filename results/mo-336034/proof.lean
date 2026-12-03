-- sprint: S93
-- model: gpt-6.2-sol
import OMAStatements.S_mo_336034

/- Source https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c
Combined the three cube-lemma modules under one namespace for the factory checker.

Copyright (c) 2026 harfe

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated documentation files (the “Software”), to deal in the Software without restriction, including without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.

-/

namespace S93Brouwer
section


/-
The Cubical Sperner's Lemma.
We mostly follow Kuhn 1960 “Some Combinatorial Lemmas in Topology”
-/

structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)

namespace SpernerCube

/-- The vertices of the cube: functions from coordinates to grid positions.

This is `abbrev` (i.e. reducible) rather than `def` on purpose.  `G` is used purely as a
type synonym, and instance search only unfolds reducible definitions: with a plain `def`,
even the type of an application `v i` for `v : SC.G` cannot be computed during instance
resolution, so `DecidableEq SC.G` and `DecidablePred fun i => v1 i ≠ v2 i` both fail and
silently fall back to `Classical.propDecidable`. -/
abbrev G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)

end SpernerCube

variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}


def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1

def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}

def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J

def is_boundary_face I := ∃! J, @is_face SC n1 I J

def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I

/-! ### Decidability

The predicates above are `def`s, so instance search does not unfold them, and every one of
them quantifies only over finite types.  Rather than let `Classical.propDecidable` supply
the instances (which is what an unscoped `open Classical` used to do, silently), the genuine
decision procedures are given here; this is what keeps `Finset.card {J | is_face SC I J}`
and friends computable. -/

instance decidableRangeSubset {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (I : α → γ) (J : β → γ) : Decidable (Set.range I ⊆ Set.range J) :=
  decidable_of_iff (∀ a, ∃ b, J b = I a) (by simp [Set.range_subset_iff, Set.mem_range])

instance decidableSimplex (m : ℕ) (I : Fin (m+1) → SC.G) : Decidable (simplex SC m I) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableCompleteSimplex (m : ℕ) (I : Fin (m+1) → SC.G) :
    Decidable (complete_simplex SC m I) :=
  have : Decidable (Set.range (fun (i : Fin (m+1)) ↦ SC.RL (I i)) = {j : ℕ | j ≤ m}) :=
    decidable_of_iff ((∀ i, SC.RL (I i) ≤ m) ∧ ∀ c ≤ m, ∃ i, SC.RL (I i) = c) (by
      simp only [Set.ext_iff, Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun h c ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ h.1 i, fun hc ↦ h.2 c hc⟩,
        fun h ↦ ⟨fun i ↦ (h _).1 ⟨i, rfl⟩, fun c hc ↦ (h c).2 hc⟩⟩)
  inferInstanceAs (Decidable (_ ∧ _))

instance decidableIsFace (I : Fin (n1+1) → SC.G) (J : Fin (SC.n+1) → SC.G) :
    Decidable (@is_face SC n1 I J) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ Set.range I ⊆ Set.range J))

instance decidableIsBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@is_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (∃ J, @is_face SC n1 I J ∧ ∀ J', @is_face SC n1 I J' → J' = J))

instance decidableCompleteBoundaryFace (I : Fin (n1+1) → SC.G) :
    Decidable (@complete_boundary_face SC n1 I) :=
  inferInstanceAs (Decidable (_ ∧ _))

def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0

def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p

def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q

def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q


lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}


section simplex_properties


lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}

lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}

lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}

lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}

end simplex_properties


lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}


section simplex_child


def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }

def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)

lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}

lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}

lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}

lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}


lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}

lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}

lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}

lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}

lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}

lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply Classical.axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}

end simplex_child


section cases_ABCD

lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := Classical.axiomOfChoice h1
  use J
  apply And.intro
  {
    funext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}

lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}

lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}

lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}

lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}


def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}

lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}

lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}

def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩

lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}

lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}



lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}

lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}

lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}

lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}

lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}

lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  funext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}


lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}


lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}


lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}

lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}


lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}

lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}

lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}



lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}


lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}

lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}

lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}

end cases_ABCD

-- used in other file
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}

-- used in other file
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)


-- used in other file
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}

end

section


section completeness

lemma complete_simplex_iff {SC} m I (hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c : ℕ, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}


lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}


lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}


lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}


lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}


lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}

end completeness



section handshake

variable {A B : Type*}
variable [Fintype A] [Fintype B]

lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}

lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c] [DecidablePred d]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}

lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c1] [DecidablePred c2] [DecidablePred d1]
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}

end handshake



lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  -- the predicates are given explicitly so that the decidability instances of
  -- `handshake_1` can be resolved before unification determines them
  apply handshake_1 (is_face SC) (complete_boundary_face SC) (complete_simplex SC n1)
    (simplex SC n1) (complete_simplex SC SC.n) (simplex SC SC.n)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}


section induction_step

variable (SC : SpernerCube)
variable {n1 : ℕ}


def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)

lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}

lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}

lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC (hn1 := hn1) v1]
  rw [← child_map_applied SC (hn1 := hn1) v2]
  rw [h1]
}

lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}

/-- The cube of one lower dimension obtained by fixing the last coordinate.

Reducible on purpose: `(child_cube SC).n` is definitionally `n1`, but instance search and
unification only unfold reducible definitions, so without this the index `n1` and the
projection `(child_cube SC).n` behave as two different naturals and every statement about
the child cube needs a type ascription to stay well typed. -/
abbrev child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }


end induction_step


lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    funext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}

theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              show j.1 < k
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      funext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := Classical.axiomOfChoice h6
          use I
          funext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}

theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}

end

section


/-
shows the fixed-point theorem for the unit cube
by applying the cubical sperner's lemma
-/


variable {n : ℕ}

def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }

-- genuinely noncomputable: the comparisons are on real numbers (`Real.decidableEq`)
noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n

lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}

lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}

lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}

-- genuinely noncomputable: division of real numbers
noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩

-- genuinely noncomputable: depends on `rl_point`
noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }

lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}

lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}


theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := Classical.axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := Classical.axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}

/-- The cubical fixed-point theorem stated with mathlib's `Function.IsFixedPt` vocabulary. -/
theorem fixed_point_unit_cube_isFixedPt (f : C(@unit_cube n, @unit_cube n)) :
    ∃ x, Function.IsFixedPt f x := by
  simpa [Function.IsFixedPt] using fixed_point_unit_cube f

end
end S93Brouwer
-- Finite tree observations from S65 SecondPass.lean.
-- Finite-stage enumeration from Lane B job b5fb629c8c0b4c15931c3ee53d4c0243.

open OMA.S_mo_336034

lemma mo336034_cylinder_closed (n : ℕ) (s : List Bool) :
    IsClosed {p : ℕ → Bool | initialSegment p n = s} := by
  by_cases hs : s.length = n
  · have hset : {p : ℕ → Bool | initialSegment p n = s} =
        ⋂ i : Fin n, {p : ℕ → Bool | p i.val = s[i.val]'(by omega)} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hp i
        subst s
        simp [initialSegment]
      · intro hp
        apply List.ext_getElem
        · simpa [initialSegment] using hs.symm
        · intro i hi hj
          simpa [initialSegment] using hp ⟨i, by omega⟩
    rw [hset]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply i.val) continuous_const
  · convert isClosed_empty (X := ℕ → Bool) using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
    intro hp
    apply hs
    simp [← hp, initialSegment]

lemma mo336034_cylinder_open (n : ℕ) (s : List Bool) :
    IsOpen {p : ℕ → Bool | initialSegment p n = s} := by
  have hc : {p : ℕ → Bool | initialSegment p n = s}ᶜ =
      ⋃ t : {t : List Bool // t.length = n ∧ t ≠ s},
        {p : ℕ → Bool | initialSegment p n = t.val} := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    constructor
    · intro hp
      exact ⟨initialSegment p n, ⟨by simp [initialSegment], hp⟩, rfl⟩
    · rintro ⟨t, ⟨_, ht⟩, rfl⟩
      exact ht
  have hf : Finite {t : List Bool // t.length = n ∧ t ≠ s} := by
    apply Finite.of_injective
      (fun t (i : Fin n) => t.val[i.val]'(by have := t.property.1; omega))
    intro a b hab
    apply Subtype.ext
    apply List.ext_getElem (a.property.1.trans b.property.1.symm)
    intro i hi hj
    exact congrFun hab ⟨i, by have := a.property.1; omega⟩
  apply isClosed_compl_iff.mp
  rw [hc]
  exact isClosed_iUnion_of_finite fun t => mo336034_cylinder_closed n t.val

lemma mo336034_segment_prefix (p : ℕ → Bool) {n m : ℕ} (hnm : n ≤ m) :
    initialSegment p n <+: initialSegment p m := by
  apply List.prefix_iff_eq_take.mpr
  apply List.ext_getElem
  · simp [initialSegment, Nat.min_eq_left hnm]
  · intro i hi hj
    simp [initialSegment]

lemma mo336034_comp_total {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (fun n => Part.some (f n)))
    (hg : Nat.RecursiveIn O (fun n => Part.some (g n))) :
    Nat.RecursiveIn O (fun n => Part.some (f (g n))) := by
  exact (hf.comp hg).of_eq fun _ => Part.bind_some _ _

lemma mo336034_pair_total {O : Set (ℕ →. ℕ)} {f g : ℕ → ℕ}
    (hf : Nat.RecursiveIn O (fun n => Part.some (f n)))
    (hg : Nat.RecursiveIn O (fun n => Part.some (g n))) :
    Nat.RecursiveIn O (fun n => Part.some (Nat.pair (f n) (g n))) := by
  apply (hf.pair hg).of_eq
  intro n
  change (Nat.pair <$> (pure (f n) : Part ℕ) <*> (pure (g n) : Part ℕ)) = _
  simp only [map_pure, pure_seq]
  rfl


namespace S65Isolation
open Set
open OMA.S_mo_336034

def extend (w : List Bool) (n : ℕ) : Bool := w[n]?.getD false

theorem initial_extend (w : List Bool) : initialSegment (extend w) w.length = w := by
  apply List.ext_getElem
  · simp [initialSegment]
  · intro j hj hw
    simp [initialSegment, extend]

theorem initial_take (p : ℕ → Bool) {m k : ℕ} (h : k ≤ m) :
    (initialSegment p m).take k = initialSegment p k := by
  simpa [initialSegment] using (List.prefix_iff_eq_take.mp (mo336034_segment_prefix p h)).symm

def bound : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.pair 1 (bound m) + 1

theorem bound_prim : Primrec bound := by
  have hu := Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.const 1) Primrec.id)
  have hstep : Primrec₂ (fun (_ : ℕ) (b : ℕ) => Nat.pair 1 b + 1) :=
    (hu.comp Primrec.snd).to₂
  apply (Primrec.nat_rec₁ 0 hstep).of_eq
  intro m
  induction m with
  | zero => rfl
  | succ m ih => change Nat.pair 1 _ + 1 = _; rw [ih, bound]

theorem encode_le_bound (w : List Bool) : Encodable.encode w ≤ bound w.length := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [Encodable.encode_list_cons]
    have ha : Encodable.encode a ≤ 1 := by cases a <;> decide
    have hmono₁ : StrictMono (fun c => Nat.pair c (Encodable.encode w)) :=
      fun _ _ h => Nat.pair_lt_pair_left _ h
    have hmono₂ : StrictMono (Nat.pair 1) := fun _ _ h => Nat.pair_lt_pair_right _ h
    exact Nat.succ_le_succ ((hmono₁.monotone ha).trans (hmono₂.monotone ih))

def word (j : ℕ) : List Bool := (Encodable.decode j).getD []

theorem word_prim : Primrec word :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

def index (a : ℕ) : ℕ := (Nat.unpair a).1
def depth (a : ℕ) : ℕ := (Nat.unpair (Nat.unpair a).2).1
def bit (a : ℕ) : ℕ := (Nat.unpair (Nat.unpair a).2).2

theorem index_prim : Primrec index := Primrec.fst.comp Primrec.unpair
theorem depth_prim : Primrec depth :=
  index_prim.comp (Primrec.snd.comp Primrec.unpair)
theorem bit_prim : Primrec bit :=
  (Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)

noncomputable def query (A : Set (List Bool)) (j : ℕ) : ℕ := by
  classical
  exact match Encodable.decode j with
  | none => 0
  | some w => if w ∈ A then 1 else 0

theorem query_spec (A : Set (List Bool)) (j : ℕ) :
    treeOracle A j = Part.some (query A j) := rfl

open scoped Classical in
theorem query_encoded {A : Set (List Bool)} (w : List Bool) :
    query A (Encodable.encode w) = if w ∈ A then 1 else 0 := by
  classical
  simp [query, Encodable.encodek]

theorem prim_rec_total {O : Set (ℕ →. ℕ)} {f : ℕ → ℕ} (h : Primrec f) :
    Nat.RecursiveIn O (fun n => Part.some (f n)) :=
  (Primrec.nat_iff.mp h).recursiveIn

theorem initial_length (p : ℕ → Bool) (m : ℕ) : (initialSegment p m).length = m := by
  simp [initialSegment]

theorem extend_initial (p : ℕ → Bool) {n m : ℕ} (hnm : n < m) :
    extend (initialSegment p m) n = p n := by
  simp [extend, initialSegment, hnm]

end S65Isolation

namespace S65Observation

open OMA.S_mo_336034 S65Isolation Set

/-- A convergent finite-prefix computation on all branches has a uniform depth,
including enough depth to discard the dead ends of the representing tree. -/
theorem uniform_depth {A : Set (List Bool)} (hA : IsTree A)
    (observe : List Bool → Option ℕ) (k : ℕ)
    (h : ∀ p ∈ branches A, ∃ d, observe (initialSegment p d) = some k) :
    ∃ d : ℕ, ∀ w ∈ A, w.length = d → ∃ j ≤ d, observe (w.take j) = some k := by
  classical
  let U (d : ℕ) : Set (ℕ → Bool) :=
    {p | initialSegment p d ∉ A ∨ observe (initialSegment p d) = some k}
  have hopen (d : ℕ) : IsOpen (U d) := by
    have hu : U d = ⋃ w : {w : List Bool // w ∉ A ∨ observe w = some k},
      {p | initialSegment p d = w.val} := by
      ext p
      simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
      exact ⟨fun hp => ⟨initialSegment p d, hp, rfl⟩,
        fun ⟨w, hw, hp⟩ => hp ▸ hw⟩
    rw [hu]
    exact isOpen_iUnion fun w => mo336034_cylinder_open d w.val
  have hc : (univ : Set (ℕ → Bool)) ⊆ ⋃ d, U d := by
    intro p _
    apply mem_iUnion.mpr
    by_cases hp : p ∈ branches A
    · obtain ⟨d,hd⟩ := h p hp
      exact ⟨d, Or.inr hd⟩
    · change ¬ ∀ d, initialSegment p d ∈ A at hp
      push Not at hp
      obtain ⟨d,hd⟩ := hp
      exact ⟨d, Or.inl hd⟩
  obtain ⟨D,hD⟩ := isCompact_univ.elim_finite_subcover U hopen hc
  refine ⟨D.sup id, fun w hw hlen => ?_⟩
  let p := extend w
  have he : initialSegment p (D.sup id) = w := hlen ▸ initial_extend w
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hD (mem_univ p))
  obtain ⟨hjD,hjU⟩ := mem_iUnion.mp hj
  have hjle : j ≤ D.sup id := Finset.le_sup (f := id) hjD
  rcases hjU with hbad | hgood
  · have hm : initialSegment p (D.sup id) ∈ A := he ▸ hw
    exact (hbad (hA _ _ hm (mo336034_segment_prefix p hjle))).elim
  · refine ⟨j,hjle,?_⟩
    have ht := initial_take p hjle
    rw [he] at ht
    simpa only [ht] using hgood

def seen (observe : ℕ → List Bool → Option ℕ) (a j : ℕ) : Prop :=
  ∃ m < depth a + 1, observe (index a) ((word j).take m) = some (bit a)

theorem seen_prim (observe : ℕ → List Bool → Option ℕ) (hobs : Primrec₂ observe) :
    PrimrecRel (seen observe) := by
  let R (m q : ℕ) : Prop :=
    observe (index (Nat.unpair q).1) ((word (Nat.unpair q).2).take m) =
      some (bit (Nat.unpair q).1)
  have hfst : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.2).1) :=
    index_prim.comp Primrec.snd
  have hsnd : Primrec (fun p : ℕ × ℕ => (Nat.unpair p.2).2) :=
    (Primrec.snd.comp Primrec.unpair).comp Primrec.snd
  have hr : PrimrecRel R := by
    exact Primrec.eq.comp
      (hobs.comp (index_prim.comp hfst) (Primrec.list_take.comp Primrec.fst (word_prim.comp hsnd)))
      (Primrec.option_some.comp (bit_prim.comp hfst))
  have hs := hr.exists_lt.comp (Primrec.succ.comp (depth_prim.comp Primrec.fst)) Primrec₂.natPair
  exact hs.of_eq (by intro a; simp [R, seen])

noncomputable def reject (observe : ℕ → List Bool → Option ℕ) (a j : ℕ) : ℕ := by
  classical
  exact if (word j).length = depth a ∧ ¬ seen observe a j then 1 else 0

theorem reject_prim (observe : ℕ → List Bool → Option ℕ) (hobs : Primrec₂ observe) :
    Primrec₂ (reject observe) := by
  classical
  exact Primrec.ite
    ((Primrec.eq.comp (Primrec.list_length.comp (word_prim.comp Primrec.snd))
      (depth_prim.comp Primrec.fst)).and (seen_prim observe hobs).not)
    (Primrec.const 1) (Primrec.const 0)

noncomputable def failures (A : Set (List Bool)) (observe : ℕ → List Bool → Option ℕ)
    (a m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, query A j * reject observe a j

theorem failures_rec (A : Set (List Bool)) (observe : ℕ → List Bool → Option ℕ)
    (hobs : Primrec₂ observe) :
    Nat.RecursiveIn {treeOracle A} (fun z =>
      Part.some (failures A observe (Nat.unpair z).1 (Nat.unpair z).2)) := by
  let O : Set (ℕ →. ℕ) := {treeOracle A}
  have hA : Nat.RecursiveIn O (fun j => Part.some (query A j)) :=
    (Nat.RecursiveIn.oracle _ (Set.mem_singleton _)).of_eq (query_spec A)
  have hguard : Nat.RecursiveIn O (fun z => Part.some (reject observe (Nat.unpair z).1 (Nat.unpair z).2)) :=
    prim_rec_total (Primrec₂.unpaired.mpr (reject_prim observe hobs))
  have hmul : Nat.RecursiveIn O (fun z => Part.some ((Nat.unpair z).1 * (Nat.unpair z).2)) :=
    prim_rec_total (Primrec₂.unpaired.mpr Primrec.nat_mul)
  have hadd : Nat.RecursiveIn O (fun z => Part.some ((Nat.unpair z).1 + (Nat.unpair z).2)) :=
    prim_rec_total (Primrec₂.unpaired.mpr Primrec.nat_add)
  let L : ℕ → ℕ := fun z => (Nat.unpair z).1
  let R : ℕ → ℕ := fun z => (Nat.unpair z).2
  have hL : Nat.RecursiveIn O (fun j => Part.some (L j)) := Nat.RecursiveIn.left
  have hR : Nat.RecursiveIn O (fun j => Part.some (R j)) := Nat.RecursiveIn.right
  have hx := mo336034_comp_total hL hR
  have hy := mo336034_comp_total hR hR
  have hg := mo336034_comp_total hguard (mo336034_pair_total hL hx)
  have hq := mo336034_comp_total hA hx
  have hm := mo336034_comp_total hmul (mo336034_pair_total hq hg)
  have ht := mo336034_comp_total hadd (mo336034_pair_total hy hm)
  have h0 : Nat.RecursiveIn O (fun _ => Part.some 0) := Nat.RecursiveIn.zero
  apply (h0.prec ht).of_eq
  intro z
  obtain ⟨a, k, rfl⟩ : ∃ a k, z = Nat.pair a k :=
    ⟨L z, R z, (Nat.pair_unpair z).symm⟩
  simp only [Nat.unpair_pair]
  induction k with
  | zero => simp [failures]
  | succ k ih =>
    change (_ >>= _) = _
    rw [ih]
    simp [failures, Finset.sum_range_succ, L, R]

noncomputable def run (A : Set (List Bool)) (observe : ℕ → List Bool → Option ℕ) (a : ℕ) : ℕ :=
  failures A observe a (bound (depth a) + 1)

theorem run_rec (A : Set (List Bool)) (observe : ℕ → List Bool → Option ℕ)
    (hobs : Primrec₂ observe) : Nat.RecursiveIn {treeOracle A} (fun a => Part.some (run A observe a)) := by
  let O : Set (ℕ →. ℕ) := {treeOracle A}
  have hB : Nat.RecursiveIn O (fun a => Part.some (bound (depth a)+1)) :=
    prim_rec_total (Primrec.succ.comp (bound_prim.comp depth_prim))
  have hpair := mo336034_pair_total (prim_rec_total (O := O) Primrec.id) hB
  have hrun := mo336034_comp_total (failures_rec A observe hobs) hpair
  simpa only [Nat.unpair_pair, id_eq, run] using hrun

theorem run_accept {A : Set (List Bool)} {observe : ℕ → List Bool → Option ℕ}
    {n d k : ℕ}
    (h : ∀ w ∈ A, w.length = d → ∃ j ≤ d, observe n (w.take j) = some k) :
    run A observe (Nat.pair n (Nat.pair d k)) = 0 := by
  classical
  unfold run failures
  apply Finset.sum_eq_zero
  intro j hj
  cases hd : Encodable.decode (α := List Bool) j with
  | none => simp [query, hd]
  | some w =>
    by_cases hw : w ∈ A
    · have hnot : ¬ (w.length = d ∧ ¬ ∃ m ≤ d, observe n (w.take m) = some k) := by
        rintro ⟨hl, hm⟩
        exact hm (h w hw hl)
      have hr : reject observe (Nat.pair n (Nat.pair d k)) j = 0 := by
        simp only [reject, seen, word, hd, Option.getD_some, depth, index, bit,
          Nat.unpair_pair, Nat.lt_succ_iff, if_neg hnot]
      rw [hr, mul_zero]
    · simp [query, hd, hw]

theorem run_sound {A : Set (List Bool)} {observe : ℕ → List Bool → Option ℕ}
    {p : ℕ → Bool} (hp : p ∈ branches A) {n d k : ℕ} (h : run A observe (Nat.pair n (Nat.pair d k)) = 0) :
    ∃ j ≤ d, observe n (initialSegment p j) = some k := by
  classical
  let w := initialSegment p d
  have hw : w ∈ A := hp d
  have hl : w.length = d := initial_length _ _
  have hmem : Encodable.encode w ∈ Finset.range (bound d + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hl ▸ encode_le_bound w))
  unfold run failures at h
  simp only [depth, Nat.unpair_pair] at h
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h _ hmem
  rw [query_encoded, if_pos hw, one_mul] at hh
  have hn := hh
  simp only [reject, seen, word, Encodable.encodek, Option.getD_some, hl, index, depth,
    bit, Nat.unpair_pair, Nat.lt_succ_iff, true_and, ite_eq_right_iff] at hn
  by_contra hb
  have hnone : ¬ ∃ j ≤ d, observe n (w.take j) = some k := by
    rintro ⟨j,hj,hobs⟩
    apply hb
    exact ⟨j,hj,(initial_take p hj).symm ▸ hobs⟩
  simp [reject, seen, word, Encodable.encodek, hl, index, depth, bit, hnone] at hh

end S65Observation

def mo336034_word (a : ℕ) : List Bool :=
  (Encodable.decode a).getD []

def mo336034_prefixTest (a k : ℕ) : ℕ :=
  if mo336034_word (Nat.unpair k).1 =
      (mo336034_word a).take (mo336034_word (Nat.unpair k).1).length then 1 else 0

def mo336034_badSum (p : ℕ → Bool) (a n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (p k).toNat * mo336034_prefixTest a k

lemma mo336034_word_prim : Primrec mo336034_word := by
  exact Primrec.option_getD.comp Primrec.decode (Primrec.const [])

lemma mo336034_prefixTest_prim : Primrec₂ mo336034_prefixTest := by
  let v : ℕ × ℕ → List Bool := fun x => mo336034_word (Nat.unpair x.2).1
  let w : ℕ × ℕ → List Bool := fun x => mo336034_word x.1
  have hv : Primrec v :=
    mo336034_word_prim.comp ((Primrec.nat_iff.mpr Nat.Primrec.left).comp Primrec.snd)
  have hw : Primrec w := mo336034_word_prim.comp Primrec.fst
  exact Primrec.ite (Primrec.eq.comp hv
    (Primrec.list_take.comp (Primrec.list_length.comp hv) hw))
    (Primrec.const 1) (Primrec.const 0)

lemma mo336034_sum_rec (p : ℕ → Bool) :
    Nat.RecursiveIn ({pathOracle p} : Set (ℕ →. ℕ)) (fun z => Part.some
      (mo336034_badSum p (Nat.unpair z).1 (Nat.unpair z).2)) := by
  let O := ({pathOracle p} : Set (ℕ →. ℕ))
  have hf : Nat.RecursiveIn O (fun _ => Part.some 0) := Nat.RecursiveIn.zero
  have hl : Nat.RecursiveIn O (fun n => Part.some (Nat.unpair n).1) := Nat.RecursiveIn.left
  have hr : Nat.RecursiveIn O (fun n => Part.some (Nat.unpair n).2) := Nat.RecursiveIn.right
  have hq : Nat.RecursiveIn O (pathOracle p) := Nat.RecursiveIn.oracle _ rfl
  have ht : Nat.RecursiveIn O (fun n => Part.some
      (mo336034_prefixTest (Nat.unpair n).1 (Nat.unpair n).2)) :=
    (Primrec.nat_iff.mp (Primrec₂.unpaired.mpr mo336034_prefixTest_prim)).recursiveIn
  have hm : Nat.RecursiveIn O (fun n => Part.some ((Nat.unpair n).1 * (Nat.unpair n).2)) :=
    (Primrec.nat_iff.mp (Primrec₂.unpaired.mpr Primrec.nat_mul)).recursiveIn
  have ha : Nat.RecursiveIn O (fun n => Part.some ((Nat.unpair n).1 + (Nat.unpair n).2)) :=
    (Primrec.nat_iff.mp (Primrec₂.unpaired.mpr Primrec.nat_add)).recursiveIn
  have hk := mo336034_comp_total hl hr
  have hi := mo336034_comp_total hr hr
  have hpr := mo336034_comp_total ht (mo336034_pair_total hl hk)
  have hp := mo336034_comp_total hq hk
  have hmul := mo336034_comp_total hm (mo336034_pair_total hp hpr)
  simp only [Nat.unpair_pair] at hpr hmul
  have hstep := mo336034_comp_total ha (mo336034_pair_total hi hmul)
  simp only [Nat.unpair_pair] at hstep
  apply (hf.prec hstep).of_eq
  intro z
  obtain ⟨a, n, rfl⟩ : ∃ a n, z = Nat.pair a n :=
    ⟨(Nat.unpair z).1, (Nat.unpair z).2, (Nat.pair_unpair z).symm⟩
  simp only [Nat.unpair_pair]
  induction n with
  | zero => simp [mo336034_badSum]
  | succ n ih =>
    change (_ >>= _) = _
    rw [ih]
    change (Part.some _).bind _ = _
    rw [Part.bind_some]
    simp [mo336034_badSum, Finset.sum_range_succ]

def mo336034_enumTree (p : ℕ → Bool) : Set (List Bool) :=
  {s | mo336034_badSum p (Encodable.encode s) s.length = 0}

lemma mo336034_eval_zero (p : ℕ → Bool) (s : List Bool) :
    s ∈ mo336034_enumTree p ↔
      ∀ k < s.length, p k = true → ¬ mo336034_word (Nat.unpair k).1 <+: s := by
  have hw : mo336034_word (Encodable.encode s) = s := by
    simp [mo336034_word, Encodable.encodek]
  simp only [mo336034_enumTree, Set.mem_ofPred_eq, mo336034_badSum,
    Finset.sum_eq_zero_iff, Finset.mem_range, mo336034_prefixTest, hw,
    List.prefix_iff_eq_take]
  constructor
  · intro h k hk hp he
    have hz := h k hk
    rw [hp, if_pos he] at hz
    contradiction
  · intro h k hk
    by_cases hp : p k = true
    · rw [if_neg (h k hk hp)]
      simp
    · have hfalse : p k = false := Bool.eq_false_iff.mpr hp
      simp [hfalse]

lemma mo336034_enumTree_isTree (p : ℕ → Bool) : IsTree (mo336034_enumTree p) := by
  intro s t hs hts
  rw [mo336034_eval_zero] at hs ⊢
  intro k hk hp hprefix
  exact hs k (lt_of_lt_of_le hk hts.length_le) hp (hprefix.trans hts)

lemma mo336034_enumTree_branches (p : ℕ → Bool) :
    branches (mo336034_enumTree p) =
      {q | ∀ k, p k = true →
        initialSegment q (mo336034_word (Nat.unpair k).1).length ≠
          mo336034_word (Nat.unpair k).1} := by
  ext q
  simp only [branches, Set.mem_ofPred_eq, mo336034_eval_zero]
  constructor
  · intro h k hp he
    have hn : (mo336034_word (Nat.unpair k).1).length ≤
        max (k+1) (mo336034_word (Nat.unpair k).1).length := le_max_right _ _
    have hk : k < (initialSegment q (max (k+1)
        (mo336034_word (Nat.unpair k).1).length)).length := by
      simp only [initialSegment, List.length_ofFn]
      exact (lt_of_lt_of_le (Nat.lt_succ_self k)
        (le_max_left (k+1) (mo336034_word (Nat.unpair k).1).length))
    have hpfx := List.prefix_iff_eq_take.mp (mo336034_segment_prefix q hn)
    simp only [initialSegment, List.length_ofFn] at hpfx
    exact h _ k hk hp (List.prefix_iff_eq_take.mpr (he.symm.trans hpfx))
  · intro h n k hk hp hpre
    apply h k hp
    apply List.ext_getElem
    · simp [initialSegment]
    · intro i hi hj
      simpa [initialSegment] using (hpre.getElem hj).symm

lemma mo336034_enumTree_reducible (p : ℕ → Bool) :
    TuringReducible (treeOracle (mo336034_enumTree p)) (pathOracle p) := by
  let O := ({pathOracle p} : Set (ℕ →. ℕ))
  have hlen : Primrec (fun n => (mo336034_word n).length) :=
    Primrec.list_length.comp mo336034_word_prim
  have hcode : Primrec (fun n => Encodable.encode (mo336034_word n)) :=
    Primrec.encode.comp mo336034_word_prim
  have hpair := mo336034_pair_total (Primrec.nat_iff.mp hcode).recursiveIn
    (Primrec.nat_iff.mp hlen).recursiveIn (O := O)
  have hsum := mo336034_comp_total (mo336034_sum_rec p) hpair
  simp only [Nat.unpair_pair] at hsum
  have hd : Primrec (fun n : ℕ =>
      Option.casesOn (motive := fun _ => ℕ) (Encodable.decode (α := List Bool) n) 0 (fun _ => 1)) :=
    Primrec.option_casesOn Primrec.decode (Primrec.const 0)
      (show Primrec₂ (fun (_ : ℕ) (_ : List Bool) => (1 : ℕ)) from Primrec.const 1)
  have hz : Primrec (fun n : ℕ => if n = 0 then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0)
  have hm : Nat.RecursiveIn O (fun n => Part.some ((Nat.unpair n).1 * (Nat.unpair n).2)) :=
    (Primrec.nat_iff.mp (Primrec₂.unpaired.mpr Primrec.nat_mul)).recursiveIn
  have h := mo336034_comp_total hm (mo336034_pair_total
    (Primrec.nat_iff.mp hd).recursiveIn
    (mo336034_comp_total (Primrec.nat_iff.mp hz).recursiveIn hsum))
  simp only [Nat.unpair_pair] at h
  apply h.of_eq
  intro n
  classical
  cases hs : Encodable.decode (α := List Bool) n with
  | none => simp [treeOracle, hs]
  | some s =>
    by_cases hz : mo336034_badSum p (Encodable.encode s) s.length = 0 <;>
      simp [treeOracle, mo336034_enumTree, mo336034_word, hs, hz]


namespace S93Fiber

open Set OMA.S_mo_336034 S65Isolation S65Observation

/-- A compact name is a sequence of answers to interval comparisons.
The two answers have overlapping validity intervals. -/
structure Probes where
  axis : ℕ → ℕ
  lo : ℕ → ℚ
  hi : ℕ → ℚ
  lo_nonneg : ∀ n, 0 ≤ lo n
  overlap : ∀ n, lo n < hi n
  separates : ∀ (i : ℕ) (a b : ℝ), 0 ≤ a → a < b →
    ∃ n, axis n = i ∧ a < (lo n : ℝ) ∧ (hi n : ℝ) < b

variable (R : Probes)

def valid (α : ℕ → ℝ) (n : ℕ) (b : Bool) : Prop :=
  if b then (R.lo n : ℝ) ≤ α (R.axis n) else α (R.axis n) ≤ (R.hi n : ℝ)

def names (α : ℕ → ℝ) : Set (ℕ → Bool) :=
  {p | ∀ n, valid R α n (p n)}

theorem names_nonempty (α : ℕ → ℝ) : (names R α).Nonempty := by
  classical
  refine ⟨fun n => decide ((R.lo n : ℝ) ≤ α (R.axis n)), ?_⟩
  intro n
  by_cases h : (R.lo n : ℝ) ≤ α (R.axis n)
  · simp [valid, h]
  · have hh : (R.lo n : ℝ) < (R.hi n : ℝ) := by exact_mod_cast R.overlap n
    simpa [valid, h] using (lt_trans (lt_of_not_ge h) hh).le

theorem names_closed (α : ℕ → ℝ) : IsClosed (names R α) := by
  have he : names R α = ⋂ n : ℕ, (fun p : ℕ → Bool => p n) ⁻¹' {b | valid R α n b} := by
    ext p
    simp [names]
  rw [he]
  exact isClosed_iInter fun n => (isClosed_discrete _).preimage (continuous_apply n)

def cert (n : ℕ) (b : Bool) (m : ℕ) : Prop :=
  R.axis m = R.axis n ∧
    if b then R.lo n ≤ R.lo m else R.hi m ≤ R.hi n

/-- A single stronger comparison of the same coordinate certifies an answer. -/
theorem valid_of_cert {α : ℕ → ℝ} {n m : ℕ} {b : Bool}
    (h : cert R n b m) (hm : valid R α m b) : valid R α n b := by
  rcases h with ⟨he, h⟩
  cases b
  · have hh : (R.hi m : ℝ) ≤ (R.hi n : ℝ) := by exact_mod_cast h
    simp [valid] at hm ⊢
    rw [← he]
    exact hm.trans hh
  · have hh : (R.lo n : ℝ) ≤ (R.lo m : ℝ) := by exact_mod_cast h
    simp [valid] at hm ⊢
    rw [← he]
    exact hh.trans hm

theorem common_cert {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) (n : ℕ) :
    ∃ b m, cert R n b m ∧ ∀ p ∈ names R α, p m = b := by
  by_cases h : α (R.axis n) < (R.hi n : ℝ)
  · obtain ⟨m, hm, hlo, hhi⟩ := R.separates _ _ _ (hα _) h
    refine ⟨false, m, ⟨hm, ?_⟩, ?_⟩
    · exact_mod_cast hhi.le
    · intro p hp
      have hpv := hp m
      cases hpm : p m <;> simp
      simp [valid, hpm, hm] at hpv
      exact (not_le_of_gt hlo hpv).elim
  · have hh : (R.lo n : ℝ) < (R.hi n : ℝ) := by exact_mod_cast R.overlap n
    have hlt : (R.lo n : ℝ) < α (R.axis n) := hh.trans_le (le_of_not_gt h)
    have hnonneg : (0 : ℝ) ≤ (R.lo n : ℝ) := by exact_mod_cast R.lo_nonneg n
    obtain ⟨m, hm, hlo, hhi⟩ := R.separates _ _ _ hnonneg hlt
    refine ⟨true, m, ⟨hm, ?_⟩, ?_⟩
    · exact_mod_cast hlo.le
    · intro p hp
      have hpv := hp m
      cases hpm : p m <;> simp
      simp [valid, hpm, hm] at hpv
      exact (not_le_of_gt hhi hpv).elim


theorem relative_choice_from_observations {A : Set (List Bool)} (hA : IsTree A)
    (hne : (branches A).Nonempty)
    {observe : ℕ → List Bool → Option ℕ} (hobs : Primrec₂ observe)
    (good : ℕ → ℕ → Prop)
    (htotal : ∀ n, ∃ k, ∀ p ∈ branches A,
      ∃ d, observe n (initialSegment p d) = some k)
    (hcorrect : ∀ p ∈ branches A, ∀ n d k,
      observe n (initialSegment p d) = some k → good n k) :
    ∃ f : ℕ → ℕ, (∀ n, good n (f n)) ∧
      TuringReducible (fun n => Part.some (f n)) (treeOracle A) := by
  let seek (n : ℕ) : Part ℕ :=
    Nat.rfind fun k => Part.some (decide (run A observe (Nat.pair n k) = 0))
  have hseek : Nat.RecursiveIn {treeOracle A} seek := by
    apply ((run_rec A observe hobs).rfind).of_eq
    intro n
    unfold seek
    congr 1
  have hdom (n : ℕ) : (seek n).Dom := by
    obtain ⟨k, hk⟩ := htotal n
    obtain ⟨d, hd⟩ := uniform_depth hA (observe n) k
      (fun p hp => hk p hp)
    have hsuccess := run_accept hd
    exact Nat.rfind_dom.mpr
      ⟨Nat.pair d k, by simp [hsuccess], fun {_} _ => by simp⟩
  let f (n : ℕ) := (Nat.unpair ((seek n).get (hdom n))).2
  have hright : Nat.RecursiveIn {treeOracle A}
      (fun k => Part.some (Nat.unpair k).2) := Nat.RecursiveIn.right
  refine ⟨f, ?_, (RecursiveIn.iff_nat (f := fun n => Part.some (f n))).mpr
    ((hright.comp hseek).of_eq_tot fun n => ?_)⟩
  · intro n
    let k := (seek n).get (hdom n)
    have hk : k ∈ seek n := ⟨hdom n, rfl⟩
    have hz : run A observe (Nat.pair n k) = 0 := by
      simpa using Nat.rfind_spec hk
    have he : Nat.pair (Nat.unpair k).1 (Nat.unpair k).2 = k := Nat.pair_unpair _
    obtain ⟨p,hp⟩ := hne
    obtain ⟨j,_,hj⟩ := run_sound hp (he.symm ▸ hz)
    exact hcorrect p hp n j _ hj
  · apply Part.mem_bind (a := (seek n).get (hdom n)) ⟨hdom n, rfl⟩
    simp [f]

noncomputable def observe (n : ℕ) (s : List Bool) : Option ℕ := by
  classical
  let m := s.length - 1
  let b := s.getD m false
  exact if 0 < s.length ∧ cert R n b m then some (b.toNat) else none

theorem observe_prim
    (hc : PrimrecPred (fun z : ℕ × Bool × ℕ => cert R z.1 z.2.1 z.2.2)) :
    Primrec₂ (observe R) := by
  classical
  let m (z : ℕ × List Bool) := z.2.length - 1
  let b (z : ℕ × List Bool) := z.2.getD (m z) false
  have hl : Primrec fun z : ℕ × List Bool => z.2.length :=
    Primrec.list_length.comp Primrec.snd
  have hm : Primrec m := Primrec.nat_sub.comp hl (Primrec.const 1)
  have hb : Primrec b := (Primrec.list_getD false).comp Primrec.snd hm
  have ht := hc.comp (Primrec.pair Primrec.fst (Primrec.pair hb hm))
  exact Primrec.ite ((Primrec.nat_lt.comp (Primrec.const 0) hl).and ht)
    (Primrec.option_some.comp ((Primrec.dom_finite Bool.toNat).comp hb)) (Primrec.const none)

open Classical in
theorem observe_segment (p : ℕ → Bool) (n m : ℕ) :
    observe R n (initialSegment p (m+1)) =
      (if cert R n (p m) m then some ((p m).toNat) else none) := by
  classical
  have hb : (initialSegment p (m+1)).getD m false = p m := by
    change extend (initialSegment p (m+1)) m = p m
    exact extend_initial p (Nat.lt_succ_self _)
  unfold observe
  simp only [initial_length, Nat.add_sub_cancel, Nat.zero_lt_succ, true_and, hb]

theorem name_from_tree
    (hc : PrimrecPred (fun z : ℕ × Bool × ℕ => cert R z.1 z.2.1 z.2.2))
    {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i)
    {A : Set (List Bool)} (hA : IsTree A) (he : branches A = names R α) :
    ∃ p ∈ names R α, TuringReducible (pathOracle p) (treeOracle A) := by
  let good (n k : ℕ) := ∃ b : Bool, k = b.toNat ∧ valid R α n b
  have total (n : ℕ) : ∃ k, ∀ p ∈ branches A, ∃ d, observe R n (initialSegment p d) = some k := by
    obtain ⟨b, m, hm, hall⟩ := common_cert R hα n
    refine ⟨b.toNat, fun p hp => ⟨m+1, ?_⟩⟩
    rw [observe_segment, hall p (he ▸ hp), if_pos hm]
  have sound (p : ℕ → Bool) (hp : p ∈ branches A) (n d k : ℕ)
      (hs : observe R n (initialSegment p d) = some k) : good n k := by
    have hp' : p ∈ names R α := he ▸ hp
    cases d with
    | zero => simp [observe, initial_length] at hs
    | succ m =>
      classical
      rw [observe_segment] at hs
      split at hs
      · exact ⟨p m, (Option.some.inj hs).symm, valid_of_cert R ‹_› (hp' m)⟩
      · simp at hs
  obtain ⟨f, hf, hr⟩ := relative_choice_from_observations hA
    (he.symm ▸ names_nonempty R α) (observe_prim R hc) good total sound
  let p (n : ℕ) := decide (f n = 1)
  have hbool (n : ℕ) (b : Bool) (h : f n = b.toNat) : p n = b := by
    cases b <;> simp [p, h]
  have hpn : p ∈ names R α := by
    intro n
    obtain ⟨b, hb, hv⟩ := hf n
    rw [hbool n b hb]
    exact hv
  refine ⟨p, hpn, ?_⟩
  have hr' := (RecursiveIn.iff_nat (f := fun n => Part.some (f n))).mp hr
  apply (RecursiveIn.iff_nat (f := pathOracle p)).mpr
  have htest : Primrec (fun n : ℕ => if n = 1 then 1 else 0) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const 1) (Primrec.const 0)
  apply (mo336034_comp_total (prim_rec_total htest) hr').of_eq
  intro n
  by_cases hn : f n = 1 <;> simp [pathOracle, p, hn]

end S93Fiber

namespace S93Fiber

open Set OMA.S_mo_336034 S65Isolation S65Observation

variable (R : Probes)

def refutes (n : ℕ) (b : Bool) (m : ℕ) : Prop :=
  R.axis m = R.axis n ∧
    if b then R.hi n < R.lo m else R.hi m < R.lo n

theorem invalid_of_refutes {α : ℕ → ℝ} {n m : ℕ} {b : Bool}
    (h : refutes R n b m) (hm : valid R α m b) : ¬ valid R α n (!b) := by
  rcases h with ⟨he, h⟩
  cases b
  · have hh : (R.hi m : ℝ) < (R.lo n : ℝ) := by exact_mod_cast h
    simp [valid] at hm ⊢
    rw [← he]
    exact hm.trans_lt hh
  · have hh : (R.hi n : ℝ) < (R.lo m : ℝ) := by exact_mod_cast h
    simp [valid] at hm ⊢
    rw [← he]
    exact hh.trans_le hm

theorem refutation_of_invalid {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i)
    {n : ℕ} {b : Bool} (h : ¬ valid R α n b) :
    ∃ m, refutes R n (!b) m ∧ ∀ p ∈ names R α, p m = !b := by
  cases b
  · simp [valid] at h
    have hlo : (0 : ℝ) ≤ (R.lo n : ℝ) := by exact_mod_cast R.lo_nonneg n
    have hle : (R.lo n : ℝ) ≤ (R.hi n : ℝ) := by exact_mod_cast (R.overlap n).le
    obtain ⟨m, hm, hl, hh⟩ := R.separates _ _ _ (hlo.trans hle) h
    refine ⟨m, ⟨hm, ?_⟩, ?_⟩
    · exact_mod_cast hl
    · intro p hp
      have hpv := hp m
      cases hpm : p m <;> simp
      simp [valid, hpm, hm] at hpv
      exact (not_le_of_gt hh hpv).elim
  · simp [valid] at h
    obtain ⟨m, hm, hl, hh⟩ := R.separates _ _ _ (hα _) h
    refine ⟨m, ⟨hm, ?_⟩, ?_⟩
    · exact_mod_cast hh
    · intro p hp
      have hpv := hp m
      cases hpm : p m <;> simp
      simp [valid, hpm, hm] at hpv
      exact (not_le_of_gt hl hpv).elim

def refutationIndex (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).2).2

def cutIndex (k : ℕ) : ℕ := (Nat.unpair (Nat.unpair k).2).1

def marked (z : ℕ × ℕ) : Prop :=
  let b := decide (z.2 = 1)
  (mo336034_word (Nat.unpair z.1).1)[cutIndex z.1]? = some (!b) ∧
    refutes R (cutIndex z.1) b (refutationIndex z.1)

theorem marked_prim
    (hr : PrimrecPred (fun z : ℕ × Bool × ℕ => refutes R z.1 z.2.1 z.2.2)) :
    PrimrecPred (marked R) := by
  classical
  have hw : Primrec (fun z : ℕ × ℕ => mo336034_word (Nat.unpair z.1).1) :=
    mo336034_word_prim.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
  have hi : Primrec (fun z : ℕ × ℕ => cutIndex z.1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  have hm : Primrec (fun z : ℕ × ℕ => refutationIndex z.1) :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  have ht : PrimrecPred (fun z : ℕ × ℕ => z.2 = 1) :=
    Primrec.eq.comp Primrec.snd (Primrec.const 1)
  have hc : Primrec (fun z : ℕ × ℕ => decide (z.2 = 1)) := ht.decide
  have hnot : Primrec (fun z : ℕ × ℕ => !decide (z.2 = 1)) :=
    (Primrec.dom_finite Bool.not).comp hc
  exact (Primrec.eq.comp (Primrec.list_getElem?.comp hw hi) (Primrec.option_some.comp hnot)).and
    (hr.comp (Primrec.pair hi (Primrec.pair hc hm)))

noncomputable def nameMarks (p : ℕ → Bool) (k : ℕ) : Bool := by
  classical
  exact decide (marked R (k, (p (refutationIndex k)).toNat))

theorem nameMarks_spec (p : ℕ → Bool) (k : ℕ) :
    nameMarks R p k = true ↔
      (mo336034_word (Nat.unpair k).1)[cutIndex k]? = some (!(p (refutationIndex k))) ∧
      refutes R (cutIndex k) (p (refutationIndex k)) (refutationIndex k) := by
  classical
  unfold nameMarks marked
  cases p (refutationIndex k) <;> simp

theorem nameMarks_reducible (p : ℕ → Bool)
    (hr : PrimrecPred (fun z : ℕ × Bool × ℕ => refutes R z.1 z.2.1 z.2.2)) :
    TuringReducible (pathOracle (nameMarks R p)) (pathOracle p) := by
  classical
  let O : Set (ℕ →. ℕ) := {pathOracle p}
  have hm : Primrec refutationIndex :=
    Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hq : Nat.RecursiveIn O (pathOracle p) := Nat.RecursiveIn.oracle _ rfl
  have he : Primrec (fun k : ℕ => if marked R (Nat.unpair k) then 1 else 0) :=
    Primrec.ite ((marked_prim R hr).comp Primrec.unpair) (Primrec.const 1) (Primrec.const 0)
  apply (RecursiveIn.iff_nat (f := pathOracle (nameMarks R p))).mpr
  apply (mo336034_comp_total (prim_rec_total he)
    (mo336034_pair_total (prim_rec_total Primrec.id)
      (mo336034_comp_total hq (prim_rec_total hm)))).of_eq
  intro k
  by_cases hk : marked R (k, (p (refutationIndex k)).toNat) <;> simp [pathOracle, nameMarks, hk]

private theorem getElem?_initialSegment (q : ℕ → Bool) {i m : ℕ} (h : i < m) :
    (initialSegment q m)[i]? = some (q i) := by
  have hb : i < (initialSegment q m).length := by simpa only [initial_length] using h
  have he := extend_initial q h
  rw [extend, List.getElem?_eq_getElem hb, Option.getD_some] at he
  rw [List.getElem?_eq_getElem hb, he]

theorem nameMarks_branches {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i)
    {p : ℕ → Bool} (hp : p ∈ names R α) :
    branches (mo336034_enumTree (nameMarks R p)) = names R α := by
  classical
  rw [mo336034_enumTree_branches]
  ext q
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h n
    by_contra hn
    obtain ⟨m, hm, hpm⟩ := refutation_of_invalid R hα hn
    let s := initialSegment q (n+1)
    let k := Nat.pair (Encodable.encode s) (Nat.pair n m)
    have hs : mo336034_word (Nat.unpair k).1 = s := by
      simp [k, mo336034_word, Encodable.encodek]
    have hi : cutIndex k = n := by simp [cutIndex, k]
    have hj : refutationIndex k = m := by simp [refutationIndex, k]
    have hbit : s[n]? = some (q n) := getElem?_initialSegment q (Nat.lt_succ_self _)
    have hv : nameMarks R p k = true := by
      rw [nameMarks_spec, hs, hi, hj, hpm p hp, hbit, Bool.not_not]
      exact ⟨rfl, hm⟩
    apply h k hv
    simp [hs, s, initial_length]
  · intro h k hk he
    have hk' := (nameMarks_spec R p k).mp hk
    have hv := invalid_of_refutes R hk'.2 (hp (refutationIndex k))
    have hb : (mo336034_word (Nat.unpair k).1)[cutIndex k]? = some (q (cutIndex k)) := by
      have hlen : cutIndex k < (mo336034_word (Nat.unpair k).1).length :=
        (List.getElem?_eq_some_iff.mp hk'.1).choose
      exact (congrArg (fun t : List Bool => t[cutIndex k]?) he).symm.trans
        (getElem?_initialSegment q hlen)
    have hq : q (cutIndex k) = !(p (refutationIndex k)) :=
      Option.some.inj (hb.symm.trans hk'.1)
    exact hv (hq ▸ h (cutIndex k))

theorem names_prepointable (hr : PrimrecPred (fun z : ℕ × Bool × ℕ => refutes R z.1 z.2.1 z.2.2))
    {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) : PrePointable (names R α) := by
  intro p hp
  refine ⟨mo336034_enumTree (nameMarks R p), mo336034_enumTree_isTree _, ?_,
    nameMarks_branches R hα hp⟩
  exact (mo336034_enumTree_reducible _).trans (nameMarks_reducible R p hr)

theorem solution_of_names_without_least
    (hc : PrimrecPred (fun z : ℕ × Bool × ℕ => cert R z.1 z.2.1 z.2.2))
    (hr : PrimrecPred (fun z : ℕ × Bool × ℕ => refutes R z.1 z.2.1 z.2.2))
    {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hn : ¬ ∃ p ∈ names R α, ∀ q ∈ names R α,
        TuringReducible (pathOracle p) (pathOracle q)) :
    type_of% @OMA.S_mo_336034.main := by
  refine ⟨names R α, names_closed R α, names_prepointable R hr hα, ?_⟩
  rintro ⟨A, ⟨hA, ht⟩, he⟩
  obtain ⟨p, hp, hpA⟩ := name_from_tree R hc hα hA he.symm
  exact hn ⟨p, hp, fun q hq => hpA.trans (ht q (he ▸ hq))⟩

end S93Fiber

namespace S93Fiber

open Set OMA.S_mo_336034

def intervalAxis (n : ℕ) : ℕ := (Nat.unpair n).1

def intervalNum (n : ℕ) : ℕ := (Nat.unpair (Nat.unpair n).2).1

def intervalDen (n : ℕ) : ℕ := (Nat.unpair (Nat.unpair n).2).2 + 1

def lowerEndpoint (n : ℕ) : ℚ := (intervalNum n : ℚ) / intervalDen n

def upperEndpoint (n : ℕ) : ℚ := ((intervalNum n : ℚ) + 1) / intervalDen n

theorem intervalDen_pos (n : ℕ) : 0 < intervalDen n := Nat.succ_pos _

theorem interval_separation (i : ℕ) (a b : ℝ) (ha : 0 ≤ a) (h : a < b) :
    ∃ n, intervalAxis n = i ∧ a < (lowerEndpoint n : ℝ) ∧ (upperEndpoint n : ℝ) < b := by
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / (b - a))
  have hgap : 2 < (d : ℝ) * (b-a) := (div_lt_iff₀ (sub_pos.mpr h)).mp hd
  have hdpos : 0 < (d : ℝ) + 1 := by positivity
  let c : ℝ := a * ((d : ℝ) + 1)
  have hc : 0 ≤ c := mul_nonneg ha hdpos.le
  let m := ⌊c⌋₊ + 1
  let n := Nat.pair i (Nat.pair m d)
  have ha' : c < (m : ℝ) := by
    simpa [m, Nat.cast_add] using Nat.lt_floor_add_one c
  have hb' : (m : ℝ) + 1 < b * ((d : ℝ) + 1) := by
    have hm : (⌊c⌋₊ : ℝ) ≤ c := Nat.floor_le hc
    simp only [m, Nat.cast_add, Nat.cast_one]
    dsimp [c] at hm
    nlinarith
  refine ⟨n, by simp [n, intervalAxis], ?_, ?_⟩
  · have hh : a < (m : ℝ) / ((d : ℝ) + 1) := (lt_div_iff₀ hdpos).mpr ha'
    simpa [n, lowerEndpoint, intervalNum, intervalDen, Rat.cast_div] using hh
  · have hh : ((m : ℝ) + 1) / ((d : ℝ) + 1) < b := (div_lt_iff₀ hdpos).mpr hb'
    simpa [n, upperEndpoint, intervalNum, intervalDen, Rat.cast_div] using hh

def rationalProbes : Probes where
  axis := intervalAxis
  lo := lowerEndpoint
  hi := upperEndpoint
  lo_nonneg n := by unfold lowerEndpoint; positivity
  overlap n := by
    have h : (0 : ℚ) < intervalDen n := by exact_mod_cast intervalDen_pos n
    exact (div_lt_div_iff_of_pos_right h).2 (lt_add_one _)
  separates := interval_separation

theorem rationalProbes_effective :
    PrimrecPred (fun z : ℕ × Bool × ℕ => cert rationalProbes z.1 z.2.1 z.2.2) ∧
    PrimrecPred (fun z : ℕ × Bool × ℕ => refutes rationalProbes z.1 z.2.1 z.2.2) := by
  let V := ℕ × Bool × ℕ
  have haxis : Primrec intervalAxis := Primrec.fst.comp Primrec.unpair
  have hnum : Primrec intervalNum :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))
  have hden : Primrec intervalDen :=
    Primrec.succ.comp (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair)))
  let first (z : V) := z.1
  let last (z : V) := z.2.2
  have hfirst : Primrec first := Primrec.fst
  have hlast : Primrec last := Primrec.snd.comp Primrec.snd
  have ha : PrimrecPred (fun z : V => intervalAxis (last z) = intervalAxis (first z)) :=
    Primrec.eq.comp (haxis.comp hlast) (haxis.comp hfirst)
  have ht : PrimrecPred (fun z : V => z.2.1 = true) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true)
  let U : (V → ℕ) → V → ℕ := fun f z => intervalNum (f z) + 1
  let D : (V → ℕ) → V → ℕ := fun f z => intervalDen (f z)
  have hl {f : V → ℕ} (hf : Primrec f) : Primrec (fun z => intervalNum (f z)) := hnum.comp hf
  have hu {f : V → ℕ} (hf : Primrec f) : Primrec (U f) := Primrec.succ.comp (hl hf)
  have hd {f : V → ℕ} (hf : Primrec f) : Primrec (D f) := hden.comp hf
  have hl1 := hl hfirst
  have hl2 := hl hlast
  have hu1 := hu hfirst
  have hu2 := hu hlast
  have hd1 := hd hfirst
  have hd2 := hd hlast
  have hc1 := Primrec.nat_le.comp (Primrec.nat_mul.comp hl1 hd2) (Primrec.nat_mul.comp hl2 hd1)
  have hc2 := Primrec.nat_le.comp (Primrec.nat_mul.comp hu2 hd1) (Primrec.nat_mul.comp hu1 hd2)
  have hr1 := Primrec.nat_lt.comp (Primrec.nat_mul.comp hu1 hd2) (Primrec.nat_mul.comp hl2 hd1)
  have hr2 := Primrec.nat_lt.comp (Primrec.nat_mul.comp hu2 hd1) (Primrec.nat_mul.comp hl1 hd2)
  have hpos (n : ℕ) : (0 : ℚ) < intervalDen n := by exact_mod_cast intervalDen_pos n
  constructor
  · apply (ha.and ((ht.and hc1).or (ht.not.and hc2))).of_eq
    rintro ⟨n, b, m⟩
    cases b <;>
      simp only [first, last, U, D, cert, rationalProbes, Bool.false_eq_true, not_false_eq_true,
        not_true_eq_false, false_and, false_or, true_and, or_false,
        lowerEndpoint, upperEndpoint, div_le_div_iff₀ (hpos _) (hpos _)] <;>
      push_cast <;> norm_cast
  · apply (ha.and ((ht.and hr1).or (ht.not.and hr2))).of_eq
    rintro ⟨n, b, m⟩
    cases b <;>
      simp only [first, last, U, D, refutes, rationalProbes, Bool.false_eq_true, not_false_eq_true,
        not_true_eq_false, false_and, false_or, true_and, or_false,
        lowerEndpoint, upperEndpoint, div_lt_div_iff₀ (hpos _) (hpos _)] <;>
      push_cast <;> norm_cast

theorem solution_of_rational_names_without_least
    {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i)
    (hn : ¬ ∃ p ∈ names rationalProbes α, ∀ q ∈ names rationalProbes α,
        TuringReducible (pathOracle p) (pathOracle q)) :
    type_of% @OMA.S_mo_336034.main :=
  solution_of_names_without_least rationalProbes rationalProbes_effective.1
    rationalProbes_effective.2 hα hn

end S93Fiber

namespace S93Oracle

open Set OMA.S_mo_336034

abbrev Cantor := ℕ → Bool

inductive Code
  | zero | succ | left | right | oracle
  | pair (f g : Code) | comp (f g : Code) | prec (f g : Code) | rfind (f : Code)
  deriving Countable

def iterate (f g : ℕ →. ℕ) (a : ℕ) : ℕ → Part ℕ
  | 0 => f a
  | k+1 => (iterate f g a k).bind fun i => g (Nat.pair a (Nat.pair k i))

def eval (p : Cantor) : Code → ℕ →. ℕ
  | .zero => fun _ => Part.some 0
  | .succ => fun n => Part.some n.succ
  | .left => fun n => Part.some (Nat.unpair n).1
  | .right => fun n => Part.some (Nat.unpair n).2
  | .oracle => pathOracle p
  | .pair f g => fun n => (Nat.pair <$> eval p f n <*> eval p g n)
  | .comp f g => fun n => (eval p g n).bind (eval p f)
  | .prec f g => fun n => iterate (eval p f) (eval p g) (Nat.unpair n).1 (Nat.unpair n).2
  | .rfind f => fun n => Nat.rfind fun k => (fun x => x = 0) <$> eval p f (Nat.pair n k)

theorem code_exists {p : Cantor} {f : ℕ →. ℕ} (h : TuringReducible f (pathOracle p)) :
    ∃ c : Code, eval p c = f := by
  have hn := (RecursiveIn.iff_nat (f := f)).mp h
  clear h
  induction hn with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | oracle g hg =>
    have he : g = pathOracle p := hg
    exact ⟨.oracle, he.symm⟩
  | pair _ _ hf hg =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨d, rfl⟩ := hg
    exact ⟨.pair c d, rfl⟩
  | comp _ _ hf hg =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨d, rfl⟩ := hg
    exact ⟨.comp c d, rfl⟩
  | prec _ _ hf hg =>
    obtain ⟨c, rfl⟩ := hf
    obtain ⟨d, rfl⟩ := hg
    refine ⟨.prec c d, funext fun n => ?_⟩
    obtain ⟨a, k, rfl⟩ : ∃ a k, n = Nat.pair a k :=
      ⟨_, _, (Nat.pair_unpair n).symm⟩
    simp only [eval, Nat.unpair_pair]
    induction k with
    | zero => rfl
    | succ k ih =>
      change (iterate (eval p c) (eval p d) a k).bind _ = _
      rw [ih]
      rfl
  | rfind _ hf =>
    obtain ⟨c, rfl⟩ := hf
    exact ⟨.rfind c, rfl⟩

def OpenValues (f : Cantor → Part ℕ) : Prop :=
  ∀ v, IsOpen {p | v ∈ f p}

theorem OpenValues.const (n : ℕ) : OpenValues (fun _ => Part.some n) := by
  intro v
  by_cases hv : v = n <;> simp [hv]

theorem OpenValues.bind {f : Cantor → Part ℕ} {g : Cantor → ℕ → Part ℕ}
    (hf : OpenValues f) (hg : ∀ a, OpenValues (fun p => g p a)) :
    OpenValues (fun p => (f p).bind (g p)) := by
  intro v
  have he : {p | v ∈ (f p).bind (g p)} =
      ⋃ a, {p | a ∈ f p} ∩ {p | v ∈ g p a} := by
    ext p
    simp [Part.mem_bind_iff]
  rw [he]
  exact isOpen_iUnion fun a => (hf a).inter (hg a v)

theorem OpenValues.rfind {f : Cantor → ℕ → Part ℕ}
    (hf : ∀ a, OpenValues (fun p => f p a)) :
    OpenValues (fun p => Nat.rfind fun a => (fun x => x = 0) <$> f p a) := by
  classical
  intro v
  have he : {p | v ∈ Nat.rfind fun a => (fun x => x = 0) <$> f p a} =
      {p | 0 ∈ f p v} ∩ ⋂ a : Fin v, ⋃ u : {u : ℕ // u ≠ 0}, {p | u.val ∈ f p a.val} := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, Subtype.exists]
    let g : ℕ →. Bool := fun a => Part.map (fun x => decide (x = 0)) (f p a)
    have htrue (a : ℕ) : true ∈ g a ↔ 0 ∈ f p a := by
      change true ∈ Part.map (fun x : ℕ => decide (x = 0)) (f p a) ↔ _
      simp [Part.mem_map_iff]
    have hfalse (a : ℕ) : false ∈ g a ↔ ∃ u, u ≠ 0 ∧ u ∈ f p a := by
      change false ∈ Part.map (fun x : ℕ => decide (x = 0)) (f p a) ↔ _
      simp only [Part.mem_map_iff, decide_eq_false_iff_not]
      exact exists_congr fun _ => and_comm
    change v ∈ Nat.rfind g ↔ _
    refine (@Nat.mem_rfind g v).trans ?_
    simp only [htrue, hfalse]
    exact and_congr_right fun _ =>
      ⟨fun h a => by simpa using h a.isLt, fun h a ha => by simpa using h ⟨a, ha⟩⟩

  rw [he]
  exact (hf v 0).inter (isOpen_iInter_of_finite fun a => isOpen_iUnion fun u => hf a.val u.val)

theorem iterate_open {f g : Cantor → ℕ →. ℕ}
    (hf : ∀ n, OpenValues (fun p => f p n)) (hg : ∀ n, OpenValues (fun p => g p n))
    (a k : ℕ) :
    OpenValues (fun p => iterate (f p) (g p) a k) := by
  induction k with
  | zero => exact hf a
  | succ k ih => exact ih.bind fun i => hg (Nat.pair a (Nat.pair k i))

theorem eval_open (c : Code) (n : ℕ) : OpenValues (fun p => eval p c n) := by
  induction c generalizing n with
  | zero => exact OpenValues.const _
  | succ => exact OpenValues.const _
  | left => exact OpenValues.const _
  | right => exact OpenValues.const _
  | oracle =>
    intro v
    have he : {p : Cantor | v ∈ pathOracle p n} = (fun p : Cantor => p n) ⁻¹'
        {b : Bool | v = b.toNat} := by
      ext p
      simp [pathOracle]
    change IsOpen {p : Cantor | v ∈ pathOracle p n}
    rw [he]
    exact (isOpen_discrete _).preimage (continuous_apply n)
  | pair c d hc hd =>
    have he (p : Cantor) : eval p (.pair c d) n =
        (eval p c n).bind fun x =>
          (eval p d n).bind fun y => Part.some (Nat.pair x y) := by
      change (Nat.pair <$> eval p c n <*> eval p d n) = _
      simp only [Part.bind_some_eq_map, ← Part.map_eq_map]
      exact (bind_map _ _).symm
    simp only [he]
    exact (hc n).bind fun x => (hd n).bind fun y => OpenValues.const (Nat.pair x y)
  | comp _ _ hc hd =>
    exact (hd n).bind hc
  | prec _ _ hc hd =>
    exact iterate_open hc hd (Nat.unpair n).1 (Nat.unpair n).2
  | rfind _ hc =>
    exact OpenValues.rfind fun k => hc (Nat.pair n k)

end S93Oracle

namespace S93Diagonal

open Set OMA.S_mo_336034 S93Fiber S93Oracle

abbrev UnitInterval := Set.Icc (0 : ℝ) 1
abbrev Cube := ℕ → UnitInterval

def coordinates (x : Cube) (i : ℕ) : ℝ := x i

theorem coord_continuous (i : ℕ) : Continuous (fun x : Cube => coordinates x i) :=
  continuous_subtype_val.comp (continuous_apply i)

def robust (x : Cube) (n : ℕ) (b : Bool) : Prop :=
  if b then (lowerEndpoint n : ℝ) < coordinates x (intervalAxis n)
  else coordinates x (intervalAxis n) < (upperEndpoint n : ℝ)

def robustNames (x : Cube) : Set Cantor := {p | ∀ n, robust x n (p n)}

theorem robustNames_nonempty (x : Cube) : (robustNames x).Nonempty := by
  classical
  refine ⟨fun n => decide ((lowerEndpoint n : ℝ) < coordinates x (intervalAxis n)), ?_⟩
  intro n
  by_cases h : (lowerEndpoint n : ℝ) < coordinates x (intervalAxis n)
  · simp [robust, h]
  · have hh : (lowerEndpoint n : ℝ) < (upperEndpoint n : ℝ) := by
      exact_mod_cast rationalProbes.overlap n
    simpa [robust, h] using (le_of_not_gt h).trans_lt hh

theorem robustNames_closed (x : Cube) : IsClosed (robustNames x) := by
  have he : robustNames x = ⋂ n : ℕ, (fun p : Cantor => p n) ⁻¹' {b | robust x n b} := by
    ext p
    simp [robustNames]
  rw [he]
  exact isClosed_iInter fun n => (isClosed_discrete _).preimage (continuous_apply n)

theorem robustNames_subset (x : Cube) :
    robustNames x ⊆ names rationalProbes (coordinates x) := by
  intro p hp n
  have h := hp n
  cases hpn : p n <;> simp only [robust, valid, hpn, Bool.false_eq_true, if_false, if_true] at h ⊢
  · exact h.le
  · exact h.le

theorem robust_open (n : ℕ) (b : Bool) : IsOpen {x : Cube | robust x n b} := by
  cases b
  · exact isOpen_lt (coord_continuous _) continuous_const
  · exact isOpen_lt continuous_const (coord_continuous _)

theorem segment_agrees {p q : Cantor} {n : ℕ} :
    initialSegment p n = initialSegment q n ↔ ∀ i < n, p i = q i := by
  rw [initialSegment, initialSegment, List.ofFn_inj]
  exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.isLt⟩

theorem find_cylinder {U : Set Cantor} (hU : IsOpen U) {p : Cantor} (hp : p ∈ U) :
    ∃ n, {q | initialSegment q n = initialSegment p n} ⊆ U := by
  obtain ⟨I, V, hI, hsub⟩ := isOpen_pi_iff.mp hU p hp
  refine ⟨I.sup Nat.succ, fun q hq => hsub ?_⟩
  intro i hi
  have hle : i+1 ≤ I.sup Nat.succ := Finset.le_sup (f := Nat.succ) hi
  rw [segment_agrees.mp hq i (by omega)]
  exact (hI i hi).2

def observations (c : Code) (s : List Bool) (n : ℕ) (b : Bool) : Set Cube :=
  {x | ∃ p ∈ robustNames x, initialSegment p s.length = s ∧ b.toNat ∈ eval p c n}

theorem observations_open (c : Code) (s : List Bool) (n : ℕ) (b : Bool) :
    IsOpen (observations c s n b) := by
  classical
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨p, hp, hs, hv⟩
  let V : Set Cantor := {q | initialSegment q s.length = s ∧ b.toNat ∈ eval q c n}
  have hV : IsOpen V := (mo336034_cylinder_open _ _).inter (eval_open c n _)
  obtain ⟨d, hd⟩ := find_cylinder hV (show p ∈ V from ⟨hs, hv⟩)
  let W : Set Cube := ⋂ i : Fin d, {y : Cube | robust y i.val (p i.val)}
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => robust_open _ _
  have hx : x ∈ W := mem_iInter.mpr fun i => hp i.val
  apply Filter.mem_of_superset (hW.mem_nhds hx)
  intro y hy
  obtain ⟨q, hq⟩ := robustNames_nonempty y
  let r : Cantor := fun i => if i < d then p i else q i
  have hr : r ∈ robustNames y := by
    intro i
    by_cases hi : i < d
    · simpa only [r, if_pos hi, mem_ofPred_eq] using (mem_iInter.mp hy ⟨i, hi⟩)
    · simpa only [r, if_neg hi] using hq i
  have hseg : initialSegment r d = initialSegment p d :=
    segment_agrees.mpr fun i hi => if_pos hi
  exact ⟨r, hr, hd hseg⟩

theorem some_program_agrees_locally {x : Cube} {q : Cantor}
    (h : ∀ p ∈ names rationalProbes (coordinates x),
      TuringReducible (pathOracle q) (pathOracle p)) :
    ∃ (c : Code) (s : List Bool), ∀ n,
      x ∈ observations c s n (q n) ∧ x ∉ observations c s n (!(q n)) := by
  classical
  let agree (c : Code) : Set (robustNames x) := {p | eval p.val c = pathOracle q}
  have hc : ⋃ c : Code, closure (agree c) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨c, he⟩ := code_exists (h p.val (robustNames_subset x p.property))
    exact mem_iUnion.mpr ⟨c, subset_closure he⟩
  let : Nonempty (robustNames x) := by
    obtain ⟨p, hp⟩ := robustNames_nonempty x
    exact ⟨⟨p, hp⟩⟩
  let : CompactSpace (robustNames x) := isCompact_iff_compactSpace.mp (robustNames_closed x).isCompact
  obtain ⟨c, p, hp⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) hc
  obtain ⟨U, hU, hUeq⟩ : ∃ U : Set Cantor, IsOpen U ∧
      Subtype.val ⁻¹' U = interior (closure (agree c)) :=
    isOpen_induced_iff.mp isOpen_interior
  have hpU : p.val ∈ U := by
    change p ∈ Subtype.val ⁻¹' U
    rwa [hUeq]
  obtain ⟨d, hd⟩ := find_cylinder hU hpU
  let s := initialSegment p.val d
  let cil : Set (robustNames x) :=
    Subtype.val ⁻¹' {r : Cantor | initialSegment r s.length = s}
  have hcil : IsOpen cil := (mo336034_cylinder_open _ _).preimage continuous_subtype_val
  have hpc : p ∈ cil := by simp [cil, s, S65Isolation.initial_length]
  have hsub : cil ⊆ closure (agree c) := by
    intro r hr
    apply interior_subset (s := closure (agree c))
    rw [← hUeq]
    apply hd
    simpa [cil, s, S65Isolation.initial_length] using hr
  refine ⟨c, s, fun n => ⟨?_, ?_⟩⟩
  · obtain ⟨r, hr, hagree⟩ := mem_closure_iff_nhds.mp (hsub hpc) cil (hcil.mem_nhds hpc)
    refine ⟨r.val, r.property, hr, ?_⟩
    change eval r.val c = pathOracle q at hagree
    simp [hagree, pathOracle]
  · rintro ⟨r, hr, hpre, hwrong⟩
    let r' : robustNames x := ⟨r, hr⟩
    have hrc : r' ∈ cil := hpre
    let V : Set (robustNames x) :=
      cil ∩ Subtype.val ⁻¹' {t : Cantor | (!(q n)).toNat ∈ eval t c n}
    have hV : IsOpen V := hcil.inter ((eval_open c n _).preimage continuous_subtype_val)
    have hrV : r' ∈ V := ⟨hrc, hwrong⟩
    obtain ⟨t, ht, hta⟩ := mem_closure_iff_nhds.mp (hsub hrc) V (hV.mem_nhds hrV)
    have hw : (!(q n)).toNat ∈ eval t.val c n := ht.2
    change eval t.val c = pathOracle q at hta
    rw [hta] at hw
    cases hq : q n <;> simp [pathOracle, hq] at hw


def extendCube {n : ℕ} (u : @S93Brouwer.unit_cube n) (i : ℕ) : UnitInterval :=
  if hi : i < n then ⟨u.val ⟨i, hi⟩, u.property.1 ⟨i, hi⟩, u.property.2 ⟨i, hi⟩⟩
  else ⟨0, le_rfl, zero_le_one⟩

theorem extendCube_continuous {n : ℕ} : Continuous (extendCube (n := n) : _ → Cube) := by
  apply continuous_pi
  intro i
  by_cases hi : i < n
  · simp only [extendCube, dif_pos hi]
    exact ((continuous_apply (⟨i, hi⟩ : Fin n)).comp continuous_subtype_val).subtype_mk _
  · simp only [extendCube, dif_neg hi]
    exact continuous_const

def clip (r : ℝ) : ℝ := max 0 (min 1 r)

theorem clip_mem (r : ℝ) : clip r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clip_continuous : Continuous clip :=
  continuous_const.max (continuous_const.min continuous_id)

theorem simultaneous_zeros (g : ℕ → Cube → ℝ) (hg : ∀ i, Continuous (g i))
    (h0 : ∀ i x, coordinates x i = 0 → 0 < g i x)
    (h1 : ∀ i x, coordinates x i = 1 → g i x < 0) :
    ∃ x, ∀ i, g i x = 0 := by
  have finite_zero (n : ℕ) : ∃ x : Cube, ∀ i < n, g i x = 0 := by
    let img (u : @S93Brouwer.unit_cube n) (i : Fin n) : ℝ :=
      clip (u.val i + g i.val (extendCube u))
    have hcont : Continuous img := by
      apply continuous_pi
      intro i
      exact clip_continuous.comp (((continuous_apply i).comp continuous_subtype_val).add
        ((hg i.val).comp extendCube_continuous))
    let f : C(@S93Brouwer.unit_cube n, @S93Brouwer.unit_cube n) :=
      ⟨fun u => ⟨img u, fun i => (clip_mem _).1, fun i => (clip_mem _).2⟩,
        hcont.subtype_mk _⟩
    obtain ⟨u, hu⟩ := S93Brouwer.fixed_point_unit_cube f
    refine ⟨extendCube u, fun j hj => ?_⟩
    let i : Fin n := ⟨j, hj⟩
    have hc : coordinates (extendCube u) j = u.val i := by
      simp [coordinates, extendCube, hj, i]
    have he : clip (u.val i + g j (extendCube u)) = u.val i :=
      congrArg (fun w : @S93Brouwer.unit_cube n => w.val i) hu
    by_cases hle : 0 ≤ u.val i + g j (extendCube u)
    · by_cases hge : u.val i + g j (extendCube u) ≤ 1
      · rw [clip, min_eq_right hge, max_eq_right hle] at he
        linarith
      · rw [clip, min_eq_left (le_of_not_ge hge), max_eq_right zero_le_one] at he
        have hbad := h1 j (extendCube u) (hc.trans he.symm)
        exfalso
        apply hge
        linarith
    · rw [clip, max_eq_left ((min_le_right _ _).trans (le_of_not_ge hle))] at he
      have hbad := h0 j (extendCube u) (hc.trans he.symm)
      exfalso
      apply hle
      linarith
  let Z (i : ℕ) : Set Cube := {x | g i x = 0}
  have hZ (i : ℕ) : IsClosed (Z i) := isClosed_eq (hg i) continuous_const
  have hF (s : Finset ℕ) : (⋂ i ∈ s, Z i).Nonempty := by
    obtain ⟨x, hx⟩ := finite_zero (s.sup Nat.succ)
    exact ⟨x, mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
      hx i (Finset.le_sup (f := Nat.succ) hi)⟩
  obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hZ hF
  exact ⟨x, fun i => mem_iInter.mp hx i⟩

theorem open_weight (U : Set Cube) (hU : IsOpen U) :
    ∃ w : Cube → ℝ, Continuous w ∧ (∀ x, 0 ≤ w x) ∧ (∀ x, 0 < w x ↔ x ∈ U) := by
  let : TopologicalSpace.IsCompletelyMetrizableSpace UnitInterval :=
    (isClosed_Icc (a := (0 : ℝ)) (b := 1)).isClosedEmbedding_subtypeVal.IsCompletelyMetrizableSpace
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Cube
  by_cases hne : Uᶜ.Nonempty
  · refine ⟨(Metric.infDist · Uᶜ), Metric.continuous_infDist_pt _,
      fun _ => Metric.infDist_nonneg, fun x => ?_⟩
    simpa using (hU.isClosed_compl.notMem_iff_infDist_pos hne (x := x)).symm
  · have hU' : U = univ := by simpa using Set.not_nonempty_iff_eq_empty.mp hne
    exact ⟨fun _ => 1, continuous_const, fun _ => zero_le_one, by simp [hU']⟩

noncomputable local instance : Encodable (Code × List Bool) := Encodable.ofCountable _

noncomputable def trial (e : ℕ) : Code × List Bool := (Encodable.decode e).getD (.zero, [])

def probe (e : ℕ) : ℕ := Nat.pair e (Nat.pair 1 2)

theorem probe_valid_false {x : Cube} {e : ℕ}
    (h : valid rationalProbes (coordinates x) (probe e) false) :
    coordinates x e ≤ 2/3 := by
  norm_num [valid, rationalProbes, probe, intervalAxis, upperEndpoint, intervalNum, intervalDen,
    Rat.cast_div] at h ⊢
  exact h

theorem probe_valid_true {x : Cube} {e : ℕ}
    (h : valid rationalProbes (coordinates x) (probe e) true) :
    1/3 ≤ coordinates x e := by
  simpa [valid, rationalProbes, probe, intervalAxis, lowerEndpoint, intervalNum, intervalDen,
    Rat.cast_div] using h

noncomputable def trials (e : ℕ) (b : Bool) : Set Cube :=
  observations (trial e).1 (trial e).2 (probe e) b

noncomputable def sign (w : ℕ → Bool → Cube → ℝ) (e : ℕ) (x : Cube) : ℝ :=
  max 0 (3/4 - coordinates x e) * w e false x -
    max 0 (coordinates x e - 1/4) * w e true x +
    max 0 (1/4 - coordinates x e) - max 0 (coordinates x e - 3/4)

theorem no_least_names :
    ∃ x : Cube, ¬ ∃ p ∈ names rationalProbes (coordinates x),
      ∀ q ∈ names rationalProbes (coordinates x), TuringReducible (pathOracle p) (pathOracle q) := by
  classical
  have hw (e : ℕ) (b : Bool) : ∃ w : Cube → ℝ, Continuous w ∧
      (∀ x, 0 ≤ w x) ∧ (∀ x, 0 < w x ↔ x ∈ trials e b) :=
    open_weight _ (observations_open _ _ _ _)
  choose w hwc hwn hwp using hw
  have hc : ∀ e, Continuous (sign w e) := by
    intro e
    unfold sign
    have a : Continuous (fun x : Cube => max 0 (3/4 - coordinates x e)) :=
      continuous_const.max (continuous_const.sub (coord_continuous e))
    have b : Continuous (fun x : Cube => max 0 (coordinates x e - 1/4)) :=
      continuous_const.max ((coord_continuous e).sub continuous_const)
    have c : Continuous (fun x : Cube => max 0 (1/4 - coordinates x e)) :=
      continuous_const.max (continuous_const.sub (coord_continuous e))
    have d : Continuous (fun x : Cube => max 0 (coordinates x e - 3/4)) :=
      continuous_const.max ((coord_continuous e).sub continuous_const)
    exact (((a.mul (hwc e false)).sub (b.mul (hwc e true))).add c).sub d

  have hlo (e : ℕ) (x : Cube) (h : coordinates x e = 0) : 0 < sign w e x := by
    have hn := hwn e false x
    unfold sign
    rw [h]
    norm_num
    positivity
  have hhi (e : ℕ) (x : Cube) (h : coordinates x e = 1) : sign w e x < 0 := by
    have hn := hwn e true x
    unfold sign
    rw [h]
    norm_num
    nlinarith
  obtain ⟨x, hx⟩ := simultaneous_zeros (sign w) hc hlo hhi
  refine ⟨x, ?_⟩
  rintro ⟨p, hp, hall⟩
  obtain ⟨c, s, ht⟩ := some_program_agrees_locally hall
  let e := Encodable.encode (c, s)
  have he : trial e = (c, s) := by simp [trial, e, Encodable.encodek]
  have hyes : x ∈ trials e (p (probe e)) := by
    unfold trials
    rw [he]
    exact (ht (probe e)).1
  have hno : x ∉ trials e (!(p (probe e))) := by
    unfold trials
    rw [he]
    exact (ht (probe e)).2
  have hpos := (hwp e _ x).mpr hyes
  have hzero : w e (!(p (probe e))) x = 0 :=
    le_antisymm (le_of_not_gt fun h => hno ((hwp e _ x).mp h)) (hwn e _ x)
  have hv := hp (probe e)
  have hz := hx e
  cases hbit : p (probe e)
  · rw [hbit] at hv hpos hzero
    have hb := probe_valid_false hv
    have hlow : 0 < 3/4 - coordinates x e := by linarith
    have hu : max 0 (coordinates x e - 3/4) = 0 :=
      max_eq_left (by linarith)
    simp only [Bool.not_false] at hzero
    unfold sign at hz
    rw [hzero, hu, mul_zero, sub_zero, sub_zero, max_eq_right hlow.le] at hz
    exact (ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos hlow hpos) (le_max_left _ _))) hz
  · rw [hbit] at hv hpos hzero
    have hb := probe_valid_true hv
    have hhigh : 0 < coordinates x e - 1/4 := by linarith
    have hl : max 0 (1/4 - coordinates x e) = 0 :=
      max_eq_left (by linarith)
    simp only [Bool.not_true] at hzero
    unfold sign at hz
    rw [hzero, hl, mul_zero, add_zero, max_eq_right hhigh.le] at hz
    have hp' := mul_pos hhigh hpos
    have hnon := le_max_left (0 : ℝ) (coordinates x e - 3/4)
    linarith

end S93Diagonal

theorem OMA.solution : type_of% @OMA.S_mo_336034.main := by
  obtain ⟨x, hx⟩ := S93Diagonal.no_least_names
  exact S93Fiber.solution_of_rational_names_without_least (fun i => (x i).property.1) hx
