import SCG

namespace SCGAudit

/-!
Axiom audit and concrete non-vacuity checks for the pure-Init Lean 4
formalization of Constantinescu and Elkind's Conjecture 1 (arXiv:2010.08637v1,
Sec. 5; Conjecture 22 in Review of Economic Design 30, 787-813, 2026).
-/

#check @SCG.canonical_laminar
#check @SCG.laminar_optimum

/-- Concrete 2x2 grid with three candidates (0, 1, 2):
    (1,1): 0 < 1 < 2
    (1,2): 0 < 2 < 1
    (2,1): 1 < 2 < 0
    (2,2): 2 < 1 < 0
    Pairwise preference cuts are H_1 for (0,1) and (0,2), and V_1 for (1,2). -/
def demoBox : SCG.Box := ⟨1, 2, 1, 2⟩

def c0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
def c1 : Fin 3 := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩
def c2 : Fin 3 := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))⟩

def demoProfile (i j : Nat) (a : Fin 3) : Nat :=
  if i = 1 then
    if j = 1 then
      match a.val with | 0 => 0 | 1 => 1 | _ => 2
    else
      match a.val with | 0 => 0 | 1 => 2 | _ => 1
  else
    if j = 1 then
      match a.val with | 0 => 2 | 1 => 0 | _ => 1
    else
      match a.val with | 0 => 2 | 1 => 1 | _ => 0

def demoWinner (i j : Nat) : Fin 3 :=
  if i = 1 then c0 else if j = 1 then c1 else c2

private theorem le12 : 1 ≤ 2 := Nat.le.step (Nat.le_refl 1)
private theorem lt01 : 0 < 1 := Nat.zero_lt_succ 0
private theorem lt02 : 0 < 2 := Nat.zero_lt_succ 1
private theorem lt12 : 1 < 2 := Nat.succ_lt_succ (Nat.zero_lt_succ 0)
private theorem has11 : demoBox.Has 1 1 := ⟨Nat.le_refl _, le12, Nat.le_refl _, le12⟩
private theorem has12 : demoBox.Has 1 2 := ⟨Nat.le_refl _, le12, le12, Nat.le_refl _⟩
private theorem has21 : demoBox.Has 2 1 := ⟨le12, Nat.le_refl _, Nat.le_refl _, le12⟩
private theorem has22 : demoBox.Has 2 2 := ⟨le12, Nat.le_refl _, le12, Nat.le_refl _⟩

private theorem fin3_cases (a : Fin 3) : a = c0 ∨ a = c1 ∨ a = c2 := by
  rcases a with ⟨v, hv⟩
  cases v with
  | zero => exact Or.inl (Fin.eq_of_val_eq rfl)
  | succ v =>
    cases v with
    | zero => exact Or.inr (Or.inl (Fin.eq_of_val_eq rfl))
    | succ v =>
      cases v with
      | zero => exact Or.inr (Or.inr (Fin.eq_of_val_eq rfl))
      | succ v =>
        exact False.elim (Nat.not_lt_zero _
          (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))))

private theorem demo_has_cases {i j : Nat} (h : demoBox.Has i j) :
    (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) := by
  rcases h with ⟨hi1, hi2, hj1, hj2⟩
  constructor
  · exact (Nat.eq_or_lt_of_le hi1).elim (fun e => Or.inl e.symm)
      (fun lt => Or.inr (Nat.le_antisymm hi2 lt))
  · exact (Nat.eq_or_lt_of_le hj1).elim (fun e => Or.inl e.symm)
      (fun lt => Or.inr (Nat.le_antisymm hj2 lt))

private theorem between_12 {a b x : Nat}
    (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) (hx : SCG.Between a b x) :
    x = 1 ∨ x = 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Nat.le_antisymm h2 h1)
  · exact Or.inl (Nat.le_antisymm h2 h1)
  · exact (Nat.eq_or_lt_of_le h1).elim (fun e => Or.inl e.symm)
      (fun lt => Or.inr (Nat.le_antisymm h2 lt))
  · exact False.elim (Nat.not_le_of_lt lt12 (Nat.le_trans h1 h2))
  · exact False.elim (Nat.not_le_of_lt lt12 (Nat.le_trans h1 h2))
  · exact (Nat.eq_or_lt_of_le h1).elim (fun e => Or.inl e.symm)
      (fun lt => Or.inr (Nat.le_antisymm h2 lt))
  · exact Or.inr (Nat.le_antisymm h2 h1)
  · exact Or.inr (Nat.le_antisymm h2 h1)

private theorem demo_sc_01 :
    ∀ i j, demoBox.Has i j → (demoProfile i j c0 < demoProfile i j c1 ↔ i ≤ 1) := by
  intro i j h
  rcases demo_has_cases h with ⟨hi, hj⟩
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact ⟨fun _ => Nat.le_refl 1, fun _ => lt01⟩
  · exact ⟨fun _ => Nat.le_refl 1, fun _ => lt02⟩
  · exact ⟨fun h => False.elim (Nat.not_lt_zero 2 h), fun h => False.elim (Nat.not_le_of_lt lt12 h)⟩
  · exact ⟨fun h => False.elim (Nat.lt_asymm lt12 h), fun h => False.elim (Nat.not_le_of_lt lt12 h)⟩

private theorem demo_sc_02 :
    ∀ i j, demoBox.Has i j → (demoProfile i j c0 < demoProfile i j c2 ↔ i ≤ 1) := by
  intro i j h
  rcases demo_has_cases h with ⟨hi, hj⟩
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact ⟨fun _ => Nat.le_refl 1, fun _ => lt02⟩
  · exact ⟨fun _ => Nat.le_refl 1, fun _ => lt01⟩
  · exact ⟨fun h => False.elim (Nat.lt_asymm lt12 h), fun h => False.elim (Nat.not_le_of_lt lt12 h)⟩
  · exact ⟨fun h => False.elim (Nat.not_lt_zero 2 h), fun h => False.elim (Nat.not_le_of_lt lt12 h)⟩

private theorem demo_sc_12 :
    ∀ i j, demoBox.Has i j → (demoProfile i j c1 < demoProfile i j c2 ↔ j ≤ 1) := by
  intro i j h
  rcases demo_has_cases h with ⟨hi, hj⟩
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact ⟨fun _ => Nat.le_refl 1, fun _ => lt12⟩
  · exact ⟨fun h => False.elim (Nat.lt_asymm lt12 h), fun h => False.elim (Nat.not_le_of_lt lt12 h)⟩
  · exact ⟨fun _ => Nat.le_refl 1, fun _ => lt01⟩
  · exact ⟨fun h => False.elim (Nat.not_lt_zero 1 h), fun h => False.elim (Nat.not_le_of_lt lt12 h)⟩

private theorem between_le {a b x t : Nat} (hx : SCG.Between a b x) (ha : a ≤ t) (hb : b ≤ t) :
    x ≤ t := by
  rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact Nat.le_trans h2 hb
  · exact Nat.le_trans h2 ha

private theorem between_gt {a b x t : Nat} (hx : SCG.Between a b x) (ha : t < a) (hb : t < b) :
    t < x := by
  rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Nat.lt_of_lt_of_le ha h1
  · exact Nat.lt_of_lt_of_le hb h1

private theorem c0_ne_c1 : c0 ≠ c1 := fun e => Nat.noConfusion (congrArg Fin.val e)
private theorem c0_ne_c2 : c0 ≠ c2 := fun e => Nat.noConfusion (congrArg Fin.val e)
private theorem c1_ne_c2 : c1 ≠ c2 := fun e =>
  Nat.noConfusion (Nat.succ.inj (congrArg Fin.val e))

private theorem demo_strict_cell {i j : Nat} (h : demoBox.Has i j) :
    ∀ ⦃a b : Fin 3⦄, a ≠ b → demoProfile i j a < demoProfile i j b ∨ demoProfile i j b < demoProfile i j a := by
  intro a b hne
  rcases demo_has_cases h with ⟨hi, hj⟩
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact Or.inl lt01
    · exact Or.inl lt02
    · exact Or.inr lt02
    · exact Or.inr lt12
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact Or.inl lt02
    · exact Or.inl lt01
    · exact Or.inr lt12
    · exact Or.inr lt02
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact Or.inr lt01
    · exact Or.inr lt02
    · exact Or.inl lt02
    · exact Or.inl lt12
  · exact False.elim (hne rfl)
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact Or.inl lt12
    · exact Or.inr lt12
    · exact Or.inl lt01
    · exact Or.inr lt01
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact Or.inr lt02
    · exact Or.inr lt01
    · exact Or.inl lt12
    · exact Or.inl lt02
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact Or.inr lt12
    · exact Or.inl lt12
    · exact Or.inr lt01
    · exact Or.inl lt01
  · exact False.elim (hne rfl)

theorem demo_strict : SCG.Strict demoBox demoProfile :=
  fun _ _ h => demo_strict_cell h

theorem demo_singleCrossing : SCG.SingleCrossing demoBox demoProfile := by
  intro a b i j i' j' u v hi hi' hu hv h1 h2
  have hu12 := between_12 (demo_has_cases hi).1 (demo_has_cases hi').1 hu
  have hv12 := between_12 (demo_has_cases hi).2 (demo_has_cases hi').2 hv
  have huv : demoBox.Has u v := by
    rcases hu12 with rfl | rfl <;> rcases hv12 with rfl | rfl
    · exact has11
    · exact has12
    · exact has21
    · exact has22
  rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl
  · exact False.elim (Nat.lt_irrefl _ h1)
  · exact (demo_sc_01 u v huv).mpr (between_le hu ((demo_sc_01 i j hi).mp h1) ((demo_sc_01 i' j' hi').mp h2))
  · exact (demo_sc_02 u v huv).mpr (between_le hu ((demo_sc_02 i j hi).mp h1) ((demo_sc_02 i' j' hi').mp h2))
  · have hi_gt : 1 < i := Nat.lt_of_not_ge (fun le => Nat.lt_asymm h1 ((demo_sc_01 i j hi).mpr le))
    have hi'_gt : 1 < i' := Nat.lt_of_not_ge (fun le => Nat.lt_asymm h2 ((demo_sc_01 i' j' hi').mpr le))
    have hu_gt := between_gt hu hi_gt hi'_gt
    have hnot : ¬ demoProfile u v c0 < demoProfile u v c1 :=
      fun h => Nat.not_le_of_lt hu_gt ((demo_sc_01 u v huv).mp h)
    exact (demo_strict_cell huv c0_ne_c1).elim (fun h => False.elim (hnot h)) id
  · exact False.elim (Nat.lt_irrefl _ h1)
  · exact (demo_sc_12 u v huv).mpr (between_le hv ((demo_sc_12 i j hi).mp h1) ((demo_sc_12 i' j' hi').mp h2))
  · have hi_gt : 1 < i := Nat.lt_of_not_ge (fun le => Nat.lt_asymm h1 ((demo_sc_02 i j hi).mpr le))
    have hi'_gt : 1 < i' := Nat.lt_of_not_ge (fun le => Nat.lt_asymm h2 ((demo_sc_02 i' j' hi').mpr le))
    have hu_gt := between_gt hu hi_gt hi'_gt
    have hnot : ¬ demoProfile u v c0 < demoProfile u v c2 :=
      fun h => Nat.not_le_of_lt hu_gt ((demo_sc_02 u v huv).mp h)
    exact (demo_strict_cell huv c0_ne_c2).elim (fun h => False.elim (hnot h)) id
  · have hj_gt : 1 < j := Nat.lt_of_not_ge (fun le => Nat.lt_asymm h1 ((demo_sc_12 i j hi).mpr le))
    have hj'_gt : 1 < j' := Nat.lt_of_not_ge (fun le => Nat.lt_asymm h2 ((demo_sc_12 i' j' hi').mpr le))
    have hv_gt := between_gt hv hj_gt hj'_gt
    have hnot : ¬ demoProfile u v c1 < demoProfile u v c2 :=
      fun h => Nat.not_le_of_lt hv_gt ((demo_sc_12 u v huv).mp h)
    exact (demo_strict_cell huv c1_ne_c2).elim (fun h => False.elim (hnot h)) id
  · exact False.elim (Nat.lt_irrefl _ h1)

theorem demo_canonical : SCG.Canonical demoBox demoProfile demoWinner := by
  intro i j h a _ hne
  rcases demo_has_cases h with ⟨hi, hj⟩
  rcases fin3_cases a with rfl | rfl | rfl <;>
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact False.elim (hne rfl)
  · exact False.elim (hne rfl)
  · exact lt02
  · exact lt02
  · exact lt01
  · exact lt02
  · exact False.elim (hne rfl)
  · exact lt01
  · exact lt02
  · exact lt01
  · exact lt01
  · exact False.elim (hne rfl)

/-- Non-vacuity witness for `SCG.canonical_laminar`. -/
theorem nonvacuity_canonical_laminar : SCG.Laminar demoWinner demoBox :=
  SCG.canonical_laminar demoBox demoProfile demoWinner
    le12 le12 demo_singleCrossing demo_strict demo_canonical

/-- Non-vacuity witness for `SCG.laminar_optimum` under Borda cost on the 2x2 grid. -/
theorem nonvacuity_laminar_optimum :
    ∃ z, SCG.Feasible demoBox 3 z ∧ SCG.Laminar z demoBox ∧
      ∀ x, SCG.Feasible demoBox 3 x →
        (demoProfile 1 1 (z 1 1) + demoProfile 1 2 (z 1 2) +
         demoProfile 2 1 (z 2 1) + demoProfile 2 2 (z 2 2)) ≤
        (demoProfile 1 1 (x 1 1) + demoProfile 1 2 (x 1 2) +
         demoProfile 2 1 (x 2 1) + demoProfile 2 2 (x 2 2)) := by
  let cost : SCG.Assignment 3 → Nat := fun x =>
    demoProfile 1 1 (x 1 1) + demoProfile 1 2 (x 1 2) +
    demoProfile 2 1 (x 2 1) + demoProfile 2 2 (x 2 2)
  have hmono : ∀ x y, (∀ i j, demoBox.Has i j → demoProfile i j (x i j) ≤ demoProfile i j (y i j)) →
      cost x ≤ cost y := by
    intro x y h
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h 1 1 has11) (h 1 2 has12)) (h 2 1 has21)) (h 2 2 has22)
  have hfeas : SCG.Feasible demoBox 3 demoWinner := by
    refine ⟨[c0, c1, c2], Nat.le_refl 3, ?_⟩
    intro i j h
    rcases demo_has_cases h with ⟨hi, hj⟩
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact List.Mem.head _
    · exact List.Mem.head _
    · exact List.Mem.tail _ (List.Mem.head _)
    · exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hopt : ∀ x, SCG.Feasible demoBox 3 x → cost demoWinner ≤ cost x :=
    fun _ _ => Nat.zero_le _
  exact SCG.laminar_optimum demoBox demoProfile 3 demoWinner cost Nat.le
    (fun _ _ _ => Nat.le_trans) hmono le12 le12
    demo_singleCrossing demo_strict hfeas hopt

#print axioms SCG.canonical_laminar
#print axioms SCG.laminar_optimum
#print axioms nonvacuity_canonical_laminar
#print axioms nonvacuity_laminar_optimum

end SCGAudit
