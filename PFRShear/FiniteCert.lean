module

public import PFRShear.PairCert
public import PFRShear.BinaryCert

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finite Certificates Umbrella and Four-Copy Relaxation Obstructions
-/

@[expose] public section

namespace PFRShear

open Finset BigOperators PFRShear.CertData

/-! ## Section 4: Four-Variable Relaxation Obstruction (`1 < b ≤ 15 / 2`) & Four-Copy Diagonal Obstruction (`b = 7`) -/

section FourObstructions

/-- Soundness of the exact quadratic nonnegativity test on `[1, 15 / 2]`. -/
lemma quadNonnegOn1To15Half_sound (c2 c1 c0 : ℤ)
    (h : quadNonnegOn1To15Half c2 c1 c0 = true) :
    ∀ b : ℝ, 1 ≤ b → b ≤ 15 / 2 →
      0 ≤ (c2 : ℝ) * b ^ 2 + (c1 : ℝ) * b + (c0 : ℝ) := by
  intro b hb1 hb75
  unfold quadNonnegOn1To15Half at h
  dsimp only at h
  split_ifs at h with h1 h2
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
    have hv1 : (0 : ℝ) ≤ (c2 : ℝ) + (c1 : ℝ) + (c0 : ℝ) := by exact_mod_cast h1.1
    have hv75 : (0 : ℝ) ≤ 225 * (c2 : ℝ) + 30 * (c1 : ℝ) + 4 * (c0 : ℝ) := by exact_mod_cast h1.2
    have hc2 : (c2 : ℝ) ≤ 0 := by exact_mod_cast h2
    have hid : (13 / 2 : ℝ) * ((c2 : ℝ) * b ^ 2 + (c1 : ℝ) * b + (c0 : ℝ)) =
        (15 / 2 - b) * ((c2 : ℝ) + (c1 : ℝ) + (c0 : ℝ)) +
        (b - 1) * ((225 * (c2 : ℝ) + 30 * (c1 : ℝ) + 4 * (c0 : ℝ)) / 4) +
        (-(c2 : ℝ)) * (13 / 2) * (b - 1) * (15 / 2 - b) := by ring
    have ht1 : 0 ≤ (15 / 2 - b) * ((c2 : ℝ) + (c1 : ℝ) + (c0 : ℝ)) := mul_nonneg (by linarith) hv1
    have ht2 : 0 ≤ (b - 1) * ((225 * (c2 : ℝ) + 30 * (c1 : ℝ) + 4 * (c0 : ℝ)) / 4) :=
      mul_nonneg (by linarith) (by linarith)
    have ht3 : 0 ≤ (-(c2 : ℝ)) * (13 / 2) * (b - 1) * (15 / 2 - b) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by norm_num)) (by linarith)) (by linarith)
    linarith
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
    have hv1 : (0 : ℝ) ≤ (c2 : ℝ) + (c1 : ℝ) + (c0 : ℝ) := by exact_mod_cast h1.1
    have hv75 : (0 : ℝ) ≤ 225 * (c2 : ℝ) + 30 * (c1 : ℝ) + 4 * (c0 : ℝ) := by exact_mod_cast h1.2
    have hc2 : (0 : ℝ) < (c2 : ℝ) := by exact_mod_cast (not_le.mp h2)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (hL | hR) | hD
    · have hL' : (0 : ℝ) ≤ 2 * (c2 : ℝ) + (c1 : ℝ) := by exact_mod_cast hL
      have hid : (c2 : ℝ) * b ^ 2 + (c1 : ℝ) * b + (c0 : ℝ) =
          ((c2 : ℝ) + (c1 : ℝ) + (c0 : ℝ)) + (b - 1) * ((2 * (c2 : ℝ) + (c1 : ℝ)) + (c2 : ℝ) * (b - 1)) := by ring
      have ht : 0 ≤ (b - 1) * ((2 * (c2 : ℝ) + (c1 : ℝ)) + (c2 : ℝ) * (b - 1)) :=
        mul_nonneg (by linarith) (add_nonneg hL' (mul_nonneg (le_of_lt hc2) (by linarith)))
      linarith
    · have hR' : 15 * (c2 : ℝ) + (c1 : ℝ) ≤ 0 := by exact_mod_cast hR
      have hid : (c2 : ℝ) * b ^ 2 + (c1 : ℝ) * b + (c0 : ℝ) =
          (225 * (c2 : ℝ) + 30 * (c1 : ℝ) + 4 * (c0 : ℝ)) / 4 +
          (15 / 2 - b) * (-(15 * (c2 : ℝ) + (c1 : ℝ)) + (c2 : ℝ) * (15 / 2 - b)) := by ring
      have ht : 0 ≤ (15 / 2 - b) * (-(15 * (c2 : ℝ) + (c1 : ℝ)) + (c2 : ℝ) * (15 / 2 - b)) :=
        mul_nonneg (by linarith) (add_nonneg (by linarith) (mul_nonneg (le_of_lt hc2) (by linarith)))
      linarith
    · have hD' : (c1 : ℝ) * (c1 : ℝ) ≤ 4 * (c2 : ℝ) * (c0 : ℝ) := by exact_mod_cast hD
      have hid : 4 * (c2 : ℝ) * ((c2 : ℝ) * b ^ 2 + (c1 : ℝ) * b + (c0 : ℝ)) =
          (2 * (c2 : ℝ) * b + (c1 : ℝ)) ^ 2 + (4 * (c2 : ℝ) * (c0 : ℝ) - (c1 : ℝ) * (c1 : ℝ)) := by ring
      have hnn : 0 ≤ 4 * (c2 : ℝ) * ((c2 : ℝ) * b ^ 2 + (c1 : ℝ) * b + (c0 : ℝ)) := by
        rw [hid]; exact add_nonneg (sq_nonneg _) (by linarith)
      nlinarith

/-- Normalized four-variable obstruction entropy functional `E(s) = fourFastE s / fourLCD`. -/
noncomputable def fourE (s : List ℕ) : ℝ := (fourFastE s : ℝ) / (fourLCD : ℝ)

/-- Normalized four-variable obstruction gap functional `Q(s, t) = fourFastQ s t / fourLCD`. -/
noncomputable def fourQ (s t : List ℕ) : ℝ := (fourFastQ s t : ℝ) / (fourLCD : ℝ)

def verifyFourMoveB0 (entry : List ℕ × ℕ × List (ℕ × List ℕ × ℕ)) : Bool :=
  let (s, _, exts) := entry
  exts.all (fun (x, t, _) =>
    exts.all (fun (y, u, _) =>
      if t == u then true
      else
        match rref 2 4 (s ++ [x, y]), rref 2 4 (s ++ [Nat.xor x y]) with
        | some w, some rr => decide (0 ≤ fourFastQ u w + fourFastQ rr w)
        | _, _ => false))

theorem four_move_b0_c0 : allSpaces4C0.all verifyFourMoveB0 = true := rfl
theorem four_move_b0_c1 : allSpaces4C1.all verifyFourMoveB0 = true := rfl
theorem four_move_b0_c2 : allSpaces4C2.all verifyFourMoveB0 = true := rfl
theorem four_move_b0_c3 : allSpaces4C3.all verifyFourMoveB0 = true := rfl

theorem four_move_b0_verified : allSpaces4Data.all verifyFourMoveB0 = true := by
  unfold allSpaces4Data
  rw [RowTree.all_branch, RowTree.all_branch, RowTree.all_branch,
      four_move_b0_c0, four_move_b0_c1, four_move_b0_c2, four_move_b0_c3]
  rfl

/-- Four-variable relaxation obstruction (Proposition 3.1 / Remark 3.5):
    an explicit nonnegative symmetric point `(fourE, fourQ)` on all 67 subspaces and 240 flags of `F_2^4`
    with `fourE [5] = 1` that satisfies normalization, `pairPerms4List` symmetry, unit invariance,
    disjoint-support additivity, Shannon submodularity, conditioning Lipschitz, disjoint-pair distance,
    and both two-step movement inequalities (`s = 0` and `s = b / (b + 1)`) for EVERY real `1 < b ≤ 15 / 2`. -/
theorem four_variable_obstruction :
    allSpaces4Tree.toList.length = 67 ∧
    fourCountFlags allSpaces4Data = 240 ∧
    fourE [] = 0 ∧ fourE [1] = 0 ∧ fourQ [] [1] = 0 ∧ fourE [5] = 1 ∧
    (∀ entry ∈ allSpaces4Data.toList,
      let (s, sm, exts) := entry
      0 ≤ fourE s ∧
      (∀ perm ∈ pairPerms4List, ∃ ps, rref 2 4 (s.map (vecPerm 2 perm)) = some ps ∧ fourE ps = fourE s) ∧
      (∀ ext ∈ exts, 0 ≤ fourQ s ext.2.1 ∧
        ∀ perm ∈ pairPerms4List, ∃ ps pt,
          rref 2 4 (s.map (vecPerm 2 perm)) = some ps ∧
          rref 2 4 (ext.2.1.map (vecPerm 2 perm)) = some pt ∧
          fourQ ps pt = fourQ s ext.2.1) ∧
      (∀ x ∈ ([1, 2, 4, 8] : List ℕ), s.contains x = true → fourE s = fourE (s.filter (· != x))) ∧
      (∀ entry2 ∈ allSpaces4Data.toList, (sm &&& entry2.2.1) = 0 →
        ∃ st, rref 2 4 (s ++ entry2.1) = some st ∧ fourE st = fourE s + fourE entry2.1) ∧
      (∀ b : ℝ, 1 < b → b ≤ 15 / 2 →
        (∀ e1 ∈ exts, ∀ e2 ∈ exts, e1.2.1 ≠ e2.2.1 →
          ∃ w rr, rref 2 4 (s ++ [e1.1, e2.1]) = some w ∧ rref 2 4 (s ++ [Nat.xor e1.1 e2.1]) = some rr ∧
            0 ≤ fourE e1.2.1 + fourE e2.2.1 - fourE s - fourE w ∧
            |fourQ s e1.2.1 - fourQ e2.2.1 w| ≤ fourE e1.2.1 + fourE e2.2.1 - fourE s - fourE w ∧
            0 ≤ 2 * fourE e2.2.1 + 2 * fourE rr - 3 * fourE s - 3 * fourE w + 2 * fourE e1.2.1 - 1 +
                (fourQ e2.2.1 w + fourQ rr w) / (2 * b) ∧
            let sp : ℝ := b / (b + 1)
            0 ≤ (2 + 2 * sp) * (fourE e2.2.1 + fourE rr) -
                (3 + 4 * sp) * (fourE s + fourE w) + (2 + 4 * sp) * fourE e1.2.1 - (1 + sp) +
                (fourQ e2.2.1 w + fourQ rr w) / (2 * b) +
                sp * (fourQ s e2.2.1 + fourQ s rr) / (2 * b)) ∧
        (∀ e1 ∈ exts, ∀ entry2 ∈ allSpaces4Data.toList, ∀ e2 ∈ entry2.2.2,
          (e1.2.2 &&& entry2.2.1) = 0 → (e1.2.2 &&& e2.2.2) = 0 →
          ∃ j, rref 2 4 (s ++ entry2.1 ++ [Nat.xor e1.1 e2.1]) = some j ∧
            0 ≤ b * (2 * fourE j - fourE s - fourE e1.2.1 - fourE entry2.1 - fourE e2.2.1 - 2) +
                fourQ s e1.2.1 + fourQ entry2.1 e2.2.1))) := by
  have hver := four_obstruction_verified
  unfold verifyFourObstruction at hver
  simp only [Bool.and_eq_true] at hver
  rcases hver with ⟨⟨⟨hhead, hbasic⟩, hspace⟩, hdist⟩
  unfold verifyFourBasicHead at hhead
  simp only [Bool.and_eq_true, beq_iff_eq] at hhead
  rcases hhead with ⟨⟨⟨⟨⟨⟨⟨hlen67, _⟩, hflags240⟩, _⟩, hE0⟩, hE1⟩, hQ01⟩, hE5⟩
  have hLCD_pos : (0 : ℝ) < (fourLCD : ℝ) := by norm_num [fourLCD]
  have hbasic_mem := (RowTree.all_iff_mem_toList verifyFourBasicEntry allSpaces4Data).mp hbasic
  have hspace_mem := (RowTree.all_iff_mem_toList verifyFourSpace allSpaces4Data).mp hspace
  have hdist_mem := (RowTree.all_iff_mem_toList verifyFourDistForSpace allSpaces4Data).mp hdist
  refine ⟨hlen67, hflags240, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fourE; rw [hE0]; simp
  · unfold fourE; rw [hE1]; simp
  · unfold fourQ; rw [hQ01]; simp
  · unfold fourE; rw [hE5]; exact div_self (ne_of_gt hLCD_pos)
  · intro entry hentry
    rcases entry with ⟨s, sm, exts⟩
    have hb := hbasic_mem (s, sm, exts) hentry
    have hs := hspace_mem (s, sm, exts) hentry
    have hd := hdist_mem (s, sm, exts) hentry
    unfold verifyFourBasicEntry at hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hb
    rcases hb with ⟨⟨⟨⟨⟨⟨_, _⟩, hEs_nn⟩, _⟩, hE_perm⟩, _⟩, hExts_ok⟩
    unfold verifyFourSpace at hs
    simp only [Bool.and_eq_true] at hs
    rcases hs with ⟨⟨hunit, hind⟩, hpairs⟩
    have hEs_nn' : 0 ≤ fourE s := div_nonneg (by exact_mod_cast hEs_nn) (le_of_lt hLCD_pos)
    refine ⟨hEs_nn', ?_, ?_, ?_, ?_, ?_⟩
    · intro perm hperm
      have hp := hE_perm perm hperm
      cases hr : rref 2 4 (s.map (vecPerm 2 perm)) with
      | none => simp [hr] at hp
      | some ps =>
        simp only [hr, beq_iff_eq] at hp
        exact ⟨ps, rfl, by unfold fourE; rw [hp]⟩
    · intro e he
      have he_ok := hExts_ok e he
      rcases e with ⟨x, t, tm⟩
      rcases he_ok with ⟨⟨_, hQ_nn⟩, hQ_perm⟩
      refine ⟨div_nonneg (by exact_mod_cast hQ_nn) (le_of_lt hLCD_pos), fun perm hperm => ?_⟩
      have hp := hQ_perm perm hperm
      cases hrs : rref 2 4 (s.map (vecPerm 2 perm)) with
      | none => simp [hrs] at hp
      | some ps =>
        cases hrt : rref 2 4 (t.map (vecPerm 2 perm)) with
        | none => simp [hrs, hrt] at hp
        | some pt =>
          simp only [hrs, hrt, beq_iff_eq] at hp
          exact ⟨ps, pt, rfl, rfl, by unfold fourQ; rw [hp]⟩
    · intro x hx hcont
      simp only [List.all_eq_true] at hunit
      have hu := hunit x hx
      simp only [hcont, ↓reduceIte, beq_iff_eq] at hu
      unfold fourE; rw [hu]
    · intro entry2 hentry2 hdisj
      have hi := (RowTree.all_iff_mem_toList _ allSpaces4Data).mp hind entry2 hentry2
      rcases entry2 with ⟨t, tm, _⟩
      dsimp only at hdisj hi
      simp only [hdisj, beq_self_eq_true, ↓reduceIte] at hi
      cases hr : rref 2 4 (s ++ t) with
      | none => simp [hr] at hi
      | some st =>
        simp only [hr, beq_iff_eq] at hi
        refine ⟨st, rfl, ?_⟩
        unfold fourE; rw [hi]; push_cast; ring
    · intro b hb1 hb75
      have hb_pos : 0 < b := by linarith
      have hb1_pos : 0 < b + 1 := by linarith
      constructor
      · intro e1 he1 e2 he2 hne
        simp only [List.all_eq_true] at hpairs
        have hp2 := hpairs e1 he1 e2 he2
        rcases e1 with ⟨x, t, tm⟩
        rcases e2 with ⟨y, u, um⟩
        dsimp only at hne hp2
        have hne_b : (t == u) = false := by simp [hne]
        simp only [hne_b, Bool.false_eq_true, ↓reduceIte] at hp2
        cases hrw : rref 2 4 (s ++ [x, y]) with
        | none => simp [hrw] at hp2
        | some w =>
          cases hrr : rref 2 4 (s ++ [Nat.xor x y]) with
          | none =>
            change (match rref 2 4 (s ++ [x, y]), rref 2 4 (s ++ [Nat.xor x y]) with | some _, some _ => _ | _, _ => false) = true at hp2
            rw [hrw, hrr] at hp2; simp at hp2
          | some rr =>
            change (match rref 2 4 (s ++ [x, y]), rref 2 4 (s ++ [Nat.xor x y]) with | some _, some _ => _ | _, _ => false) = true at hp2
            rw [hrw, hrr] at hp2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hp2
            rcases hp2 with ⟨⟨⟨⟨hsh, hcond1⟩, hcond2⟩, hmove0⟩, hmove1⟩
            have hshR : (0 : ℝ) ≤ (fourFastE t : ℝ) + (fourFastE u : ℝ) - (fourFastE s : ℝ) - (fourFastE w : ℝ) := by
              exact_mod_cast hsh
            have hcond1R : (0 : ℝ) ≤ ((fourFastE t : ℝ) + (fourFastE u : ℝ) - (fourFastE s : ℝ) - (fourFastE w : ℝ)) +
                ((fourFastQ s t : ℝ) - (fourFastQ u w : ℝ)) := by exact_mod_cast hcond1
            have hcond2R : (0 : ℝ) ≤ ((fourFastE t : ℝ) + (fourFastE u : ℝ) - (fourFastE s : ℝ) - (fourFastE w : ℝ)) -
                ((fourFastQ s t : ℝ) - (fourFastQ u w : ℝ)) := by exact_mod_cast hcond2
            refine ⟨w, rr, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · unfold fourE; rw [← add_div, ← sub_div, ← sub_div]; exact div_nonneg hshR (le_of_lt hLCD_pos)
            · rw [abs_le]
              unfold fourE fourQ
              constructor
              · have := div_nonneg hcond1R (le_of_lt hLCD_pos); linarith [show ((fourFastE t : ℝ) + (fourFastE u : ℝ) - (fourFastE s : ℝ) - (fourFastE w : ℝ) + ((fourFastQ s t : ℝ) - (fourFastQ u w : ℝ))) / (fourLCD : ℝ) = ((fourFastE t : ℝ) / (fourLCD : ℝ) + (fourFastE u : ℝ) / (fourLCD : ℝ) - (fourFastE s : ℝ) / (fourLCD : ℝ) - (fourFastE w : ℝ) / (fourLCD : ℝ)) + ((fourFastQ s t : ℝ) / (fourLCD : ℝ) - (fourFastQ u w : ℝ) / (fourLCD : ℝ)) by ring]
              · have := div_nonneg hcond2R (le_of_lt hLCD_pos); linarith [show ((fourFastE t : ℝ) + (fourFastE u : ℝ) - (fourFastE s : ℝ) - (fourFastE w : ℝ) - ((fourFastQ s t : ℝ) - (fourFastQ u w : ℝ))) / (fourLCD : ℝ) = ((fourFastE t : ℝ) / (fourLCD : ℝ) + (fourFastE u : ℝ) / (fourLCD : ℝ) - (fourFastE s : ℝ) / (fourLCD : ℝ) - (fourFastE w : ℝ) / (fourLCD : ℝ)) - ((fourFastQ s t : ℝ) / (fourLCD : ℝ) - (fourFastQ u w : ℝ) / (fourLCD : ℝ)) by ring]
            · have hA0_15 : (0 : ℝ) ≤ 15 * (2 * (fourFastE u : ℝ) + 2 * (fourFastE rr : ℝ) - 3 * (fourFastE s : ℝ) -
                  3 * (fourFastE w : ℝ) + 2 * (fourFastE t : ℝ) - (fourLCD : ℝ)) +
                  ((fourFastQ u w : ℝ) + (fourFastQ rr w : ℝ)) := by exact_mod_cast hmove0
              have hB0_nn : (0 : ℝ) ≤ (fourFastQ u w : ℝ) + (fourFastQ rr w : ℝ) := by
                have hb0 := (RowTree.all_iff_mem_toList verifyFourMoveB0 allSpaces4Data).mp four_move_b0_verified (s, sm, exts) hentry
                unfold verifyFourMoveB0 at hb0
                simp only [List.all_eq_true] at hb0
                have hb0' := hb0 (x, t, tm) he1 (y, u, um) he2
                simp only [hne_b, Bool.false_eq_true, ↓reduceIte, hrw, hrr, decide_eq_true_eq] at hb0'
                exact_mod_cast hb0'
              set A0r : ℝ := 2 * (fourFastE u : ℝ) + 2 * (fourFastE rr : ℝ) - 3 * (fourFastE s : ℝ) -
                3 * (fourFastE w : ℝ) + 2 * (fourFastE t : ℝ) - (fourLCD : ℝ)
              set B0r : ℝ := (fourFastQ u w : ℝ) + (fourFastQ rr w : ℝ)
              have h2b : 0 ≤ 2 * b * A0r + B0r := by
                rcases le_total 0 A0r with hA | hA
                · nlinarith
                · nlinarith
              have hdiv := div_nonneg h2b (le_of_lt (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hb_pos) hLCD_pos))
              unfold fourE fourQ
              have hrew : (2 * b * A0r + B0r) / (2 * b * (fourLCD : ℝ)) =
                  2 * ((fourFastE u : ℝ) / (fourLCD : ℝ)) + 2 * ((fourFastE rr : ℝ) / (fourLCD : ℝ)) -
                  3 * ((fourFastE s : ℝ) / (fourLCD : ℝ)) - 3 * ((fourFastE w : ℝ) / (fourLCD : ℝ)) +
                  2 * ((fourFastE t : ℝ) / (fourLCD : ℝ)) - 1 +
                  ((fourFastQ u w : ℝ) / (fourLCD : ℝ) + (fourFastQ rr w : ℝ) / (fourLCD : ℝ)) / (2 * b) := by
                dsimp only [A0r, B0r]; field_simp [ne_of_gt hb_pos, ne_of_gt hLCD_pos]
              linarith
            · -- move1: directly from quadNonnegOn1To15Half_sound!
              intro sp
              have hq := quadNonnegOn1To15Half_sound _ _ _ hmove1 b (le_of_lt hb1) hb75
              push_cast at hq
              have hdiv := div_nonneg hq (le_of_lt (mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hb_pos) hb1_pos) hLCD_pos))
              unfold fourE fourQ
              set A0r : ℝ := 2 * (fourFastE u : ℝ) + 2 * (fourFastE rr : ℝ) - 3 * (fourFastE s : ℝ) -
                3 * (fourFastE w : ℝ) + 2 * (fourFastE t : ℝ) - (fourLCD : ℝ)
              set B0r : ℝ := (fourFastQ u w : ℝ) + (fourFastQ rr w : ℝ)
              set A1r : ℝ := 2 * (fourFastE u : ℝ) + 2 * (fourFastE rr : ℝ) - 4 * (fourFastE s : ℝ) -
                4 * (fourFastE w : ℝ) + 4 * (fourFastE t : ℝ) - (fourLCD : ℝ)
              set B1r : ℝ := (fourFastQ s u : ℝ) + (fourFastQ s rr : ℝ)
              have hrew : (2 * (A0r + A1r) * b ^ 2 + (2 * A0r + B0r + B1r) * b + B0r) /
                  (2 * b * (b + 1) * (fourLCD : ℝ)) =
                  (2 + 2 * sp) * ((fourFastE u : ℝ) / (fourLCD : ℝ) + (fourFastE rr : ℝ) / (fourLCD : ℝ)) -
                  (3 + 4 * sp) * ((fourFastE s : ℝ) / (fourLCD : ℝ) + (fourFastE w : ℝ) / (fourLCD : ℝ)) +
                  (2 + 4 * sp) * ((fourFastE t : ℝ) / (fourLCD : ℝ)) - (1 + sp) +
                  ((fourFastQ u w : ℝ) / (fourLCD : ℝ) + (fourFastQ rr w : ℝ) / (fourLCD : ℝ)) / (2 * b) +
                  sp * ((fourFastQ s u : ℝ) / (fourLCD : ℝ) + (fourFastQ s rr : ℝ) / (fourLCD : ℝ)) / (2 * b) := by
                dsimp only [sp, A0r, B0r, A1r, B1r]
                field_simp [ne_of_gt hb_pos, ne_of_gt hb1_pos, ne_of_gt hLCD_pos]; ring
              linarith
      · intro e1 he1 entry2 hentry2 e2 he2 hd1 hd2
        unfold verifyFourDistForSpace at hd
        simp only [List.all_eq_true] at hd
        have hd_e1 := hd e1 he1
        have hd_e2 := (RowTree.all_iff_mem_toList _ allSpaces4Data).mp hd_e1 entry2 hentry2
        rcases e1 with ⟨x, t, stMask⟩
        rcases entry2 with ⟨rr, rMask, rExts⟩
        rcases e2 with ⟨y, u, ruMask⟩
        dsimp only at hd1 hd2 hd_e2
        simp only [hd1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hd_e2
        have hd_fin := hd_e2 (y, u, ruMask) he2
        simp only [hd2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hd_fin
        cases hrj : rref 2 4 (s ++ rr ++ [Nat.xor x y]) with
        | none =>
          change (match rref 2 4 (s ++ rr ++ [Nat.xor x y]) with | some j => _ | none => false) = true at hd_fin
          rw [hrj] at hd_fin; simp at hd_fin
        | some j =>
          change (match rref 2 4 (s ++ rr ++ [Nat.xor x y]) with | some j => _ | none => false) = true at hd_fin
          simp only [hrj, decide_eq_true_eq] at hd_fin
          refine ⟨j, rfl, ?_⟩
          have h15 : (0 : ℝ) ≤ 15 * (2 * (fourFastE j : ℝ) - (fourFastE s : ℝ) - (fourFastE t : ℝ) -
              (fourFastE rr : ℝ) - (fourFastE u : ℝ) - 2 * (fourLCD : ℝ)) +
              2 * ((fourFastQ s t : ℝ) + (fourFastQ rr u : ℝ)) := by exact_mod_cast hd_fin
          -- Both Q(s, t) ≥ 0 and Q(rr, u) ≥ 0 from hbasic_mem!
          have hQ1 : (0 : ℝ) ≤ (fourFastQ s t : ℝ) := by
            have he_ok := hExts_ok (x, t, stMask) he1
            exact_mod_cast he_ok.1.2
          have hQ2 : (0 : ℝ) ≤ (fourFastQ rr u : ℝ) := by
            have hb2 := hbasic_mem (rr, rMask, rExts) hentry2
            unfold verifyFourBasicEntry at hb2
            simp only [Bool.and_eq_true, List.all_eq_true] at hb2
            have he2_ok := hb2.2 (y, u, ruMask) he2
            simp only [decide_eq_true_eq] at he2_ok
            exact_mod_cast he2_ok.1.2
          set Xr : ℝ := 2 * (fourFastE j : ℝ) - (fourFastE s : ℝ) - (fourFastE t : ℝ) -
            (fourFastE rr : ℝ) - (fourFastE u : ℝ) - 2 * (fourLCD : ℝ)
          set Yr : ℝ := (fourFastQ s t : ℝ) + (fourFastQ rr u : ℝ)
          have hcomb : 0 ≤ b * Xr + Yr := by
            rcases le_total 0 Xr with hX | hX
            · nlinarith
            · nlinarith
          have hdiv := div_nonneg hcomb (le_of_lt hLCD_pos)
          unfold fourE fourQ
          have hrew : (b * Xr + Yr) / (fourLCD : ℝ) =
              b * (2 * ((fourFastE j : ℝ) / (fourLCD : ℝ)) - (fourFastE s : ℝ) / (fourLCD : ℝ) -
                (fourFastE t : ℝ) / (fourLCD : ℝ) - (fourFastE rr : ℝ) / (fourLCD : ℝ) -
                (fourFastE u : ℝ) / (fourLCD : ℝ) - 2) +
              (fourFastQ s t : ℝ) / (fourLCD : ℝ) + (fourFastQ rr u : ℝ) / (fourLCD : ℝ) := by
            dsimp only [Xr, Yr]; field_simp [ne_of_gt hLCD_pos]; ring
          linarith

/-- Normalized four-copy diagonal obstruction functionals at `b = 7`. -/
noncomputable def fdiagH (w : List ℕ) : ℝ := (fdiagFastH w : ℝ) / (fourDiagLCD : ℝ)
noncomputable def fdiagR (w : List ℕ) (v : ℕ) : ℝ := (fdiagFastR w v : ℝ) / (fourDiagLCD : ℝ)
noncomputable def fdiagOff (w : List ℕ) (v : ℕ) : ℝ := fdiagH (w ++ [v]) - fdiagH w
noncomputable def fdiagCostR (w : List ℕ) (v : ℕ) : ℝ := fdiagR w v - fdiagOff w v
noncomputable def fdiagDist2R (f g : List ℕ × ℕ) : ℝ := (fdiagDist2 f g : ℝ) / (fourDiagLCD : ℝ)

/-- Four-copy diagonal relaxation obstruction at `b = 7` (Section 4.3 / `four_diagonal`):
    an explicit nonnegative `S_4`-symmetric posterior point `(fdiagH, fdiagR)` on all 67 subspaces
    of `F_2^4` with `fdiagH [3] = 1` satisfying submodularity, cyclic cap `(7, 7)`, conditioning
    Lipschitz, independent convolution Lipschitz, pair distance at `b = 8`, and ensemble mixing
    at `b = 7` across `{0, 1/5, 1/4, 1/2, 3/4, 4/5, 1}`. -/
theorem four_diagonal_obstruction :
    allBinSpaces4Tree.toList.length = 67 ∧
    fdiagH [] = 0 ∧ fdiagR [] 1 = 0 ∧ fdiagH [3] = 1 ∧
    (∀ w ∈ allBinSpaces4Tree.toList,
      0 ≤ fdiagH w ∧
      (∀ ord ∈ s4Gens, fdiagH (w.map (binRelabel ord)) = fdiagH w) ∧
      (∀ z ∈ allBinSpaces4Tree.toList,
        let k := binRref ((binElements w).filter (fun x => binRem x z == 0))
        0 ≤ fdiagH w + fdiagH z - fdiagH k - fdiagH (w ++ z)) ∧
      (∀ v : ℕ, 1 ≤ v → v ≤ 15 → binRem v w = v →
        (∀ g ∈ s4Gens, fdiagR (w.map (binRelabel g)) (binRelabel g v) = fdiagR w v) ∧
        (∀ z ∈ allBinSpaces4Tree.toList, binSubset z w = true →
          (z.length + 1 = w.length →
            ∃ t, w.find? (fun x => binRem x z != 0) = some t ∧
              let ends := fdiagH (z ++ [v]) + fdiagH (z ++ [Nat.xor v t])
              let x := ends - fdiagH (w ++ [v]) - fdiagH z
              let s := ends + 2 * fdiagH w - 2 * fdiagH (w ++ [v]) - 2 * fdiagH z
              0 ≤ 7 * x + 7 * s + fdiagCostR w v - 7) ∧
          (∀ u ∈ binElements w, binRem u z = u →
            |fdiagCostR z (Nat.xor v u) - fdiagCostR w v| ≤
              fdiagOff z (Nat.xor v u) - fdiagOff w v)))) ∧
    (∀ f ∈ fourDiagOrbs, ∀ g ∈ fourDiagOrbs,
      binPopcount (binSupport f.1 ||| f.2) + binPopcount (binSupport g.1 ||| g.2) ≤ 4 →
      let a := binBitLen (binSupport f.1 ||| f.2)
      let goW := g.1.map (· <<< a)
      let goV := g.2 <<< a
      |fdiagCostR (f.1 ++ goW) (Nat.xor f.2 goV) - fdiagCostR f.1 f.2| ≤
        fdiagOff (f.1 ++ goW) (Nat.xor f.2 goV) - fdiagOff f.1 f.2 ∧
      0 ≤ 8 * fdiagDist2R f g + fdiagCostR f.1 f.2 + fdiagCostR g.1 g.2 - 14 ∧
      (binPopcount (binSupport f.1 ||| f.2) ≤ 2 → binPopcount (binSupport g.1 ||| g.2) ≤ 2 →
        ∀ p ∈ ([(0, 1), (1, 5), (1, 4), (1, 2), (3, 4), (4, 5), (1, 1)] : List (ℤ × ℤ)),
          let pr : ℝ := (p.1 : ℝ) / (p.2 : ℝ)
          let qr : ℝ := 1 - pr
          0 ≤ 2 * pr * fdiagCostR f.1 f.2 + 2 * qr * fdiagCostR g.1 g.2 - 14 +
              7 * pr ^ 2 * fdiagDist2R f f + 7 * qr ^ 2 * fdiagDist2R g g +
              14 * pr * qr * fdiagDist2R f g)) := by
  have hver := four_diagonal_verified
  unfold verifyFourDiagonal at hver
  simp only [Bool.and_eq_true] at hver
  rcases hver with ⟨⟨⟨⟨hhead, hbasic⟩, hsub⟩, hflags⟩, hpairs⟩
  unfold verifyFourDiagBasicHead at hhead
  simp only [Bool.and_eq_true, beq_iff_eq] at hhead
  rcases hhead with ⟨⟨⟨⟨hlen67, _⟩, hH0⟩, hR01⟩, hH3⟩
  have hLCD_pos : (0 : ℝ) < (fourDiagLCD : ℝ) := by norm_num [fourDiagLCD]
  have hbasic_mem := (RowTree.all_iff_mem_toList verifyFourDiagBasicSpace allBinSpaces4Tree).mp hbasic
  have hsub_mem := (RowTree.all_iff_mem_toList verifyFourDiagSub allBinSpaces4Tree).mp hsub
  have hflags_mem := (RowTree.all_iff_mem_toList verifyFourDiagFlags allBinSpaces4Tree).mp hflags
  refine ⟨hlen67, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fdiagH; rw [hH0]; simp
  · unfold fdiagR; rw [hR01]; simp
  · unfold fdiagH; rw [hH3]; exact div_self (ne_of_gt hLCD_pos)
  · intro w hw
    have hb := hbasic_mem w hw
    have hs := hsub_mem w hw
    have hf := hflags_mem w hw
    unfold verifyFourDiagBasicSpace at hb
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hb
    rcases hb with ⟨⟨⟨_, hHw_nn⟩, hH_symm⟩, hV_ok⟩
    refine ⟨div_nonneg (by exact_mod_cast hHw_nn) (le_of_lt hLCD_pos), ?_, ?_, ?_⟩
    · intro ord hord; unfold fdiagH; rw [hH_symm ord hord]
    · intro z hz
      unfold verifyFourDiagSub at hs
      have hsz := (RowTree.all_iff_mem_toList _ allBinSpaces4Tree).mp hs z hz
      simp only [decide_eq_true_eq] at hsz
      have hR : (0 : ℝ) ≤ (fdiagFastH w : ℝ) + (fdiagFastH z : ℝ) -
          (fdiagFastH (binRref ((binElements w).filter (fun x => binRem x z == 0))) : ℝ) -
          (fdiagFastH (w ++ z) : ℝ) := by exact_mod_cast hsz
      have hdiv := div_nonneg hR (le_of_lt hLCD_pos)
      unfold fdiagH; linarith [show ((fdiagFastH w : ℝ) + (fdiagFastH z : ℝ) -
          (fdiagFastH (binRref ((binElements w).filter (fun x => binRem x z == 0))) : ℝ) -
          (fdiagFastH (w ++ z) : ℝ)) / (fourDiagLCD : ℝ) =
          (fdiagFastH w : ℝ) / (fourDiagLCD : ℝ) + (fdiagFastH z : ℝ) / (fourDiagLCD : ℝ) -
          (fdiagFastH (binRref ((binElements w).filter (fun x => binRem x z == 0))) : ℝ) / (fourDiagLCD : ℝ) -
          (fdiagFastH (w ++ z) : ℝ) / (fourDiagLCD : ℝ) by ring]
    · intro v hv1 hv15 hvrem
      have hi_mem : v - 1 ∈ List.range 15 := List.mem_range.mpr (by omega)
      have hv_eq : v - 1 + 1 = v := by omega
      constructor
      · intro g hg
        have hv_b := hV_ok (v - 1) hi_mem
        rw [hv_eq] at hv_b
        simp only [hvrem, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hv_b
        cases hpost : binPosterior w v with
        | none => simp [hpost] at hv_b
        | some p =>
          cases hget : BitTrie.get 11 (fdiagFastId w * 16 + v) fdiagOrbWits with
          | none => simp [hpost, hget] at hv_b
          | some ord =>
            simp only [hpost, hget, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hv_b
            unfold fdiagR; rw [hv_b.2.1.1.1.1.2 g hg]
      · intro z hz hzw
        unfold verifyFourDiagFlags at hf
        simp only [List.all_eq_true] at hf
        have hfv := hf (v - 1) hi_mem
        rw [hv_eq] at hfv
        simp only [hvrem, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hfv
        have hfz := (RowTree.all_iff_mem_toList _ allBinSpaces4Tree).mp hfv z hz
        simp only [hzw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hfz
        rcases hfz with ⟨hcyc, hcond⟩
        constructor
        · intro hlen
          simp only [hlen, beq_self_eq_true, ↓reduceIte] at hcyc
          cases hfind : w.find? (fun x => binRem x z != 0) with
          | none => simp [hfind] at hcyc
          | some t =>
            simp only [hfind, decide_eq_true_eq] at hcyc
            refine ⟨t, rfl, ?_⟩
            have hR : (0 : ℝ) ≤ 7 * (((fdiagFastH (z ++ [v]) : ℝ) + (fdiagFastH (z ++ [Nat.xor v t]) : ℝ)) -
                (fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH z : ℝ)) +
                7 * (((fdiagFastH (z ++ [v]) : ℝ) + (fdiagFastH (z ++ [Nat.xor v t]) : ℝ)) +
                  2 * (fdiagFastH w : ℝ) - 2 * (fdiagFastH (w ++ [v]) : ℝ) - 2 * (fdiagFastH z : ℝ)) +
                ((fdiagFastR w v : ℝ) - ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ))) -
                7 * (fourDiagLCD : ℝ) := by exact_mod_cast hcyc
            have hdiv := div_nonneg hR (le_of_lt hLCD_pos)
            unfold fdiagCostR fdiagOff fdiagR fdiagH
            have hrew : (7 * (((fdiagFastH (z ++ [v]) : ℝ) + (fdiagFastH (z ++ [Nat.xor v t]) : ℝ)) -
                (fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH z : ℝ)) +
                7 * (((fdiagFastH (z ++ [v]) : ℝ) + (fdiagFastH (z ++ [Nat.xor v t]) : ℝ)) +
                  2 * (fdiagFastH w : ℝ) - 2 * (fdiagFastH (w ++ [v]) : ℝ) - 2 * (fdiagFastH z : ℝ)) +
                ((fdiagFastR w v : ℝ) - ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ))) -
                7 * (fourDiagLCD : ℝ)) / (fourDiagLCD : ℝ) =
                7 * (((fdiagFastH (z ++ [v]) : ℝ) / (fourDiagLCD : ℝ) + (fdiagFastH (z ++ [Nat.xor v t]) : ℝ) / (fourDiagLCD : ℝ)) -
                  (fdiagFastH (w ++ [v]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH z : ℝ) / (fourDiagLCD : ℝ)) +
                7 * (((fdiagFastH (z ++ [v]) : ℝ) / (fourDiagLCD : ℝ) + (fdiagFastH (z ++ [Nat.xor v t]) : ℝ) / (fourDiagLCD : ℝ)) +
                  2 * ((fdiagFastH w : ℝ) / (fourDiagLCD : ℝ)) - 2 * ((fdiagFastH (w ++ [v]) : ℝ) / (fourDiagLCD : ℝ)) -
                  2 * ((fdiagFastH z : ℝ) / (fourDiagLCD : ℝ))) +
                ((fdiagFastR w v : ℝ) / (fourDiagLCD : ℝ) - ((fdiagFastH (w ++ [v]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH w : ℝ) / (fourDiagLCD : ℝ))) - 7 := by
              field_simp [ne_of_gt hLCD_pos]
            linarith
        · intro u hu hurem
          simp only [List.all_eq_true] at hcond
          have hcu := hcond u hu
          simp only [hurem, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcu
          have h1 : (0 : ℝ) ≤ ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) - (fdiagFastH z : ℝ) -
              ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ))) +
              (((fdiagFastR z (Nat.xor v u) : ℝ) - ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) - (fdiagFastH z : ℝ))) -
               ((fdiagFastR w v : ℝ) - ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ)))) := by exact_mod_cast hcu.1
          have h2 : (0 : ℝ) ≤ ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) - (fdiagFastH z : ℝ) -
              ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ))) -
              (((fdiagFastR z (Nat.xor v u) : ℝ) - ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) - (fdiagFastH z : ℝ))) -
               ((fdiagFastR w v : ℝ) - ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ)))) := by exact_mod_cast hcu.2
          rw [abs_le]; unfold fdiagCostR fdiagOff fdiagR fdiagH
          constructor
          · have := div_nonneg h1 (le_of_lt hLCD_pos)
            have hrew : (((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) - (fdiagFastH z : ℝ) -
                ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ))) +
                (((fdiagFastR z (Nat.xor v u) : ℝ) - ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) - (fdiagFastH z : ℝ))) -
                 ((fdiagFastR w v : ℝ) - ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ))))) / (fourDiagLCD : ℝ) =
                ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH z : ℝ) / (fourDiagLCD : ℝ) -
                 ((fdiagFastH (w ++ [v]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH w : ℝ) / (fourDiagLCD : ℝ))) +
                (((fdiagFastR z (Nat.xor v u) : ℝ) / (fourDiagLCD : ℝ) - ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH z : ℝ) / (fourDiagLCD : ℝ))) -
                 ((fdiagFastR w v : ℝ) / (fourDiagLCD : ℝ) - ((fdiagFastH (w ++ [v]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH w : ℝ) / (fourDiagLCD : ℝ)))) := by
              field_simp [ne_of_gt hLCD_pos]
            linarith
          · have := div_nonneg h2 (le_of_lt hLCD_pos)
            have hrew : (((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) - (fdiagFastH z : ℝ) -
                ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ))) -
                (((fdiagFastR z (Nat.xor v u) : ℝ) - ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) - (fdiagFastH z : ℝ))) -
                 ((fdiagFastR w v : ℝ) - ((fdiagFastH (w ++ [v]) : ℝ) - (fdiagFastH w : ℝ))))) / (fourDiagLCD : ℝ) =
                ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH z : ℝ) / (fourDiagLCD : ℝ) -
                 ((fdiagFastH (w ++ [v]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH w : ℝ) / (fourDiagLCD : ℝ))) -
                (((fdiagFastR z (Nat.xor v u) : ℝ) / (fourDiagLCD : ℝ) - ((fdiagFastH (z ++ [Nat.xor v u]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH z : ℝ) / (fourDiagLCD : ℝ))) -
                 ((fdiagFastR w v : ℝ) / (fourDiagLCD : ℝ) - ((fdiagFastH (w ++ [v]) : ℝ) / (fourDiagLCD : ℝ) - (fdiagFastH w : ℝ) / (fourDiagLCD : ℝ)))) := by
              field_simp [ne_of_gt hLCD_pos]
            linarith
  · intro f hf g hg hsz
    unfold verifyFourDiagPairs at hpairs
    simp only [List.all_eq_true] at hpairs
    have hfg := hpairs f hf g hg
    have hnot_gt : ¬(binPopcount (binSupport f.1 ||| f.2) + binPopcount (binSupport g.1 ||| g.2) > 4) := by omega
    simp only [hnot_gt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hfg
    rcases hfg with ⟨⟨⟨hconv1, hconv2⟩, hpair⟩, hmix⟩
    have hcost_eq : ∀ (w : List ℕ) (v : ℕ), fdiagCostR w v = (fdiagCost w v : ℝ) / (fourDiagLCD : ℝ) := by
      intro w v; unfold fdiagCostR fdiagOff fdiagR fdiagH fdiagCost fdiagOffset; push_cast; ring
    have hoff_eq : ∀ (w : List ℕ) (v : ℕ), fdiagOff w v = (fdiagOffset w v : ℝ) / (fourDiagLCD : ℝ) := by
      intro w v; unfold fdiagOff fdiagH fdiagOffset; push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_le, hcost_eq, hcost_eq, hoff_eq, hoff_eq]
      have h1 : (0 : ℝ) ≤ ((fdiagOffset (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) - (fdiagOffset f.1 f.2 : ℝ)) +
          ((fdiagCost (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) - (fdiagCost f.1 f.2 : ℝ)) := by exact_mod_cast hconv1
      have h2 : (0 : ℝ) ≤ ((fdiagOffset (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) - (fdiagOffset f.1 f.2 : ℝ)) -
          ((fdiagCost (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) - (fdiagCost f.1 f.2 : ℝ)) := by exact_mod_cast hconv2
      constructor
      · have := div_nonneg h1 (le_of_lt hLCD_pos); linarith [show (((fdiagOffset (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) - (fdiagOffset f.1 f.2 : ℝ)) + ((fdiagCost (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) - (fdiagCost f.1 f.2 : ℝ))) / (fourDiagLCD : ℝ) = ((fdiagOffset (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) / (fourDiagLCD : ℝ) - (fdiagOffset f.1 f.2 : ℝ) / (fourDiagLCD : ℝ)) + ((fdiagCost (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) / (fourDiagLCD : ℝ) - (fdiagCost f.1 f.2 : ℝ) / (fourDiagLCD : ℝ)) by ring]
      · have := div_nonneg h2 (le_of_lt hLCD_pos); linarith [show (((fdiagOffset (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) - (fdiagOffset f.1 f.2 : ℝ)) - ((fdiagCost (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) - (fdiagCost f.1 f.2 : ℝ))) / (fourDiagLCD : ℝ) = ((fdiagOffset (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) / (fourDiagLCD : ℝ) - (fdiagOffset f.1 f.2 : ℝ) / (fourDiagLCD : ℝ)) - ((fdiagCost (f.1 ++ g.1.map (· <<< binBitLen (binSupport f.1 ||| f.2))) (Nat.xor f.2 (g.2 <<< binBitLen (binSupport f.1 ||| f.2))) : ℝ) / (fourDiagLCD : ℝ) - (fdiagCost f.1 f.2 : ℝ) / (fourDiagLCD : ℝ)) by ring]
    · rw [hcost_eq, hcost_eq]; unfold fdiagDist2R
      have hR : (0 : ℝ) ≤ 8 * (fdiagDist2 f g : ℝ) + (fdiagCost f.1 f.2 : ℝ) + (fdiagCost g.1 g.2 : ℝ) - 14 * (fourDiagLCD : ℝ) := by
        exact_mod_cast hpair
      have := div_nonneg hR (le_of_lt hLCD_pos)
      have hrew : (8 * (fdiagDist2 f g : ℝ) + (fdiagCost f.1 f.2 : ℝ) + (fdiagCost g.1 g.2 : ℝ) - 14 * (fourDiagLCD : ℝ)) / (fourDiagLCD : ℝ) =
          8 * ((fdiagDist2 f g : ℝ) / (fourDiagLCD : ℝ)) + (fdiagCost f.1 f.2 : ℝ) / (fourDiagLCD : ℝ) +
          (fdiagCost g.1 g.2 : ℝ) / (fourDiagLCD : ℝ) - 14 := by field_simp [ne_of_gt hLCD_pos]
      linarith
    · intro hf2 hg2 p hp
      simp only [hf2, hg2, and_self, ↓reduceIte, List.all_eq_true] at hmix
      have hmp := hmix p hp
      rcases p with ⟨pn, pd⟩
      simp only [decide_eq_true_eq] at hmp
      have hpd_pos : (0 : ℝ) < (pd : ℝ) := by
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> norm_num
      have hR : (0 : ℝ) ≤ 2 * (pd : ℝ) * (pn : ℝ) * (fdiagCost f.1 f.2 : ℝ) +
          2 * (pd : ℝ) * ((pd : ℝ) - (pn : ℝ)) * (fdiagCost g.1 g.2 : ℝ) -
          2 * (pd : ℝ) * (pd : ℝ) * (7 * (fourDiagLCD : ℝ)) +
          7 * (pn : ℝ) * (pn : ℝ) * (fdiagDist2 f f : ℝ) +
          7 * ((pd : ℝ) - (pn : ℝ)) * ((pd : ℝ) - (pn : ℝ)) * (fdiagDist2 g g : ℝ) +
          14 * (pn : ℝ) * ((pd : ℝ) - (pn : ℝ)) * (fdiagDist2 f g : ℝ) := by exact_mod_cast hmp
      have hdiv := div_nonneg hR (le_of_lt (mul_pos (mul_pos hpd_pos hpd_pos) hLCD_pos))
      rw [hcost_eq, hcost_eq]; unfold fdiagDist2R
      have hrew : (2 * (pd : ℝ) * (pn : ℝ) * (fdiagCost f.1 f.2 : ℝ) +
          2 * (pd : ℝ) * ((pd : ℝ) - (pn : ℝ)) * (fdiagCost g.1 g.2 : ℝ) -
          2 * (pd : ℝ) * (pd : ℝ) * (7 * (fourDiagLCD : ℝ)) +
          7 * (pn : ℝ) * (pn : ℝ) * (fdiagDist2 f f : ℝ) +
          7 * ((pd : ℝ) - (pn : ℝ)) * ((pd : ℝ) - (pn : ℝ)) * (fdiagDist2 g g : ℝ) +
          14 * (pn : ℝ) * ((pd : ℝ) - (pn : ℝ)) * (fdiagDist2 f g : ℝ)) / ((pd : ℝ) * (pd : ℝ) * (fourDiagLCD : ℝ)) =
          2 * ((pn : ℝ) / (pd : ℝ)) * ((fdiagCost f.1 f.2 : ℝ) / (fourDiagLCD : ℝ)) +
          2 * (1 - (pn : ℝ) / (pd : ℝ)) * ((fdiagCost g.1 g.2 : ℝ) / (fourDiagLCD : ℝ)) - 14 +
          7 * ((pn : ℝ) / (pd : ℝ)) ^ 2 * ((fdiagDist2 f f : ℝ) / (fourDiagLCD : ℝ)) +
          7 * (1 - (pn : ℝ) / (pd : ℝ)) ^ 2 * ((fdiagDist2 g g : ℝ) / (fourDiagLCD : ℝ)) +
          14 * ((pn : ℝ) / (pd : ℝ)) * (1 - (pn : ℝ) / (pd : ℝ)) * ((fdiagDist2 f g : ℝ) / (fourDiagLCD : ℝ)) := by
        field_simp [ne_of_gt hpd_pos, ne_of_gt hLCD_pos]; ring
      linarith

end FourObstructions

end PFRShear

