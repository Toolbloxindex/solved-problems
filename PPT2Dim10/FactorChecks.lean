module

public import PPT2Dim10.Factors

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem scales : (decide (0 < cubeScale ∧ 0 < reserve)) = true := by decide +kernel

theorem budgetPos : (every 10 fun i => every 10 fun a => decide (0 < budget i a)) = true := by decide +kernel

def factorTest (k : ℕ) := isPSD (leftCore k) && isPSD (rightCore k)

-- Keep separate kernel proofs for the two halves of each block.
private theorem joinChecks (n m : ℕ) {f : ℕ → Bool} (h : every n f = true)
    (t : every m (fun i => f (n+i)) = true) : every (n+m) f = true := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have ht := Bool.and_eq_true_iff.mp t
    exact Bool.and_eq_true_iff.mpr ⟨ht.1, ih ht.2⟩

theorem block0 : every 12 (fun i => factorTest (0+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block12 : every 12 (fun i => factorTest (12+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block24 : every 12 (fun i => factorTest (24+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block36 : every 12 (fun i => factorTest (36+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block48 : every 12 (fun i => factorTest (48+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block60 : every 12 (fun i => factorTest (60+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block72 : every 12 (fun i => factorTest (72+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block84 : every 12 (fun i => factorTest (84+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block96 : every 12 (fun i => factorTest (96+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block108 : every 12 (fun i => factorTest (108+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block120 : every 12 (fun i => factorTest (120+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block132 : every 12 (fun i => factorTest (132+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block144 : every 12 (fun i => factorTest (144+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block156 : every 12 (fun i => factorTest (156+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block168 : every 12 (fun i => factorTest (168+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block180 : every 12 (fun i => factorTest (180+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block192 : every 12 (fun i => factorTest (192+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block204 : every 12 (fun i => factorTest (204+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block216 : every 12 (fun i => factorTest (216+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block228 : every 12 (fun i => factorTest (228+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block240 : every 12 (fun i => factorTest (240+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block252 : every 12 (fun i => factorTest (252+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block264 : every 12 (fun i => factorTest (264+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block276 : every 12 (fun i => factorTest (276+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block288 : every 12 (fun i => factorTest (288+i)) = true := by
  apply joinChecks 6 6
  all_goals as_aux_lemma => decide +kernel

theorem block300 : every 8 (fun i => factorTest (300+i)) = true := by
  apply joinChecks 4 4
  all_goals as_aux_lemma => decide +kernel

end QCh
