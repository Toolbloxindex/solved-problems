module

public import PosetNeighbors0311.SmallPosetsCore
public import PosetNeighbors0311.PrefixSoundness
public import PosetNeighbors0311.TheoremExactBase

@[expose] public section

namespace PosetNeighbors0311

open scoped BigOperators

/-!
# Soundness of the Small-Poset (`5 ≤ n ≤ 9`) Certificate Verifier

Proves full mathematical soundness of `checkSmallTree` from `SmallPosetsCore.lean`:
1. Lockstep `K` operator (`svecAdvanceKLockstep_sound`) and backward dot-product evaluator
   (`buildBwd_sound`, `dotBwdFilter_sound`).
2. `checkChainsDFS_sound`: verifies fiber-sum sign over every nondecreasing chain of ideals
   `M_0 ⊆ ... ⊆ M_{k-1}` of length `k = n - m`.
3. `applySteps_eq_chainFold`: reduces `applySteps` (from `fiber_sum_extScore` in
   `PrefixSoundness.lean`) to a length-`k` chain fold, plus `k = 0` via `dpVec_init`.
4. Atom expectation bounds (`expect_compileSmallTerms_le`) for all eight `SmallAtom` types under
   `N(P, σ) < 1 / 3` and duality `h_0 + h_{n-1} ≤ n + 1`.
5. Structural rejection soundness (`checkStructKill_sound`) and tree induction
   (`checkSmallTree_sound`), proving no reduced width `≥ 3` poset of size `5 ≤ n ≤ 9` has
   `N(P, σ) < 1 / 3`.
-/

section EngineSoundness

/-! ## 1. Lockstep `K` Operator and Backward Dot-Product Evaluator -/

/-- Lockstep soundness for `svecAdvanceKLockstep`: produces a sorted `SVec` supported in `sub`
    evaluating to `vecPlace spec false sub (vecShift spec orig + cur)`. -/
theorem svecAdvanceKLockstep_sound (spec : ScoreSpec) :
    ∀ (sub : List ℕ) {orig cur : SVec},
      sub.Pairwise (· < ·) →
      (∀ j ∈ sub, ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ sub) →
      SVecSorted orig → SVecSupport sub orig →
      SVecSorted cur → SVecSupport sub cur →
      SVecSorted (svecAdvanceKLockstep (buildTrans spec sub) orig cur) ∧
      SVecSupport sub (svecAdvanceKLockstep (buildTrans spec sub) orig cur) ∧
      svecEval (svecAdvanceKLockstep (buildTrans spec sub) orig cur) =
        vecPlace spec false sub (vecAdd (vecShift spec (svecEval orig)) (svecEval cur)) := by
  intro sub
  induction sub with
  | nil =>
    intro orig cur _ _ _ ho_sup _ hc_sup
    have ho : orig = .nil := by
      cases orig with
      | nil => rfl
      | cons j _ _ _ => exact False.elim (by simpa using ho_sup j (by simp [SVec.keys]))
    have hc : cur = .nil := by
      cases cur with
      | nil => rfl
      | cons j _ _ _ => exact False.elim (by simpa using hc_sup j (by simp [SVec.keys]))
    subst ho; subst hc
    exact ⟨by simp [svecAdvanceKLockstep, buildTrans, SVecSorted, SVec.keys],
           fun _ h => by simp [svecAdvanceKLockstep, buildTrans, SVec.keys] at h,
           by ext m <;> simp [svecAdvanceKLockstep, buildTrans, svecEval, svecLookup, vecPlace, vecAdd, vecShift]⟩
  | cons j rest ih =>
    intro orig cur hpw hclosed ho_s ho_sup hc_s hc_sup
    have hps := List.pairwise_cons.mp hpw
    have hpeel : ∀ (v : SVec), SVecSorted v → SVecSupport (j :: rest) v →
        let r := match v with
          | .cons jo c b tl => match Nat.beq jo j with | true => (c, b, tl) | false => (0, 0, v)
          | .nil => (0, 0, .nil)
        SVecSorted r.2.2 ∧ SVecSupport rest r.2.2 ∧
        svecEval v = vecAddAt j r.1 r.2.1 (svecEval r.2.2) ∧
        svecEval r.2.2 j = (0, 0) := by
      intro v hvs hvsup
      cases v with
      | nil =>
        refine ⟨by simp [SVecSorted, SVec.keys], fun _ h => by simp [SVec.keys] at h, ?_, rfl⟩
        ext m <;> (unfold svecEval vecAddAt svecLookup; split_ifs <;> simp)
      | cons jv c b tl =>
        have hvs' := List.pairwise_cons.mp hvs
        cases heq : Nat.beq jv j
        · simp only [heq]
          have hne : jv ≠ j := natBeq_eq_false_iff.mp heq
          have hvsup' : SVecSupport rest (.cons jv c b tl) := by
            intro m hm
            rcases List.mem_cons.mp (hvsup m hm) with hm_eq | hm'
            · rcases List.mem_cons.mp hm with hm_jv | htl
              · exact (hne (hm_jv.symm.trans hm_eq)).elim
              · have hlt_jv : jv < m := hvs'.1 m htl
                have hjv_mem := hvsup jv (by simp [SVec.keys])
                rcases List.mem_cons.mp hjv_mem with hjv_j | hjv'
                · exact (hne hjv_j).elim
                · exact absurd (hps.1 jv hjv') (by omega)
            · exact hm'
          have h0 : svecLookup j (.cons jv c b tl) = (0, 0) :=
            svecLookup_eq_zero_of_all_gt fun m hm => hps.1 m (hvsup' m hm)
          refine ⟨hvs, hvsup', ?_, h0⟩
          ext m <;> (unfold vecAddAt; split_ifs <;> simp)
        · simp only [heq]
          have hjj : jv = j := Nat.beq_eq.mp heq
          subst hjj
          have htl_sup : SVecSupport rest tl := by
            intro m hm
            rcases List.mem_cons.mp (hvsup m (by simp [SVec.keys, hm])) with hm_j | hm'
            · exact absurd (hvs'.1 m hm) (by rw [hm_j]; exact lt_irrefl _)
            · exact hm'
          have h0 : svecLookup jv tl = (0, 0) := svecLookup_eq_zero_of_all_gt hvs'.1
          exact ⟨hvs'.2, htl_sup, svecEval_cons_eq_vecAddAt hvs, h0⟩
    have hpo := hpeel orig ho_s ho_sup
    have hpc := hpeel cur hc_s hc_sup
    set ro := match orig with
      | .cons jo c b r => match Nat.beq jo j with | true => (c, b, r) | false => (0, 0, orig)
      | .nil => (0, 0, .nil)
    set rc := match cur with
      | .cons jc c b r => match Nat.beq jc j with | true => (c, b, r) | false => (0, 0, cur)
      | .nil => (0, 0, .nil)
    have hshiftB : (match intIsZero ro.1 with
        | true => (0 : ℤ)
        | false => match intIsZero (remainingRank spec j) with
          | true => 0 | false => Int.mul ro.1 (remainingRank spec j)) =
        ro.1 * remainingRank spec j := by
      cases h1 : intIsZero ro.1
      · cases h2 : intIsZero (remainingRank spec j)
        · rfl
        · rw [(intIsZero_iff _).mp h2]; simp
      · rw [(intIsZero_iff _).mp h1]; simp
    set inC : ℤ := Int.add ro.1 rc.1
    set inB : ℤ := Int.add (Int.add ro.2.1 (ro.1 * remainingRank spec j)) rc.2.1
    have hmoves_rest : ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ rest := by
      intro i hi
      rcases List.mem_cons.mp (hclosed j (by simp) i hi) with heq | hmem'
      · have := Nat.two_pow_pos i; omega
      · exact hmem'
    have hclosed_rest : ∀ x ∈ rest, ∀ i ∈ validMoves spec.p x, x + 2 ^ i ∈ rest := by
      intro x hx i hi
      rcases List.mem_cons.mp (hclosed x (by simp [hx]) i hi) with heq | hmem'
      · have := hps.1 x hx; have := Nat.two_pow_pos i; omega
      · exact hmem'
    have hmoves_app := applyMoves_buildMoves spec false j inC inB (validMoves spec.p j) hpc.1
    set cur'' := match intIsZero inC with
      | true => match intIsZero inB with
        | true => rc.2.2
        | false => applyMoves inC inB (buildMoves spec false j (validMoves spec.p j)) rc.2.2
      | false => applyMoves inC inB (buildMoves spec false j (validMoves spec.p j)) rc.2.2
    have hcur''_props : SVecSorted cur'' ∧ SVecSupport rest cur'' ∧
        svecEval cur'' = (validMoves spec.p j).foldl
          (fun a i => vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i) a)
          (svecEval rc.2.2) := by
      have hnoop : ∀ (ms : List ℕ) (v : Vec),
          ms.foldl (fun a i => vecAddAt (j + 2 ^ i) 0 (0 + 0 * moveWeight spec false j i) a) v = v := by
        intro ms; induction ms with
        | nil => intro _; rfl
        | cons i is ihi =>
          intro v; simp only [List.foldl_cons, zero_mul, add_zero]
          have h0 : vecAddAt (j + 2 ^ i) 0 0 v = v := by ext m <;> (unfold vecAddAt; split_ifs <;> simp)
          rw [h0]; simpa only [zero_mul, add_zero] using ihi v
      dsimp only [cur'']
      cases hc1 : intIsZero inC
      · exact ⟨hmoves_app.1, hmoves_app.2.1 rest hmoves_rest hpc.2.1, hmoves_app.2.2⟩
      · cases hb1 : intIsZero inB
        · exact ⟨hmoves_app.1, hmoves_app.2.1 rest hmoves_rest hpc.2.1, hmoves_app.2.2⟩
        · have hc0 := (intIsZero_iff _).mp hc1
          have hb0 := (intIsZero_iff _).mp hb1
          refine ⟨hpc.1, hpc.2.1, ?_⟩
          rw [hc0, hb0, hnoop]
    have htail := ih hps.2 hclosed_rest hpo.1 hpo.2.1 hcur''_props.1 hcur''_props.2.1
    set tail := svecAdvanceKLockstep (buildTrans spec rest) ro.2.2 cur''
    have hV_eq : vecAdd (vecShift spec (svecEval orig)) (svecEval cur) =
        vecAddAt j inC inB (vecAdd (vecShift spec (svecEval ro.2.2)) (svecEval rc.2.2)) := by
      rw [hpo.2.2.1, hpc.2.2.1]
      ext m <;> (
        unfold vecAdd vecShift vecAddAt
        by_cases h1 : m = j
        · subst h1
          have hbin : inB = ro.2.1 + ro.1 * remainingRank spec m + rc.2.1 := by
            dsimp only [inB]; simp only [Int.add_def]
          simp only [↓reduceIte, inC, hbin, Int.add_def]; ring
        · simp only [h1, ↓reduceIte])
    have hV_j : (vecAdd (vecShift spec (svecEval orig)) (svecEval cur)) j = (inC, inB) := by
      rw [hV_eq]; unfold vecAddAt vecAdd vecShift
      rw [hpo.2.2.2, hpc.2.2.2]; simp
    have hplace_one : vecPlaceOne spec false j (vecAdd (vecShift spec (svecEval orig)) (svecEval cur)) =
        vecAddAt j inC inB (vecAdd (vecShift spec (svecEval ro.2.2)) (svecEval cur'')) := by
      unfold vecPlaceOne
      rw [hV_j, hV_eq, hcur''_props.2.2]
      have hfold : ∀ (ms : List ℕ) (v1 v2 : Vec),
          ms.foldl (fun a i => vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i) a)
            (vecAddAt j inC inB (vecAdd v1 v2)) =
          vecAddAt j inC inB (vecAdd v1
            (ms.foldl (fun a i => vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i) a) v2)) := by
        intro ms; induction ms with
        | nil => intro _ _; rfl
        | cons i is ihi =>
          intro v1 v2; simp only [List.foldl_cons]
          have hstep : vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i)
              (vecAddAt j inC inB (vecAdd v1 v2)) =
              vecAddAt j inC inB (vecAdd v1 (vecAddAt (j + 2 ^ i) inC (inB + inC * moveWeight spec false j i) v2)) := by
            ext m <;> (
              unfold vecAddAt vecAdd
              have hne : j ≠ j + 2 ^ i := by have := Nat.two_pow_pos i; omega
              by_cases hm1 : m = j + 2 ^ i
              · by_cases hm2 : m = j
                · omega
                · subst hm1; simp only [↓reduceIte, hm2]; ring
              · by_cases hm2 : m = j
                · subst hm2; simp only [↓reduceIte, hm1]
                · simp only [↓reduceIte, hm1, hm2])
          rw [hstep, ihi]
      exact hfold _ _ _
    have hplace_step : vecPlace spec false (j :: rest) (vecAdd (vecShift spec (svecEval orig)) (svecEval cur)) =
        vecAddAt j inC inB (svecEval tail) := by
      simp only [vecPlace, List.foldl_cons, hplace_one]
      change vecPlace spec false rest (vecAddAt j inC inB (vecAdd (vecShift spec (svecEval ro.2.2)) (svecEval cur''))) = _
      rw [vecPlace_vecAddAt_lt spec false rest _ _ _ hps.1, ← htail.2.2]
    have hres_eq : svecAdvanceKLockstep (buildTrans spec (j :: rest)) orig cur =
        match intIsZero inC with
        | true => match intIsZero inB with | true => tail | false => .cons j inC inB tail
        | false => .cons j inC inB tail := by
      let F (s : ℤ) : SVec :=
        let c := Int.add ro.1 rc.1
        let b := Int.add (Int.add ro.2.1 s) rc.2.1
        let cd := match intIsZero c with
          | true => match intIsZero b with | true => rc.2.2 | false => applyMoves c b (buildMoves spec false j (validMoves spec.p j)) rc.2.2
          | false => applyMoves c b (buildMoves spec false j (validMoves spec.p j)) rc.2.2
        let t := svecAdvanceKLockstep (buildTrans spec rest) ro.2.2 cd
        match intIsZero c with
        | true => match intIsZero b with | true => t | false => .cons j c b t
        | false => .cons j c b t
      have hF_eq : F (match intIsZero ro.1 with
          | true => (0 : ℤ)
          | false => match intIsZero (remainingRank spec j) with
            | true => 0 | false => Int.mul ro.1 (remainingRank spec j)) =
          F (ro.1 * remainingRank spec j) := congrArg F hshiftB
      exact hF_eq
    rw [hres_eq, hplace_step]
    have htail_gt : ∀ m ∈ tail.keys, j < m := fun m hm => hps.1 m (htail.2.1 m hm)
    have hcons_sorted : SVecSorted (.cons j inC inB tail) :=
      List.pairwise_cons.mpr ⟨htail_gt, htail.1⟩
    have hcons_sup : SVecSupport (j :: rest) (.cons j inC inB tail) := fun m hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp
      · exact List.mem_cons_of_mem j (htail.2.1 m hm')
    cases hc1 : intIsZero inC
    · exact ⟨hcons_sorted, hcons_sup, svecEval_cons_eq_vecAddAt hcons_sorted⟩
    · cases hb1 : intIsZero inB
      · exact ⟨hcons_sorted, hcons_sup, svecEval_cons_eq_vecAddAt hcons_sorted⟩
      · have hc0 := (intIsZero_iff _).mp hc1
        have hb0 := (intIsZero_iff _).mp hb1
        refine ⟨htail.1, fun m hm => List.mem_cons_of_mem j (htail.2.1 m hm), ?_⟩
        rw [hc0, hb0]; ext m <;> (unfold vecAddAt; split_ifs <;> simp)

/-- Evaluating `bwd` against an arbitrary `Vec` along a sorted ideal list `sub`. -/
def bwdEvalSum (bwd : BwdList) (v : Vec) : List ℕ → ℤ
  | [] => 0
  | j :: rest =>
    let (bc, bs) := bwdLookup j bwd
    bc * (v j).2 + bs * (v j).1 + bwdEvalSum bwd v rest

lemma bwdEvalSum_add (bwd : BwdList) (u v : Vec) : ∀ sub : List ℕ,
    bwdEvalSum bwd (vecAdd u v) sub = bwdEvalSum bwd u sub + bwdEvalSum bwd v sub
  | [] => by simp [bwdEvalSum]
  | j :: rest => by
    simp only [bwdEvalSum, vecAdd]
    rw [bwdEvalSum_add bwd u v rest]; ring

lemma bwdEvalSum_vecZero (bwd : BwdList) : ∀ sub : List ℕ,
    bwdEvalSum bwd vecZero sub = 0
  | [] => rfl
  | _ :: rest => by simp [bwdEvalSum, vecZero, bwdEvalSum_vecZero bwd rest]

lemma bwdEvalSum_vecAddAt_not_mem (bwd : BwdList) {k : ℕ} (c b : ℤ) (v : Vec) :
    ∀ {sub : List ℕ}, k ∉ sub → bwdEvalSum bwd (vecAddAt k c b v) sub = bwdEvalSum bwd v sub
  | [], _ => rfl
  | j :: rest, hnot => by
    have hkj : j ≠ k := fun h => hnot (by simp [h])
    have hrest : k ∉ rest := fun h => hnot (List.mem_cons_of_mem j h)
    simp only [bwdEvalSum, vecAddAt, hkj, ↓reduceIte]
    rw [bwdEvalSum_vecAddAt_not_mem bwd c b v hrest]

lemma bwdEvalSum_vecAddAt_mem (bwd : BwdList) {k : ℕ} (c b : ℤ) (v : Vec) :
    ∀ {sub : List ℕ}, sub.Pairwise (· < ·) → k ∈ sub →
      bwdEvalSum bwd (vecAddAt k c b v) sub =
        (bwdLookup k bwd).1 * b + (bwdLookup k bwd).2 * c + bwdEvalSum bwd v sub
  | [], _, hk => by simp at hk
  | j :: rest, hpw, hk => by
    have hps := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hk with rfl | hkr
    · have hnot : k ∉ rest := fun h => lt_irrefl k (hps.1 k h)
      simp only [bwdEvalSum, vecAddAt, ↓reduceIte]
      rw [bwdEvalSum_vecAddAt_not_mem bwd c b v hnot]; ring
    · have hjk : j ≠ k := ne_of_lt (hps.1 k hkr)
      simp only [bwdEvalSum, vecAddAt, hjk, ↓reduceIte]
      rw [bwdEvalSum_vecAddAt_mem bwd c b v hps.2 hkr]; ring

lemma bwdLookup_cons_gt {k j : ℕ} {rem bc bs : ℤ} {rest : BwdList} (hlt : j < k) :
    bwdLookup k (.cons j rem bc bs rest) = bwdLookup k rest := by
  unfold bwdLookup
  have h1 : Nat.beq j k = false := natBeq_eq_false_iff.mpr (ne_of_lt hlt)
  have h2 : Nat.ble (Nat.succ k) j = false := by
    rw [natBle_eq_false_iff]; omega
  rw [h1, h2]; cases rest <;> rfl

lemma bwdLookup_cons_self {j : ℕ} {rem bc bs : ℤ} {rest : BwdList} :
    bwdLookup j (.cons j rem bc bs rest) = (bc, bs) := by
  unfold bwdLookup
  simp [Nat.beq_refl]

lemma bwdEvalSum_cons_of_all_gt {j : ℕ} {rem bc bs : ℤ} {restBwd : BwdList} (v : Vec) :
    ∀ {sub : List ℕ}, (∀ m ∈ sub, j < m) →
      bwdEvalSum (.cons j rem bc bs restBwd) v sub = bwdEvalSum restBwd v sub
  | [], _ => rfl
  | m :: ms, hgt => by
    simp only [bwdEvalSum, bwdLookup_cons_gt (hgt m (by simp))]
    rw [bwdEvalSum_cons_of_all_gt v fun x hx => hgt x (List.mem_cons_of_mem m hx)]

lemma sumMovesBwd_buildMoves (spec : ScoreSpec) (bwd : BwdList) (j : ℕ) :
    ∀ (ms : List ℕ) (bcAcc bsAcc : ℤ),
      sumMovesBwd bwd bcAcc bsAcc (buildMoves spec false j ms) =
        (bcAcc + (ms.map fun i => (bwdLookup (j + 2 ^ i) bwd).1).sum,
         bsAcc + (ms.map fun i => (bwdLookup (j + 2 ^ i) bwd).2 +
           (bwdLookup (j + 2 ^ i) bwd).1 * moveWeight spec false j i).sum)
  | [], bcAcc, bsAcc => by simp [sumMovesBwd, buildMoves]
  | i :: is, bcAcc, bsAcc => by
    simp only [buildMoves, sumMovesBwd, List.map_cons, List.sum_cons]
    rw [sumMovesBwd_buildMoves spec bwd j is]
    ext <;> (simp only [Int.add_def, Int.mul_def]; ring)

/-- **Soundness of `buildBwd`**: for any strictly increasing, move-closed ideal list `sub` and any
    `Vec` `v` supported in `sub`, `(vecPlace spec false sub v full).2` equals `bwdEvalSum (buildBwd full (buildTrans spec sub)) v sub`! -/
theorem buildBwd_sound (spec : ScoreSpec) (full : ℕ) :
    ∀ (sub : List ℕ),
      sub.Pairwise (· < ·) →
      (∀ j ∈ sub, ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ sub) →
      ∀ (v : Vec), (∀ m, m ∉ sub → v m = (0, 0)) →
        (vecPlace spec false sub v full).2 =
          bwdEvalSum (buildBwd full (buildTrans spec sub)) v sub := by
  intro sub
  induction sub with
  | nil =>
    intro _ _ v hv
    simp only [vecPlace, List.foldl_nil, bwdEvalSum]
    rw [hv full (by simp)]
  | cons j rest ih =>
    intro hpw hclosed v hv
    have hps := List.pairwise_cons.mp hpw
    have hmoves_rest : ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ rest := fun i hi => by
      rcases List.mem_cons.mp (hclosed j (by simp) i hi) with heq | hm
      · have := Nat.two_pow_pos i; omega
      · exact hm
    have hclosed_rest : ∀ x ∈ rest, ∀ i ∈ validMoves spec.p x, x + 2 ^ i ∈ rest := fun x hx i hi => by
      rcases List.mem_cons.mp (hclosed x (by simp [hx]) i hi) with heq | hm
      · have := hps.1 x hx; have := Nat.two_pow_pos i; omega
      · exact hm
    -- Split `v = vecAddAt j c b vRest` where `vRest` is supported in `rest`.
    set c := (v j).1
    set b := (v j).2
    let vRest : Vec := fun m => if m = j then (0, 0) else v m
    have hvRest_sup : ∀ m, m ∉ rest → vRest m = (0, 0) := fun m hm => by
      dsimp only [vRest]; split_ifs with hmj
      · rfl
      · exact hv m (by simp [hmj, hm])
    have hv_eq : v = vecAddAt j c b vRest := by
      ext m <;> (dsimp only [vecAddAt, vRest, c, b]; split_ifs with h <;> simp [h])
    let restBwd := buildBwd full (buildTrans spec rest)
    have hIH_rest := ih hps.2 hclosed_rest
    -- Helper: fold of `vecAddAt (j + 2^i)` under `vecPlace rest · full`:
    have hfold_place : ∀ (ms : List ℕ) (u : Vec),
        (∀ i ∈ ms, j + 2 ^ i ∈ rest) → (∀ m, m ∉ rest → u m = (0, 0)) →
        (vecPlace spec false rest
          (ms.foldl (fun a i => vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) a) u)
          full).2 =
        (ms.map fun i => (bwdLookup (j + 2 ^ i) restBwd).1 * (b + c * moveWeight spec false j i) +
          (bwdLookup (j + 2 ^ i) restBwd).2 * c).sum + bwdEvalSum restBwd u rest := by
      intro ms
      induction ms with
      | nil =>
        intro u _ hu; simp only [List.foldl_nil, List.map_nil, List.sum_nil, zero_add]
        exact hIH_rest u hu
      | cons i is ihi =>
        intro u hms hu
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hi_mem : j + 2 ^ i ∈ rest := hms i (by simp)
        have hu'_sup : ∀ m, m ∉ rest →
            vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) u m = (0, 0) := fun m hm => by
          have hne : m ≠ j + 2 ^ i := fun h => hm (h ▸ hi_mem)
          simp [vecAddAt, hne, hu m hm]
        rw [ihi _ (fun x hx => hms x (List.mem_cons_of_mem i hx)) hu'_sup,
          bwdEvalSum_vecAddAt_mem restBwd _ _ u hps.2 hi_mem]
        ring
    simp only [vecPlace, List.foldl_cons, buildTrans, buildBwd]
    have hpo : vecPlaceOne spec false j v =
        vecAddAt j c b
          ((validMoves spec.p j).foldl
            (fun a i => vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) a) vRest) := by
      unfold vecPlaceOne
      have hfold_comm : ∀ (ms : List ℕ) (u : Vec),
          ms.foldl (fun a i => vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) a) (vecAddAt j c b u) =
          vecAddAt j c b (ms.foldl (fun a i => vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) a) u) := by
        intro ms; induction ms with
        | nil => intro _; rfl
        | cons i is ihi =>
          intro u; simp only [List.foldl_cons]
          have hsw : vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) (vecAddAt j c b u) =
              vecAddAt j c b (vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) u) := by
            ext m <;> (
              unfold vecAddAt
              have hne : j ≠ j + 2 ^ i := by have := Nat.two_pow_pos i; omega
              split_ifs <;> first | rfl | omega)
          rw [hsw, ihi]
      change (validMoves spec.p j).foldl
        (fun a i => vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) a) v = _
      rw [hv_eq, hfold_comm]
    rw [hpo]
    cases hjf : Nat.beq j full
    · have hne : j ≠ full := natBeq_eq_false_iff.mp hjf
      change (vecPlace spec false rest (vecAddAt j c b _) full).2 = _
      rw [vecPlace_vecAddAt_lt spec false rest _ _ _ hps.1]
      have hne' : full ≠ j := hne.symm
      simp only [vecAddAt, hne', ↓reduceIte]
      rw [hfold_place (validMoves spec.p j) vRest hmoves_rest hvRest_sup]
      simp only [bwdEvalSum, bwdLookup_cons_self]
      rw [bwdEvalSum_cons_of_all_gt v hps.1]
      have hrest_v : bwdEvalSum restBwd vRest rest = bwdEvalSum restBwd v rest := by
        have hcongr : ∀ (l : List ℕ), j ∉ l → bwdEvalSum restBwd vRest l = bwdEvalSum restBwd v l := by
          intro l; induction l with
          | nil => intro _; rfl
          | cons m ms ihm =>
            intro hnot
            have hmj : m ≠ j := fun h => hnot (by simp [h])
            simp only [bwdEvalSum, vRest, hmj, ↓reduceIte]
            rw [ihm fun h => hnot (List.mem_cons_of_mem m h)]
        exact hcongr rest fun h => lt_irrefl j (hps.1 j h)
      rw [hrest_v]
      have hsm := sumMovesBwd_buildMoves spec restBwd j (validMoves spec.p j) 0 0
      change _ = (sumMovesBwd restBwd 0 0 (buildMoves spec false j (validMoves spec.p j))).1 * b +
        (sumMovesBwd restBwd 0 0 (buildMoves spec false j (validMoves spec.p j))).2 * c + _
      rw [hsm]
      simp only [zero_add]
      have hlin : ∀ ms : List ℕ,
          (ms.map fun i => (bwdLookup (j + 2 ^ i) restBwd).1 * (b + c * moveWeight spec false j i) +
            (bwdLookup (j + 2 ^ i) restBwd).2 * c).sum =
          (ms.map fun i => (bwdLookup (j + 2 ^ i) restBwd).1).sum * b +
          (ms.map fun i => (bwdLookup (j + 2 ^ i) restBwd).2 +
            (bwdLookup (j + 2 ^ i) restBwd).1 * moveWeight spec false j i).sum * c := by
        intro ms; induction ms with
        | nil => simp
        | cons i is ihi => simp only [List.map_cons, List.sum_cons]; rw [ihi]; ring
      rw [hlin]
    · have hjeq : j = full := Nat.beq_eq.mp hjf
      subst hjeq
      -- Every `x ∈ rest` satisfies `j < x`, so `vecPlace rest _ j` is unchanged AND `restBwd` gives `0`!
      change (vecPlace spec false rest _ j).2 = _
      rw [vecPlace_eq_of_lt spec false rest _ hps.1]
      have hfold_j : ∀ (ms : List ℕ) (u : Vec),
          (ms.foldl (fun a i => vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) a) u) j = u j := by
        intro ms; induction ms with
        | nil => intro _; rfl
        | cons i is ihi =>
          intro u; simp only [List.foldl_cons, ihi]
          have hne : j ≠ j + 2 ^ i := by have := Nat.two_pow_pos i; omega
          unfold vecAddAt; simp
      dsimp only [bwdEvalSum, bwdLookup]
      simp only [Nat.beq_refl, one_mul, zero_mul, add_zero]
      rw [show (vecAddAt j c b
        (List.foldl (fun a i => vecAddAt (j + 2 ^ i) c (b + c * moveWeight spec false j i) a)
          vRest (validMoves spec.p j)) j).2 = b by
        simp only [vecAddAt, ↓reduceIte]; rw [hfold_j]; simp [vRest, b]]
      rw [bwdEvalSum_cons_of_all_gt v hps.1]
      -- Show `bwdEvalSum restBwd v rest = 0` since `j < x` for every `x ∈ rest`!
      have hzero_bwd : ∀ (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, j < x) →
          (∀ x ∈ l, ∀ i ∈ validMoves spec.p x, x + 2 ^ i ∈ l) →
          ∀ x ∈ l, bwdLookup x (buildBwd j (buildTrans spec l)) = (0, 0) := by
        intro l; induction l with
        | nil => intro _ _ _ _ h; simp at h
        | cons y ys ihy =>
          intro hpw' hgt' hcl'
          have hps' := List.pairwise_cons.mp hpw'
          have hcl_ys : ∀ x ∈ ys, ∀ i ∈ validMoves spec.p x, x + 2 ^ i ∈ ys := fun x hx i hi => by
            rcases List.mem_cons.mp (hcl' x (by simp [hx]) i hi) with heq | hm
            · have := hps'.1 x hx; have := Nat.two_pow_pos i; omega
            · exact hm
          have hIH_ys := ihy hps'.2 (fun x hx => hgt' x (List.mem_cons_of_mem y hx)) hcl_ys
          have hne_yj : Nat.beq y j = false :=
            natBeq_eq_false_iff.mpr (ne_of_gt (hgt' y (by simp)))
          have hmoves_ys : ∀ i ∈ validMoves spec.p y, y + 2 ^ i ∈ ys := fun i hi => by
            rcases List.mem_cons.mp (hcl' y (by simp) i hi) with heq | hm
            · have := Nat.two_pow_pos i; omega
            · exact hm
          have hsm0 : sumMovesBwd (buildBwd j (buildTrans spec ys)) 0 0
              (buildMoves spec false y (validMoves spec.p y)) = (0, 0) := by
            rw [sumMovesBwd_buildMoves]
            have hm1 : ∀ ms : List ℕ, (∀ i ∈ ms, y + 2 ^ i ∈ ys) →
                (ms.map fun i => (bwdLookup (y + 2 ^ i) (buildBwd j (buildTrans spec ys))).1).sum = 0 ∧
                (ms.map fun i => (bwdLookup (y + 2 ^ i) (buildBwd j (buildTrans spec ys))).2 +
                  (bwdLookup (y + 2 ^ i) (buildBwd j (buildTrans spec ys))).1 * moveWeight spec false y i).sum = 0 := by
              intro ms; induction ms with
              | nil => intro _; simp
              | cons i is ihi =>
                intro hms
                have h0 := hIH_ys (y + 2 ^ i) (hms i (by simp))
                have hrest := ihi fun x hx => hms x (List.mem_cons_of_mem i hx)
                simp [h0, hrest]
            have h0 := hm1 (validMoves spec.p y) hmoves_ys
            simp [h0.1, h0.2]
          intro x hx
          simp only [buildTrans, buildBwd, hne_yj]
          rcases List.mem_cons.mp hx with rfl | hxs
          · rw [bwdLookup_cons_self, hsm0]
          · rw [bwdLookup_cons_gt (hps'.1 x hxs)]; exact hIH_ys x hxs
      have hrest0 : ∀ l : List ℕ, (∀ x ∈ l, bwdLookup x restBwd = (0, 0)) →
          bwdEvalSum restBwd v l = 0 := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons x xs ihx =>
          intro h0
          simp only [bwdEvalSum, h0 x (by simp), zero_mul, add_zero]
          rw [zero_add]; exact ihx fun y hy => h0 y (List.mem_cons_of_mem x hy)
      rw [hrest0 rest (hzero_bwd rest hps.2 hps.1 hclosed_rest), add_zero]

/-- Lockstep soundness for `dotBwdFilter`: evaluates `acc + bwdEvalSum (buildBwd full (buildTrans spec sub)) (vecShift spec (vecFilter w req (svecEval v))) sub`. -/
lemma dotBwdFilter_sound (spec : ScoreSpec) (full w req : ℕ) :
    ∀ (sub : List ℕ) (v : SVec) (acc : ℤ),
      sub.Pairwise (· < ·) →
      SVecSorted v → SVecSupport sub v →
      dotBwdFilter w req (buildBwd full (buildTrans spec sub)) v acc =
        acc + bwdEvalSum (buildBwd full (buildTrans spec sub))
          (vecShift spec (vecFilter w req (svecEval v))) sub := by
  intro sub
  induction sub with
  | nil =>
    intro v acc _ _ hv_sup
    have hv : v = .nil := by
      cases v with
      | nil => rfl
      | cons j _ _ _ => exact False.elim (by simpa using hv_sup j (by simp [SVec.keys]))
    subst hv; simp [buildTrans, buildBwd, dotBwdFilter, bwdEvalSum]
  | cons j rest ih =>
    intro v acc hpw hvs hv_sup
    have hps := List.pairwise_cons.mp hpw
    set restBwd := buildBwd full (buildTrans spec rest)
    set bwdPair : ℤ × ℤ :=
      match Nat.beq j full with
      | true => (1, 0)
      | false => sumMovesBwd restBwd 0 0 (buildMoves spec false j (validMoves spec.p j))
    have hbwd_eq : buildBwd full (buildTrans spec (j :: rest)) =
        .cons j (remainingRank spec j) bwdPair.1 bwdPair.2 restBwd := by
      simp only [buildTrans, buildBwd, bwdPair]
      cases Nat.beq j full <;> rfl
    rw [hbwd_eq]
    cases v with
    | nil =>
      have h0 : bwdEvalSum restBwd (vecShift spec (vecFilter w req (svecEval .nil))) rest = 0 := by
        have hzero : vecShift spec (vecFilter w req (svecEval .nil)) = vecZero := by
          ext m <;> simp [vecShift, vecFilter, svecEval, svecLookup, vecZero]
        rw [hzero, bwdEvalSum_vecZero]
      simp only [dotBwdFilter, bwdEvalSum, bwdLookup_cons_self]
      rw [bwdEvalSum_cons_of_all_gt _ hps.1, h0]
      simp [vecShift, vecFilter, svecEval, svecLookup]
    | cons jv c b vrest =>
      have hvs' := List.pairwise_cons.mp hvs
      have hjv_mem := hv_sup jv (by simp [SVec.keys])
      rcases List.mem_cons.mp hjv_mem with hjeq | hjv_rest
      · subst hjeq
        have hvrest_sup : SVecSupport rest vrest := fun m hm => by
          rcases List.mem_cons.mp (hv_sup m (by simp [SVec.keys, hm])) with rfl | hm'
          · exact absurd (hvs'.1 m hm) (lt_irrefl _)
          · exact hm'
        have htail_eval : bwdEvalSum restBwd
            (vecShift spec (vecFilter w req (svecEval (.cons jv c b vrest)))) rest =
            bwdEvalSum restBwd (vecShift spec (vecFilter w req (svecEval vrest))) rest := by
          have hcongr : ∀ l : List ℕ, jv ∉ l →
              bwdEvalSum restBwd (vecShift spec (vecFilter w req (svecEval (.cons jv c b vrest)))) l =
              bwdEvalSum restBwd (vecShift spec (vecFilter w req (svecEval vrest))) l := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons m ms ihm =>
              intro hnot
              have hne : m ≠ jv := fun h => hnot (by simp [h])
              have hev : svecEval (.cons jv c b vrest) m = svecEval vrest m := by
                rw [svecEval_cons_eq_vecAddAt hvs]; simp [vecAddAt, hne]
              simp only [bwdEvalSum, vecShift, vecFilter, hev]
              rw [ihm fun h => hnot (List.mem_cons_of_mem m h)]
          exact hcongr rest fun h => lt_irrefl jv (hps.1 jv h)
        have hjv_eval : svecEval (.cons jv c b vrest) jv = (c, b) := by
          rw [svecEval_cons_eq_vecAddAt hvs]
          have h0 : svecEval vrest jv = (0, 0) := svecLookup_eq_zero_of_all_gt hvs'.1
          simp [vecAddAt, h0]
        simp only [dotBwdFilter, Nat.beq_refl]
        rw [ih vrest _ hps.2 hvs'.2 hvrest_sup]
        simp only [bwdEvalSum, bwdLookup_cons_self]
        rw [bwdEvalSum_cons_of_all_gt _ hps.1, htail_eval]
        cases hsub : submask w req jv
        · simp only [vecShift, vecFilter, hsub, Bool.false_eq_true, ↓reduceIte,
            mul_zero, zero_mul, add_zero, zero_add]
        · have hne0 : (vecShift spec (vecFilter w req (svecEval (.cons jv c b vrest))) jv) =
              (c, b + c * remainingRank spec jv) := by
            simp only [vecShift, vecFilter, hsub, hjv_eval, ↓reduceIte]
          rw [hne0]
          dsimp only
          cases hz : intIsZero (remainingRank spec jv)
          · simp only [Int.add_def, Int.mul_def]; ring
          · have hr0 : remainingRank spec jv = 0 := (intIsZero_iff _).mp hz
            rw [hr0]; simp only [Int.add_def, Int.mul_def]; ring
      · have hlt : j < jv := hps.1 jv hjv_rest
        have hv_sup_rest : SVecSupport rest (.cons jv c b vrest) := fun m hm => by
          rcases List.mem_cons.mp (hv_sup m hm) with rfl | hm'
          · rcases List.mem_cons.mp hm with rfl | htl
            · omega
            · exact absurd (hvs'.1 m htl) (by omega)
          · exact hm'
        have hne_jjv : Nat.beq j jv = false := natBeq_eq_false_iff.mpr (ne_of_lt hlt)
        simp only [dotBwdFilter, hne_jjv]
        rw [ih (.cons jv c b vrest) acc hps.2 hvs hv_sup_rest]
        simp only [bwdEvalSum, bwdLookup_cons_self]
        rw [bwdEvalSum_cons_of_all_gt _ hps.1]
        have hj0 : svecEval (.cons jv c b vrest) j = (0, 0) :=
          svecLookup_eq_zero_of_lt hlt
        simp [vecShift, vecFilter, hj0]

/-- Corollary: `dotBwdFilter` computes `(KOp spec its (vecFilter w req (svecEval v)) full).2`. -/
theorem dotBwdFilter_eq_KOp (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    (req : ℕ) {v : SVec} (hsort : SVecSorted v) (hsup : SVecSupport (ideals spec.p) v) :
    dotBwdFilter spec.p.length req (buildBwd (fullMask spec.p.length) (buildTrans spec (ideals spec.p))) v 0 =
      (KOp spec (ideals spec.p) (vecFilter spec.p.length req (svecEval v)) (fullMask spec.p.length)).2 := by
  have hids := ideals_pairwise_and_mem hvalid
  have hclosed : ∀ j ∈ ideals spec.p, ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ ideals spec.p := by
    intro j hj i hi
    rw [hids.2] at hj ⊢
    exact isMaskIdeal_add_validMove hj hi
  rw [dotBwdFilter_sound spec (fullMask spec.p.length) spec.p.length req (ideals spec.p) v 0
      hids.1 hsort hsup, zero_add]
  symm
  unfold KOp
  refine buildBwd_sound spec (fullMask spec.p.length) (ideals spec.p) hids.1 hclosed _ fun m hm => ?_
  have hv0 : svecEval v m = (0, 0) := by
    by_contra hne
    -- If `svecLookup m v ≠ (0, 0)`, then `m ∈ v.keys`, hence `m ∈ ideals spec.p`!
    have hmem : m ∈ v.keys := by
      clear hm hsup hsort
      induction v with
      | nil => exact (hne rfl).elim
      | cons j c b tl ihtl =>
        simp only [SVec.keys, List.mem_cons]
        by_cases hjm : j = m
        · exact Or.inl hjm.symm
        · right; apply ihtl
          unfold svecEval svecLookup at hne
          have h1 : Nat.beq j m = false := natBeq_eq_false_iff.mpr hjm
          simp only [h1] at hne
          cases h2 : Nat.ble (Nat.succ m) j
          · simp only [h2] at hne; exact hne
          · simp [h2] at hne
    exact hm (hsup m hmem)
  simp [vecShift, vecFilter, hv0]

/-! ## 2. Chain Fold & `checkChainsDFS` Soundness -/

/-- Exact chain-fold operator applying `M ↦ KOp spec its (vecFilter w M ·)` over a list of masks. -/
def chainFold (spec : ScoreSpec) (its : List ℕ) (v : Vec) (ms : List ℕ) : Vec :=
  ms.foldl (fun acc M => KOp spec its (vecFilter spec.p.length M acc)) v

/-- Helper: `validMoves spec.p (fullMask spec.p.length) = []`. -/
lemma validMoves_fullMask (p : List ℕ) : validMoves p (fullMask p.length) = [] := by
  unfold validMoves
  rw [List.filter_eq_nil_iff]
  intro i hi
  have hlt : i < p.length := List.mem_range.mp hi
  simp [hasBit_fullMask, hlt]

/-- Helper: `vecFilter w (fullMask w) v` is supported on `{fullMask w}` (if `v` is supported on ideals). -/
lemma KOp_vecFilter_fullMask_apply (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    (v : Vec) (hv_sup : ∀ m, m ∉ ideals spec.p → v m = (0, 0)) :
    KOp spec (ideals spec.p) (vecFilter spec.p.length (fullMask spec.p.length) v) =
      vecFilter spec.p.length (fullMask spec.p.length) v := by
  have hids := ideals_pairwise_and_mem hvalid
  -- First show `vecFilter w (fullMask w) v` vanishes on every `m ≠ fullMask w`!
  have hvan : ∀ m, m ≠ fullMask spec.p.length →
      vecFilter spec.p.length (fullMask spec.p.length) v m = (0, 0) := by
    intro m hne
    by_cases hm : m ∈ ideals spec.p
    · have hid := (hids.2 m).mp hm
      have hsub_f : submask spec.p.length (fullMask spec.p.length) m = false := by
        cases hs : submask spec.p.length (fullMask spec.p.length) m
        · rfl
        · exfalso
          apply hne
          apply Nat.eq_of_testBit_eq; intro k
          rw [← hasBit_eq_testBit, ← hasBit_eq_testBit]
          by_cases hk : k < spec.p.length
          · have hf : hasBit (fullMask spec.p.length) k = true := by rw [hasBit_fullMask]; simp [hk]
            rw [hf, (submask_iff _ _ _).mp hs k hk hf]
          · have hf : hasBit (fullMask spec.p.length) k = false := by rw [hasBit_fullMask]; simp [hk]
            have hm0 : hasBit m k = false := by
              cases hmk : hasBit m k
              · rfl
              · exact (hk (hid.1 k hmk)).elim
            rw [hf, hm0]
      simp [vecFilter, hsub_f]
    · simp [vecFilter, hv_sup m hm]
  -- Next show `vecShift` leaves it unchanged (since `remainingRank spec full = 0`)!
  have hsh : vecShift spec (vecFilter spec.p.length (fullMask spec.p.length) v) =
      vecFilter spec.p.length (fullMask spec.p.length) v := by
    ext m
    · rfl
    · by_cases hm : m = fullMask spec.p.length
      · subst hm; simp [vecShift, remainingRank_fullMask]
      · simp [vecShift, hvan m hm]
  unfold KOp; rw [hsh]
  -- Finally show `vecPlace` leaves any vector vanishing away from `fullMask` unchanged!
  have hplace_id : ∀ (l : List ℕ) (u : Vec), (∀ m, m ≠ fullMask spec.p.length → u m = (0, 0)) →
      vecPlace spec false l u = u := by
    intro l
    induction l with
    | nil => intro u _; rfl
    | cons j rest ihr =>
      intro u hu
      simp only [vecPlace, List.foldl_cons]
      have hone : vecPlaceOne spec false j u = u := by
        unfold vecPlaceOne
        by_cases hj : j = fullMask spec.p.length
        · subst hj; rw [validMoves_fullMask]; rfl
        · rw [hu j hj]
          have h0 : ∀ (ms : List ℕ) (a : Vec),
              ms.foldl (fun acc i => vecAddAt (j + 2 ^ i) 0 (0 + 0 * moveWeight spec false j i) acc) a = a := by
            intro ms; induction ms with
            | nil => intro _; rfl
            | cons i is ihi =>
              intro a; simp only [List.foldl_cons, zero_mul, add_zero]
              have : vecAddAt (j + 2 ^ i) 0 0 a = a := by ext m <;> (unfold vecAddAt; split_ifs <;> simp)
              rw [this]; simpa only [zero_mul, add_zero] using ihi a
          exact h0 _ _
      rw [hone]; exact ihr u hu
  exact hplace_id (ideals spec.p) _ hvan

lemma KOp_preserves_support (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    {v : Vec} (hv : ∀ m, m ∉ ideals spec.p → v m = (0, 0)) :
    ∀ m, m ∉ ideals spec.p → KOp spec (ideals spec.p) v m = (0, 0) := by
  have hids := ideals_pairwise_and_mem hvalid
  have hclosed : ∀ j ∈ ideals spec.p, ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ ideals spec.p := fun j hj i hi => by
    rw [hids.2] at hj ⊢; exact isMaskIdeal_add_validMove hj hi
  have hsh : ∀ m, m ∉ ideals spec.p → vecShift spec v m = (0, 0) := fun m hm => by
    simp [vecShift, hv m hm]
  have hpl : ∀ (l : List ℕ) (u : Vec), (∀ j ∈ l, j ∈ ideals spec.p) →
      (∀ m, m ∉ ideals spec.p → u m = (0, 0)) →
      ∀ m, m ∉ ideals spec.p → vecPlace spec false l u m = (0, 0) := by
    intro l; induction l with
    | nil => intro u _ hu; exact hu
    | cons j rest ihr =>
      intro u hl hu
      simp only [vecPlace, List.foldl_cons]
      refine ihr _ (fun x hx => hl x (List.mem_cons_of_mem j hx)) ?_
      intro m hm
      unfold vecPlaceOne
      have hfold : ∀ (ms : List ℕ) (a : Vec), (∀ i ∈ ms, j + 2 ^ i ∈ ideals spec.p) →
          a m = (0, 0) →
          (ms.foldl (fun acc i => vecAddAt (j + 2 ^ i) (u j).1 ((u j).2 + (u j).1 * moveWeight spec false j i) acc) a) m = (0, 0) := by
        intro ms; induction ms with
        | nil => intro a _ ha; exact ha
        | cons i is ihi =>
          intro a hms ha
          simp only [List.foldl_cons]
          refine ihi _ (fun x hx => hms x (List.mem_cons_of_mem i hx)) ?_
          have hne : m ≠ j + 2 ^ i := fun h => hm (h ▸ hms i (by simp))
          simp [vecAddAt, hne, ha]
      exact hfold (validMoves spec.p j) u (fun i hi => hclosed j (hl j (by simp)) i hi) (hu m hm)
  exact hpl (ideals spec.p) (vecShift spec v) (fun _ h => h) hsh

lemma chainFold_fullMask_const (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    (v : Vec) (hv : ∀ m, m ∉ ideals spec.p → v m = (0, 0)) :
    ∀ (ms : List ℕ), (∀ M ∈ ms, M = fullMask spec.p.length) →
      (chainFold spec (ideals spec.p) v ms (fullMask spec.p.length)).2 =
        (v (fullMask spec.p.length)).2 := by
  intro ms
  induction ms generalizing v with
  | nil => intro _; rfl
  | cons M rest ihr =>
    intro hM
    have hMeq : M = fullMask spec.p.length := hM M (by simp)
    subst hMeq
    simp only [chainFold, List.foldl_cons]
    rw [KOp_vecFilter_fullMask_apply spec hvalid v hv]
    have hv' : ∀ m, m ∉ ideals spec.p → vecFilter spec.p.length (fullMask spec.p.length) v m = (0, 0) :=
      fun m hm => by simp [vecFilter, hv m hm]
    have hrest_eq := ihr _ hv' (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    dsimp only [chainFold] at hrest_eq
    rw [hrest_eq]
    simp [vecFilter, submask_refl]

lemma eq_fullMask_of_submask_ideal {p : List ℕ} {M : ℕ}
    (hvalid : ∀ i : ℕ, i < p.length → ∀ k : ℕ, hasBit (getNat p i) k = true → k < i)
    (hM : M ∈ ideals p) (hsub : submask p.length (fullMask p.length) M = true) :
    M = fullMask p.length := by
  have hid := ((ideals_pairwise_and_mem hvalid).2 M).mp hM
  apply Nat.eq_of_testBit_eq; intro k
  rw [← hasBit_eq_testBit, ← hasBit_eq_testBit]
  by_cases hk : k < p.length
  · have hf : hasBit (fullMask p.length) k = true := by rw [hasBit_fullMask]; simp [hk]
    rw [hf, (submask_iff _ _ _).mp hsub k hk hf]
  · have hf : hasBit (fullMask p.length) k = false := by rw [hasBit_fullMask]; simp [hk]
    have hm0 : hasBit M k = false := by
      cases hmk : hasBit M k
      · rfl
      · exact (hk (hid.1 k hmk)).elim
    rw [hf, hm0]

lemma checkFiberSign_iff (strictOk : Bool) (sc : ℤ) :
    checkFiberSign strictOk sc = true ↔ (if strictOk then 0 ≤ sc else 0 < sc) := by
  cases strictOk <;> simp [checkFiberSign, intNonneg_iff, intPos_iff]

lemma checkLastMasks_sound (w curMask : ℕ) (bwd : BwdList) (v : SVec) (strictOk : Bool) :
    ∀ (ms : List ℕ),
      checkLastMasks w curMask bwd v strictOk ms = true →
      ∀ M ∈ ms, submask w curMask M = true →
        checkFiberSign strictOk (dotBwdFilter w M bwd v 0) = true
  | [], _, _, hM, _ => by simp at hM
  | M0 :: rest, hok, M, hM, hsub => by
    unfold checkLastMasks at hok
    rcases List.mem_cons.mp hM with rfl | hMr
    · simp only [hsub] at hok
      cases hck : checkFiberSign strictOk (dotBwdFilter w M bwd v 0)
      · rw [hck] at hok; simp at hok
      · rfl
    · cases hs0 : submask w curMask M0
      · rw [hs0] at hok; exact checkLastMasks_sound w curMask bwd v strictOk rest hok M hMr hsub
      · rw [hs0] at hok
        cases hck : checkFiberSign strictOk (dotBwdFilter w M0 bwd v 0)
        · rw [hck] at hok; simp at hok
        · rw [hck] at hok; exact checkLastMasks_sound w curMask bwd v strictOk rest hok M hMr hsub

/-- **Main DFS soundness**: `checkChainsDFS = true` certifies that EVERY nondecreasing chain
    `Ms` of ideals of length `rem` starting above `curMask` produces a fiber score satisfying
    `checkFiberSign strictOk`! -/
theorem checkChainsDFS_sound (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    (strictOk : Bool) :
    ∀ (rem : ℕ) (curMask : ℕ) (v : SVec),
      SVecSorted v → SVecSupport (ideals spec.p) v →
      checkChainsDFS spec.p.length (fullMask spec.p.length) (ideals spec.p)
        (buildTrans spec (ideals spec.p))
        (buildBwd (fullMask spec.p.length) (buildTrans spec (ideals spec.p)))
        strictOk rem curMask v = true →
      ∀ (Ms : List ℕ),
        Ms.length = rem →
        (∀ M ∈ Ms, M ∈ ideals spec.p) →
        List.IsChain (fun a b => submask spec.p.length a b = true) (curMask :: Ms) →
        checkFiberSign strictOk
          (chainFold spec (ideals spec.p) (svecEval v) Ms (fullMask spec.p.length)).2 = true := by
  intro rem
  induction rem with
  | zero =>
    intro curMask v _ _ hok Ms hlen _ _
    cases Ms with
    | nil =>
      simp only [checkChainsDFS] at hok
      simpa [chainFold, svecGetScore_eq] using hok
    | cons _ _ => simp at hlen
  | succ rem' ih =>
    intro curMask v hsort hsup hok Ms hlen hmem hchain
    cases Ms with
    | nil => simp at hlen
    | cons M rest =>
      have hM_mem : M ∈ ideals spec.p := hmem M (by simp)
      have hrest_mem : ∀ x ∈ rest, x ∈ ideals spec.p := fun x hx => hmem x (List.mem_cons_of_mem M hx)
      rcases List.isChain_cons_cons.mp hchain with ⟨hsub, hchain'⟩
      cases rem' with
      | zero =>
        cases rest with
        | nil =>
          simp only [checkChainsDFS] at hok
          have hck := checkLastMasks_sound spec.p.length curMask _ v strictOk (ideals spec.p) hok M hM_mem hsub
          rw [dotBwdFilter_eq_KOp spec hvalid M hsort hsup] at hck
          simpa [chainFold] using hck
        | cons _ _ => simp at hlen
      | succ r2 =>
        simp only [checkChainsDFS] at hok
        -- Extract that `M ∈ ideals spec.p` passed in `checkChainsLoop`!
        have hloop : ∀ (go : ℕ → SVec → Bool) (cand : List ℕ),
            checkChainsLoop spec.p.length (fullMask spec.p.length)
              (buildTrans spec (ideals spec.p)) strictOk curMask v go cand = true →
            M ∈ cand →
            (match Nat.beq M (fullMask spec.p.length) with
             | true => checkFiberSign strictOk (svecGetScore (fullMask spec.p.length) v)
             | false =>
               let v' := svecAdvanceKLockstep (buildTrans spec (ideals spec.p))
                 (svecFilter spec.p.length M v) .nil
               go M v') = true := by
          intro go cand
          induction cand with
          | nil => intro _ hm; simp at hm
          | cons c cs ihc =>
            intro hl hm
            unfold checkChainsLoop at hl
            rcases List.mem_cons.mp hm with rfl | hcs
            · dsimp only [checkChainsLoop] at hl
              rw [hsub] at hl; dsimp only at hl
              split at hl
              · assumption
              · contradiction
            · cases hs0 : submask spec.p.length curMask c
              · dsimp only [checkChainsLoop] at hl
                rw [hs0] at hl; exact ihc hl hcs
              · dsimp only [checkChainsLoop] at hl
                rw [hs0] at hl; dsimp only at hl
                split at hl
                · exact ihc hl hcs
                · contradiction
        have hM_ok := hloop
          (fun M v' => checkChainsDFS spec.p.length (fullMask spec.p.length) (ideals spec.p)
            (buildTrans spec (ideals spec.p))
            (buildBwd (fullMask spec.p.length) (buildTrans spec (ideals spec.p)))
            strictOk (r2 + 1) M v')
          (ideals spec.p) hok hM_mem
        have hv_sup_vec : ∀ m, m ∉ ideals spec.p → svecEval v m = (0, 0) := fun m hm => by
          by_contra hne
          have hmem_k : m ∈ v.keys := by
            clear hm hsup hsort hok hloop hM_ok
            induction v with
            | nil => exact (hne rfl).elim
            | cons j c b tl ihtl =>
              simp only [SVec.keys, List.mem_cons]
              by_cases hjm : j = m
              · exact Or.inl hjm.symm
              · right; apply ihtl
                unfold svecEval svecLookup at hne
                have h1 : Nat.beq j m = false := natBeq_eq_false_iff.mpr hjm
                simp only [h1] at hne
                cases h2 : Nat.ble (Nat.succ m) j
                · rw [h2] at hne; exact hne
                · simp [h2] at hne
          exact hm (hsup m hmem_k)
        cases hMf : Nat.beq M (fullMask spec.p.length)
        · simp only [hMf] at hM_ok
          have hids := ideals_pairwise_and_mem hvalid
          have hclosed : ∀ j ∈ ideals spec.p, ∀ i ∈ validMoves spec.p j, j + 2 ^ i ∈ ideals spec.p :=
            fun j hj i hi => by rw [hids.2] at hj ⊢; exact isMaskIdeal_add_validMove hj hi
          have hf_sort := svecFilter_sorted spec.p.length M hsort
          have hf_sup : SVecSupport (ideals spec.p) (svecFilter spec.p.length M v) :=
            fun m hm => List.mem_of_mem_filter (svecFilter_support spec.p.length M hsup m hm)
          have hk_sound := svecAdvanceKLockstep_sound spec (ideals spec.p)
            (orig := svecFilter spec.p.length M v) (cur := .nil) hids.1 hclosed
            hf_sort hf_sup (by simp [SVecSorted, SVec.keys]) (fun _ h => by simp [SVec.keys] at h)
          have hk_eval : svecEval (svecAdvanceKLockstep (buildTrans spec (ideals spec.p))
              (svecFilter spec.p.length M v) .nil) =
              KOp spec (ideals spec.p) (vecFilter spec.p.length M (svecEval v)) := by
            rw [hk_sound.2.2, svecEval_nil, vecAdd_zero_right, svecEval_svecFilter spec.p.length M hsort]
            rfl
          have hres := ih M _ hk_sound.1 hk_sound.2.1 hM_ok rest (by simpa using hlen) hrest_mem hchain'
          rw [hk_eval] at hres
          simpa [chainFold] using hres
        · simp only [hMf, svecGetScore_eq] at hM_ok
          have hMeq : M = fullMask spec.p.length := Nat.beq_eq.mp hMf
          subst hMeq
          -- Every element of `rest` satisfies `fullMask ⊆ x` and `x ∈ ideals`, hence `x = fullMask`!
          have hall_full : ∀ (l : List ℕ), (∀ x ∈ l, x ∈ ideals spec.p) →
              List.IsChain (fun a b => submask spec.p.length a b = true) (fullMask spec.p.length :: l) →
              ∀ x ∈ l, x = fullMask spec.p.length := by
            intro l; induction l with
            | nil => intro _ _ _ h; simp at h
            | cons y ys ihy =>
              intro hly hcl
              rcases List.isChain_cons_cons.mp hcl with ⟨hsuby, hcl'⟩
              have hyeq : y = fullMask spec.p.length :=
                eq_fullMask_of_submask_ideal hvalid (hly y (by simp)) hsuby
              subst hyeq
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hxs
              · rfl
              · exact ihy (fun z hz => hly z (List.mem_cons_of_mem _ hz)) hcl' x hxs
          have hrest_full := hall_full rest hrest_mem hchain'
          have hM_all : ∀ x ∈ (fullMask spec.p.length :: rest), x = fullMask spec.p.length := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hxr
            · rfl
            · exact hrest_full x hxr
          rw [chainFold_fullMask_const spec hvalid (svecEval v) hv_sup_vec _ hM_all]
          exact hM_ok

/-! ## 3. Converting `applySteps` to `chainFold` -/

/-- Expand a deadline-step sequence `steps` starting at ideal `cur` into a length-`k` nondecreasing
  chain of ideals (padding the tail with `fullMask` once `cur = fullMask`). -/
def expandStepsToChain (cur : ℕ) : List (ℕ × ℕ) → ℕ → List ℕ
  | [], rem => List.replicate rem cur
  | (aMask, z) :: rest, rem =>
    List.replicate z cur ++ expandStepsToChain aMask rest (rem - z)

/-- Helper: `KOp` preserves support inside `{j | req ⊆ j}` (`vecFilter w req (KOp (vecFilter w req v)) = KOp (vecFilter w req v)`). -/
lemma vecFilter_KOp_vecFilter (spec : ScoreSpec) (req : ℕ) (v : Vec) :
    vecFilter spec.p.length req (KOp spec (ideals spec.p) (vecFilter spec.p.length req v)) =
      KOp spec (ideals spec.p) (vecFilter spec.p.length req v) := by
  have hsh : vecShift spec (vecFilter spec.p.length req v) =
      vecFilter spec.p.length req (vecShift spec (vecFilter spec.p.length req v)) := by
    ext m <;> (unfold vecShift vecFilter; split_ifs <;> simp_all)
  unfold KOp
  have hpl : ∀ (l : List ℕ) (u : Vec),
      (∀ m, submask spec.p.length req m = false → u m = (0, 0)) →
      ∀ m, submask spec.p.length req m = false → vecPlace spec false l u m = (0, 0) := by
    intro l; induction l with
    | nil => intro u hu; exact hu
    | cons j rest ihr =>
      intro u hu
      simp only [vecPlace, List.foldl_cons]
      refine ihr _ ?_
      intro m hm
      unfold vecPlaceOne
      by_cases hj : submask spec.p.length req j = false
      · rw [hu j hj]
        have h0 : ∀ (ms : List ℕ) (a : Vec), a m = (0, 0) →
            (ms.foldl (fun acc i => vecAddAt (j + 2 ^ i) 0 (0 + 0 * moveWeight spec false j i) acc) a) m = (0, 0) := by
          intro ms; induction ms with
          | nil => intro a ha; exact ha
          | cons i is ihi =>
            intro a ha; simp only [List.foldl_cons, zero_mul, add_zero]
            have : vecAddAt (j + 2 ^ i) 0 0 a m = (0, 0) := by unfold vecAddAt; split_ifs <;> simp [ha]
            simpa only [zero_mul, add_zero] using ihi _ this
        exact h0 _ u (hu m hm)
      · have hj_t : submask spec.p.length req j = true := by
          cases h : submask spec.p.length req j
          · exact (hj h).elim
          · rfl
        have hfold : ∀ (ms : List ℕ) (a : Vec), (∀ i ∈ ms, hasBit j i = false) →
            a m = (0, 0) →
            (ms.foldl (fun acc i => vecAddAt (j + 2 ^ i) (u j).1 ((u j).2 + (u j).1 * moveWeight spec false j i) acc) a) m = (0, 0) := by
          intro ms; induction ms with
          | nil => intro a _ ha; exact ha
          | cons i is ihi =>
            intro a hms ha
            simp only [List.foldl_cons]
            refine ihi _ (fun x hx => hms x (List.mem_cons_of_mem i hx)) ?_
            have hne : m ≠ j + 2 ^ i := by
              intro heq; subst heq
              have hsub_ji : submask spec.p.length req (j + 2 ^ i) = true := by
                rw [submask_iff]; intro k hkw hbk
                rw [hasBit_add_two_pow (hms i (by simp))]
                simp [(submask_iff _ _ _).mp hj_t k hkw hbk]
              rw [hsub_ji] at hm; simp at hm
            simp [vecAddAt, hne, ha]
        have hnot_bit : ∀ i ∈ validMoves spec.p j, hasBit j i = false := fun i hi => by
          unfold validMoves at hi
          have hmem := (List.mem_filter.mp hi).2
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmem
          exact hmem.1
        exact hfold (validMoves spec.p j) u hnot_bit (hu m hm)
  have hvan : ∀ m, submask spec.p.length req m = false →
      vecPlace spec false (ideals spec.p) (vecShift spec (vecFilter spec.p.length req v)) m = (0, 0) :=
    hpl (ideals spec.p) _ (fun m hm => by simp [vecShift, vecFilter, hm])
  ext m
  · unfold vecFilter
    cases hs : submask spec.p.length req m
    · rw [ite_eq_right (by decide)]; exact (congrArg Prod.fst (hvan m hs)).symm
    · rw [ite_eq_left rfl]
  · unfold vecFilter
    cases hs : submask spec.p.length req m
    · rw [ite_eq_right (by decide)]; exact (congrArg Prod.snd (hvan m hs)).symm
    · rw [ite_eq_left rfl]

lemma chainFold_replicate_eq_iterate (spec : ScoreSpec) (req : ℕ) :
    ∀ (z : ℕ) (v : Vec),
      vecFilter spec.p.length req v = v →
      chainFold spec (ideals spec.p) v (List.replicate z req) =
        (KOp spec (ideals spec.p))^[z] v := by
  intro z
  induction z with
  | zero => intro v _; rfl
  | succ z' ih =>
    intro v hv
    simp only [List.replicate_succ, chainFold, List.foldl_cons, Function.iterate_succ_apply]
    rw [hv]
    have hv' : vecFilter spec.p.length req (KOp spec (ideals spec.p) v) = KOp spec (ideals spec.p) v := by
      conv_lhs => rw [← hv]
      rw [vecFilter_KOp_vecFilter, hv]
    exact ih (KOp spec (ideals spec.p) v) hv'

lemma vecFilter_mono_comp (w a b : ℕ) (hsub : submask w a b = true) (v : Vec) :
    vecFilter w b (vecFilter w a v) = vecFilter w b v := by
  ext m <;> (
    unfold vecFilter
    cases hbm : submask w b m
    · simp
    · simp [submask_trans hsub hbm])

lemma validStep_submask_and_ideal {p : List ℕ}
    (hvalid : ∀ i : ℕ, i < p.length → ∀ k : ℕ, hasBit (getNat p i) k = true → k < i)
    {cur aMask : ℕ} (hcur : cur ∈ ideals p) (ha : aMask ∈ nextMasks p cur) :
    aMask ∈ ideals p ∧ submask p.length cur aMask = true := by
  unfold nextMasks at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have hids := ideals_pairwise_and_mem hvalid
  have hcur_id := (hids.2 cur).mp hcur
  have ha_id := isMaskIdeal_add_validMove hcur_id hi
  have hnot : hasBit cur i = false := by
    unfold validMoves at hi
    have hmem := (List.mem_filter.mp hi).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hmem
    exact hmem.1
  refine ⟨(hids.2 _).mpr ha_id, ?_⟩
  rw [submask_iff]; intro k _ hbk
  rw [hasBit_add_two_pow hnot]; simp [hbk]

/-- Equivalence between `applySteps` and `chainFold` on `expandStepsToChain`. -/
theorem expandStepsToChain_props (spec : ScoreSpec)
    (hvalid : ∀ i : ℕ, i < spec.p.length → ∀ k : ℕ, hasBit (getNat spec.p i) k = true → k < i)
    (r : ℤ) :
    ∀ (steps : List (ℕ × ℕ)) (cur rem : ℕ) (v : Vec),
      cur ∈ ideals spec.p →
      ValidDeadlinePath spec.p r cur steps →
      (steps.map Prod.snd).sum ≤ rem →
      (∀ m, m ∉ ideals spec.p → v m = (0, 0)) →
      vecFilter spec.p.length cur v = v →
      let Ms := expandStepsToChain cur steps rem
      Ms.length = rem ∧
      (∀ M ∈ Ms, M ∈ ideals spec.p) ∧
      List.IsChain (fun a b => submask spec.p.length a b = true) (cur :: Ms) ∧
      (chainFold spec (ideals spec.p) v Ms (fullMask spec.p.length)).2 =
        (applySteps spec (ideals spec.p) steps v (fullMask spec.p.length)).2 := by
  intro steps
  induction steps with
  | nil =>
    intro cur rem v hcur hpath _ hv_sup _
    simp only [ValidDeadlinePath] at hpath
    subst hpath
    refine ⟨List.length_replicate, fun M hM => by rw [List.eq_of_mem_replicate hM]; exact hcur, ?_, ?_⟩
    · clear hv_sup hcur
      have hchain_rep : ∀ k : ℕ,
          List.IsChain (fun a b => submask spec.p.length a b = true) (fullMask spec.p.length :: List.replicate k (fullMask spec.p.length)) := by
        intro k
        induction k with
        | zero => exact List.isChain_singleton _
        | succ k ihk => exact List.IsChain.cons_cons (submask_refl _ _) ihk
      exact hchain_rep rem
    · simp only [expandStepsToChain, applySteps]
      exact chainFold_fullMask_const spec hvalid v hv_sup _ fun M hM => List.eq_of_mem_replicate hM
  | cons st rest ih =>
    rcases st with ⟨aMask, z⟩
    intro cur rem v hcur hpath hsum hv_sup hv_filt
    simp only [ValidDeadlinePath] at hpath
    rcases hpath with ⟨_, ha_next, _, hpath_rest⟩
    obtain ⟨ha_id, hsub_ca⟩ := validStep_submask_and_ideal hvalid hcur ha_next
    simp only [List.map_cons, List.sum_cons] at hsum
    have hvz_sup : ∀ m, m ∉ ideals spec.p → (KOp spec (ideals spec.p))^[z] v m = (0, 0) := by
      have hiter : ∀ (n : ℕ) (u : Vec), (∀ m, m ∉ ideals spec.p → u m = (0, 0)) →
          ∀ m, m ∉ ideals spec.p → (KOp spec (ideals spec.p))^[n] u m = (0, 0) := by
        intro n
        induction n with
        | zero => intro u hu; exact hu
        | succ n' ihn =>
          intro u hu m hm
          rw [Function.iterate_succ_apply']
          exact KOp_preserves_support spec hvalid (ihn u hu) m hm
      exact hiter z v hv_sup
    have hv'_sup : ∀ m, m ∉ ideals spec.p →
        vecFilter spec.p.length aMask ((KOp spec (ideals spec.p))^[z] v) m = (0, 0) := fun m hm => by
      simp [vecFilter, hvz_sup m hm]
    have hv'_filt : vecFilter spec.p.length aMask
        (vecFilter spec.p.length aMask ((KOp spec (ideals spec.p))^[z] v)) =
        vecFilter spec.p.length aMask ((KOp spec (ideals spec.p))^[z] v) :=
      vecFilter_mono_comp _ _ _ (submask_refl _ _) _
    have hrec := ih aMask (rem - z) (vecFilter spec.p.length aMask ((KOp spec (ideals spec.p))^[z] v))
      ha_id hpath_rest (by omega) hv'_sup hv'_filt
    set Ms2 := expandStepsToChain aMask rest (rem - z)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [expandStepsToChain, List.length_append, List.length_replicate]
      change z + Ms2.length = rem
      have hlen2 : Ms2.length = rem - z := hrec.1
      omega
    · intro M hM
      simp only [expandStepsToChain, List.mem_append] at hM
      rcases hM with h1 | h2
      · rw [List.eq_of_mem_replicate h1]; exact hcur
      · exact hrec.2.1 M h2
    · -- Chain: `cur :: ... :: cur ++ Ms2` where `List.IsChain (⊆) (aMask :: Ms2)` and `cur ⊆ aMask`:
      have hchain_lift : ∀ (k : ℕ),
          List.IsChain (fun a b => submask spec.p.length a b = true) (cur :: (List.replicate k cur ++ Ms2)) := by
        intro k
        induction k with
        | zero =>
          simp only [List.replicate_zero, List.nil_append]
          cases hMs2 : Ms2 with
          | nil => exact List.isChain_singleton _
          | cons m0 ms0 =>
            rw [hMs2] at hrec
            rcases List.isChain_cons_cons.mp hrec.2.2.1 with ⟨h1, h2⟩
            exact List.IsChain.cons_cons (submask_trans hsub_ca h1) h2
        | succ k' ihk =>
          simp only [List.replicate_succ, List.cons_append]
          exact List.IsChain.cons_cons (submask_refl _ _) ihk
      exact hchain_lift z
    · simp only [expandStepsToChain, applySteps, chainFold, List.foldl_append]
      rw [show (List.replicate z cur).foldl (fun acc M => KOp spec (ideals spec.p) (vecFilter spec.p.length M acc)) v =
          (KOp spec (ideals spec.p))^[z] v from chainFold_replicate_eq_iterate spec cur z v hv_filt]
      -- Note: for `Ms2`, if `Ms2 = []` then `rest` must have `sum = 0`, wait: `Ms2 = []` means `rem - z = 0`!
      -- Even when `Ms2 = []`, `aMask ⊆ fullMask` AND in fact `vecFilter aMask` doesn't affect `fullMask`
      -- because `submask w aMask (fullMask w) = true`!
      -- Wait: if `Ms2 = m0 :: ms0`, then `aMask ⊆ m0`, so `vecFilter m0 (vecFilter aMask u) = vecFilter m0 u`!
      cases hMs2 : Ms2 with
      | nil =>
        have hrem_z : rem - z = 0 := by rw [← hrec.1, hMs2]; rfl
        have hsub_af : submask spec.p.length aMask (fullMask spec.p.length) = true := by
          rw [submask_iff]; intro i hi _; rw [hasBit_fullMask]; simp [hi]
        rw [← hrec.2.2.2]
        simp only [Ms2, hMs2, chainFold, List.foldl_nil, vecFilter, hsub_af, ↓reduceIte]
      | cons m0 ms0 =>
        have hsub_am0 : submask spec.p.length aMask m0 = true := by
          rw [hMs2] at hrec
          exact (List.isChain_cons_cons.mp hrec.2.2.1).1
        rw [← hrec.2.2.2]
        simp only [Ms2, hMs2, chainFold, List.foldl_cons]
        rw [vecFilter_mono_comp _ _ _ hsub_am0]

/-- Exact total-sum identity for `a = Fintype.card P` (`k = 0`, zero exterior elements). -/
theorem total_sum_extScore_full {P : Type*} [Fintype P] [PartialOrder P]
    (spec : ScoreSpec) {σ : Fin (Fintype.card P) ≃ P}
    (hpa : spec.p.length = Fintype.card P)
    (hbonus0 : spec.bonus = 0)
    (hpm : PrefixMatches σ spec.p (le_of_eq hpa))
    (_hlin : IsLinExt σ.symm) :
    (∑ f : LinExt P,
      (spec.base +
        (∑ i : Fin spec.p.length, getInt spec.ranks i.val * (rank f (namedElem σ (le_of_eq hpa) i) : ℤ)) +
        (∑ i : Fin (spec.p.length - 1),
          if f.1 (namedElem σ (le_of_eq hpa) ⟨i.val + 1, by omega⟩) <
             f.1 (namedElem σ (le_of_eq hpa) ⟨i.val, by omega⟩) then
            getInt spec.votes i.val
          else 0))) =
      (svecEval (svecInit spec (ideals spec.p)) (fullMask spec.p.length)).2 := by
  classical
  let a := spec.p.length
  have hfull_id : IsMaskIdeal spec.p (fullMask a) :=
    ⟨fun i hi => by rw [hasBit_fullMask, decide_eq_true_eq] at hi; exact hi,
     fun i hia _ => by
       rw [submask_iff]; intro k hka _; rw [hasBit_fullMask, decide_eq_true_eq]; exact hka⟩
  have hpop_full : popcount a (fullMask a) = a := by
    rw [popcount_eq_card]
    have : (Finset.univ.filter fun i : Fin a => hasBit (fullMask a) i.val = true) = Finset.univ := by
      ext i; simp [hasBit_fullMask]
    rw [this, Finset.card_univ, Fintype.card_fin]
  have hdp := dpVec_init spec hpm.1
  change svecEval (svecInit spec (ideals spec.p)) = dpVec spec 0 (fun _ => 0) at hdp
  rw [hdp]
  dsimp only [dpVec]
  rw [ite_eq_left hfull_id]
  let toSub : Fin a → {i : Fin a // hasBit (fullMask a) i.val = true} :=
    fun i => ⟨i, by rw [hasBit_fullMask]; simp [i.isLt]⟩
  let eSub : Fin a ≃ {i : Fin a // hasBit (fullMask a) i.val = true} :=
    { toFun := toSub, invFun := Subtype.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  -- Bijection `LinExt P ≃ ValidPartial spec.p 0 (fun _ => 0) (fullMask a)`!
  let toPart : LinExt P → ValidPartial spec.p 0 (fun _ => 0) (fullMask a) := fun f =>
    { ord := (eSub.symm.trans ((finCongr hpa).trans σ)).trans (f.1.trans (finCongr (by rw [hpop_full]; exact hpa.symm)))
      ord_resp := fun u v huv => by
        simp only [Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast]
        exact Fin.lt_def.mp (f.2 ((hpm.2 u.1 v.1).mpr huv))
      slot := fun _ => ⟨0, by omega⟩
      slot_mono := fun _ _ _ => le_rfl
      req_sat := fun _ _ i hi => by simp [hasBit_zero] at hi }
  let ofPart : ValidPartial spec.p 0 (fun _ => 0) (fullMask a) → LinExt P := fun x =>
    ⟨((σ.symm.trans (finCongr hpa.symm)).trans eSub).trans (x.ord.trans (finCongr (by rw [hpop_full]; exact hpa))),
     fun u v huv => by
       have hu_lt : (σ.symm u).val < a := by omega
       have hv_lt : (σ.symm v).val < a := by omega
       let ui : Fin a := ⟨(σ.symm u).val, hu_lt⟩
       let vi : Fin a := ⟨(σ.symm v).val, hv_lt⟩
       have hnm : namedElem σ (le_of_eq hpa) ui < namedElem σ (le_of_eq hpa) vi := by
         unfold namedElem; simpa [ui, vi] using huv
       have hbit : hasBit (getNat spec.p vi.val) ui.val = true := (hpm.2 ui vi).mp hnm
       have hord := x.ord_resp (toSub ui) (toSub vi) hbit
       simp only [Equiv.trans_apply, finCongr_apply, Fin.lt_def, Fin.val_cast]
       exact Fin.lt_def.mp hord⟩
  let eAll : LinExt P ≃ ValidPartial spec.p 0 (fun _ => 0) (fullMask a) :=
    { toFun := toPart
      invFun := ofPart
      left_inv := fun f => by
        apply Subtype.ext; apply Equiv.ext; intro u
        apply Fin.ext; simp [toPart, ofPart, eSub, toSub]
      right_inv := fun x => by
        apply ValidPartial.ext
        · apply Equiv.ext; intro u; apply Fin.ext
          simp [toPart, ofPart, eSub, toSub]
        · funext u; apply Fin.ext; exact (Nat.lt_one_iff.mp (x.slot u).isLt).symm }
  refine Fintype.sum_equiv eAll _ _ fun f => ?_
  unfold partScore
  rw [remainingRank_fullMask spec, mul_zero, add_zero, hbonus0]
  simp only [ite_self, add_zero]
  have h1 : (∑ i : Fin a, getInt spec.ranks i.val * (rank f (namedElem σ (le_of_eq hpa) i) : ℤ)) =
      ∑ u : {i : Fin a // hasBit (fullMask a) i.val = true},
        getInt spec.ranks u.1.val * (((toPart f).ord u).val + 1 + ((toPart f).slot u).val : ℤ) := by
    refine Fintype.sum_equiv eSub _ _ fun i => ?_
    simp only [eSub, toSub, toPart, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
      finCongr_apply, Fin.val_cast, rank, namedElem]; rfl
  have h2 : (∑ i : Fin (a - 1),
        if f.1 (namedElem σ (le_of_eq hpa) ⟨i.val + 1, by omega⟩) <
           f.1 (namedElem σ (le_of_eq hpa) ⟨i.val, by omega⟩) then
          getInt spec.votes i.val else 0) =
      ∑ u : {i : Fin a // hasBit (fullMask a) i.val = true},
        if h : 0 < u.1.val then
          if ∀ hu' : hasBit (fullMask a) (u.1.val - 1) = true,
              (toPart f).ord u < (toPart f).ord ⟨⟨u.1.val - 1, by omega⟩, hu'⟩ then
            getInt spec.votes (u.1.val - 1) else 0
        else 0 := by
    by_cases ha0 : a = 0
    · have : IsEmpty (Fin a) := by rw [ha0]; infer_instance
      have : IsEmpty (Fin (a - 1)) := by rw [ha0]; simp only [Nat.zero_sub]; infer_instance
      simp
    · let u0 : {i : Fin a // hasBit (fullMask a) i.val = true} := toSub ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u0)]
      have hu0 : (if h : 0 < u0.1.val then
          if ∀ hu' : hasBit (fullMask a) (u0.1.val - 1) = true,
              (toPart f).ord u0 < (toPart f).ord ⟨⟨u0.1.val - 1, by omega⟩, hu'⟩ then
            getInt spec.votes (u0.1.val - 1) else 0 else (0 : ℤ)) = 0 := by simp [u0, toSub]
      rw [hu0, zero_add]
      refine Finset.sum_bij (fun i _ => toSub ⟨i.val + 1, by omega⟩)
        (fun i _ => Finset.mem_erase.mpr ⟨fun h => by
          have := congrArg (fun x : {i : Fin a // hasBit (fullMask a) i.val = true} => x.1.val) h
          simp [u0, toSub] at this, Finset.mem_univ _⟩)
        (fun i1 _ i2 _ h => Fin.ext (by
          have := congrArg (fun x : {i : Fin a // hasBit (fullMask a) i.val = true} => x.1.val) h
          simp [toSub] at this; omega))
        (fun u hu => by
          have hpos : 0 < u.1.val := by
            by_contra h0
            exact (Finset.mem_erase.mp hu).1 (Subtype.ext (Fin.ext (by simp [u0, toSub]; omega)))
          exact ⟨⟨u.1.val - 1, by omega⟩, Finset.mem_univ _,
            Subtype.ext (Fin.ext (by simp [toSub]; omega))⟩)
        (fun i _ => by
          dsimp only [toSub]
          have hpos : 0 < i.val + 1 := Nat.succ_pos _
          have hi_lt : i.val < a := by have := i.isLt; omega
          have hi1_lt : i.val + 1 < a := by have := i.isLt; omega
          have hbit_i : hasBit (fullMask a) i.val = true := by
            rw [hasBit_fullMask]; exact decide_eq_true hi_lt
          have hbit_i1 : hasBit (fullMask a) (i.val + 1) = true := by
            rw [hasBit_fullMask]; exact decide_eq_true hi1_lt
          rw [dite_eq_left hpos]
          have hiff : f.1 (namedElem σ (le_of_eq hpa) ⟨i.val + 1, hi1_lt⟩) <
              f.1 (namedElem σ (le_of_eq hpa) ⟨i.val, hi_lt⟩) ↔
              ∀ hu' : hasBit (fullMask a) (i.val + 1 - 1) = true,
                (toPart f).ord ⟨⟨i.val + 1, hi1_lt⟩, hbit_i1⟩ <
                  (toPart f).ord ⟨⟨i.val + 1 - 1, by omega⟩, hu'⟩ := by
            simp only [toPart, eSub, Equiv.trans_apply, Equiv.coe_fn_symm_mk,
              finCongr_apply, Fin.lt_def, Fin.val_cast, namedElem, Nat.add_sub_cancel]
            exact ⟨fun h _ => h, fun h => h hbit_i⟩
          by_cases hc : f.1 (namedElem σ (le_of_eq hpa) ⟨i.val + 1, hi1_lt⟩) <
              f.1 (namedElem σ (le_of_eq hpa) ⟨i.val, hi_lt⟩)
          · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]; simp only [Nat.add_sub_cancel]
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.mpr h))])
  rw [h1, h2]
  dsimp only [eAll, a]
  congr 1

end EngineSoundness

section AtomAndTreeSoundness

variable {P : Type*} [Fintype P] [PartialOrder P]

/-! ## 4. Real Expectation Bounds for `compileSmallTerms` -/

/-- Exact score of a `ScoreSpec` with `bonus = 0` on a prefix of length `a ≤ Fintype.card P`. -/
def smallExtScore (spec : ScoreSpec) (σ : Fin (Fintype.card P) ≃ P)
    (hpa : spec.p.length ≤ Fintype.card P) (f : LinExt P) : ℤ :=
  spec.base +
    (∑ i : Fin spec.p.length, getInt spec.ranks i.val * (rank f (namedElem σ hpa i) : ℤ)) +
    (∑ i : Fin (spec.p.length - 1),
      if f.1 (namedElem σ hpa ⟨i.val + 1, by omega⟩) < f.1 (namedElem σ hpa ⟨i.val, by omega⟩) then
        getInt spec.votes i.val
      else 0)

lemma smallExtScore_eq_extScore (spec : ScoreSpec) (σ : Fin (Fintype.card P) ≃ P)
    (hpa : spec.p.length < Fintype.card P) (hb0 : spec.bonus = 0) (f : LinExt P) :
    smallExtScore spec σ (le_of_lt hpa) f = extScore spec σ hpa f := by
  unfold smallExtScore extScore
  rw [hb0]; simp

lemma compileSmallTerms_meta (p : List ℕ) (n : ℕ) :
    ∀ terms : List (SmallAtom × ℕ),
      (compileSmallTerms p n terms).p = p ∧
      (compileSmallTerms p n terms).ranks.length = p.length ∧
      (compileSmallTerms p n terms).votes.length = p.length - 1 ∧
      (compileSmallTerms p n terms).bonus = 0 := by
  have haddAt_len : ∀ (xs : List ℤ) (i : ℕ) (d : ℤ), (addAt xs i d).length = xs.length := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons x rest ih => intro i d; cases i with
      | zero => rfl
      | succ k => simp [addAt, ih]
  have haddAll_len : ∀ (d : ℤ) (xs : List ℤ), (addAllInt d xs).length = xs.length := by
    intro d xs; induction xs with
    | nil => rfl
    | cons x rest ih => simp [addAllInt, ih]
  intro terms
  induction terms with
  | nil => simp [compileSmallTerms, zeroScoreSpec]
  | cons hd tl ih =>
    rcases hd with ⟨a, w⟩
    rcases ih with ⟨hp, hr, hv, hb⟩
    cases a <;> simp [compileSmallTerms, addAtomSpec, hp, hr, hv, hb, haddAt_len, haddAll_len]

private lemma expect_finset_sum {α : Type*} (s : Finset α) (X : α → LinExt P → ℝ) :
    expect P (fun f => ∑ i ∈ s, X i f) = ∑ i ∈ s, expect P (X i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expect_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [expect_add, ih]

lemma getInt_addAllInt (delta : ℤ) : ∀ (xs : List ℤ) (i : ℕ), i < xs.length →
    getInt (addAllInt delta xs) i = getInt xs i + delta
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => by simp [addAllInt, getInt]
  | _ :: rest, k + 1, hi => by
    simp only [addAllInt, getInt]
    exact getInt_addAllInt delta rest k (by simpa using hi)

lemma expect_smallExtScore (spec : ScoreSpec) (σ : Fin (Fintype.card P) ≃ P)
    (hpa : spec.p.length ≤ Fintype.card P) :
    expect P (fun f => (smallExtScore spec σ hpa f : ℝ)) =
      (spec.base : ℝ) +
      (∑ i : Fin spec.p.length, (getInt spec.ranks i.val : ℝ) * expRank P (namedElem σ hpa i)) +
      (∑ i : Fin (spec.p.length - 1),
        (getInt spec.votes i.val : ℝ) *
          probLt P (namedElem σ hpa ⟨i.val + 1, by omega⟩) (namedElem σ hpa ⟨i.val, by omega⟩)) := by
  have hcast : (fun f : LinExt P => (smallExtScore spec σ hpa f : ℝ)) =
      fun f => ((spec.base : ℝ) +
        ∑ i : Fin spec.p.length, (getInt spec.ranks i.val : ℝ) * (rank f (namedElem σ hpa i) : ℝ)) +
        ∑ i : Fin (spec.p.length - 1),
          (getInt spec.votes i.val : ℝ) *
            (if f.1 (namedElem σ hpa ⟨i.val + 1, by omega⟩) < f.1 (namedElem σ hpa ⟨i.val, by omega⟩)
             then (1 : ℝ) else 0) := by
    funext f
    unfold smallExtScore
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hcast, expect_add, expect_add, expect_const, expect_finset_sum, expect_finset_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [expect_mul_left]; rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [expect_mul_left, ← prob_eq_expect]; rfl

private lemma getNat_eq_getElem : ∀ (l : List ℕ) (j : ℕ) (hj : j < l.length),
    getNat l j = l[j]
  | [], _, hj => by simp at hj
  | _ :: _, 0, _ => rfl
  | _ :: xs, j + 1, hj => getNat_eq_getElem xs j (by simpa using hj)

/-- Helper: minimal element characterization from `p[i] = 0` under `PrefixMatches` and `IsLinExt`. -/
lemma isMin_of_predMask_zero {σ : Fin (Fintype.card P) ≃ P} {p : List ℕ}
    (hpa : p.length ≤ Fintype.card P) (hpm : PrefixMatches σ p hpa) (hlin : IsLinExt σ.symm)
    {i : Fin p.length} (h0 : getNat p i.val = 0) :
    ∀ u : P, ¬ u < namedElem σ hpa i := by
  intro u hu
  have hu_lt : (σ.symm u).val < i.val := by
    have := Fin.lt_def.mp (hlin hu); simp [namedElem] at this; exact this
  have hnm : namedElem σ hpa ⟨(σ.symm u).val, by omega⟩ < namedElem σ hpa i := by
    change σ ⟨(σ.symm u).val, by omega⟩ < namedElem σ hpa i
    simpa using hu
  have hb := (hpm.2 ⟨(σ.symm u).val, by omega⟩ i).mp hnm
  rw [h0, hasBit_zero] at hb; simp at hb

/-- Helper: iterated consecutive gap `h_j - h_i ≥ (2/3) * (j - i)`. -/
lemma expRank_sub_ge_two_thirds_mul {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hnb : neighborBalance P σ ≤ 1 / 3) :
    ∀ (i d : ℕ) (hid : i + d < Fintype.card P),
      (2 / 3 : ℝ) * (d : ℝ) ≤ expRank P (σ ⟨i + d, hid⟩) - expRank P (σ ⟨i, by omega⟩) := by
  intro i d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hid
    have h1 := ih (by omega)
    have h2 := consec_gap_ge_two_thirds hord hnb (i := i + d) (by omega)
    have heq1 : (⟨i + d + 1, by omega⟩ : Fin (Fintype.card P)) = ⟨i + (d + 1), hid⟩ := Fin.ext (by dsimp only; omega)
    rw [heq1] at h2
    have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := Nat.cast_succ d
    rw [hcast]; linarith

/-- **Atom expectation soundness**: under `N(P, σ) < 1 / 3` and duality `h_0 + h_{n-1} ≤ n + 1`,
    `compileSmallTerms` has expectation `≤ 0` (and `< 0` whenever `hasStrictInvTerm = true`). -/
theorem expect_compileSmallTerms_le {σ : Fin (Fintype.card P) ≃ P} {p : List ℕ}
    (hord : IsExpectedRankOrder P σ) (hlt : neighborBalance P σ < 1 / 3)
    (hpa : p.length ≤ Fintype.card P) (hpm : PrefixMatches σ p hpa)
    (hdual : ∀ h0 : 0 < Fintype.card P,
      expRank P (σ ⟨0, h0⟩) + expRank P (σ ⟨Fintype.card P - 1, by omega⟩) ≤
        (Fintype.card P : ℝ) + 1)
    {terms : List (SmallAtom × ℕ)} (hval : allTermsValid p (Fintype.card P) terms = true) :
    let spec := compileSmallTerms p (Fintype.card P) terms
    have hsp : spec.p.length ≤ Fintype.card P := by
      rw [(compileSmallTerms_meta p (Fintype.card P) terms).1]; exact hpa
    expect P (fun f => (smallExtScore spec σ hsp f : ℝ)) ≤ 0 ∧
      (hasStrictInvTerm terms = true → expect P (fun f => (smallExtScore spec σ hsp f : ℝ)) < 0) := by
  classical
  let n := Fintype.card P
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_of_lt hlt
  have hlin : IsLinExt σ.symm := isLinExt_symm_of_le_third hord hnb3
  induction terms with
  | nil =>
    have h0 : expect P (fun f => (smallExtScore (zeroScoreSpec p) σ hpa f : ℝ)) = 0 := by
      rw [expect_smallExtScore (spec := zeroScoreSpec p) σ hpa]
      have hz1 : ∀ i : Fin p.length, getInt (List.replicate p.length 0) i.val = 0 := fun i => by
        clear hval hpm hdual
        have : ∀ (k m : ℕ), getInt (List.replicate k 0) m = 0 := by
          intro k; induction k with
          | zero => intro m; cases m <;> rfl
          | succ k ihk => intro m; cases m with | zero => rfl | succ m' => exact ihk m'
        exact this _ _
      have hz2 : ∀ i : Fin (p.length - 1), getInt (List.replicate (p.length - 1) 0) i.val = 0 := fun i => by
        clear hval hpm hdual
        have : ∀ (k m : ℕ), getInt (List.replicate k 0) m = 0 := by
          intro k; induction k with
          | zero => intro m; cases m <;> rfl
          | succ k ihk => intro m; cases m with | zero => rfl | succ m' => exact ihk m'
        exact this _ _
      simp [zeroScoreSpec, hz1, hz2]
    exact ⟨le_of_eq h0, fun h => by simp [hasStrictInvTerm] at h⟩
  | cons hd tl ih =>
    rcases hd with ⟨atom, w⟩
    unfold allTermsValid at hval
    cases hat : atomValid p n atom
    · rw [hat] at hval; simp at hval
    · rw [hat] at hval
      obtain ⟨htl_le, htl_lt⟩ := ih hval
      set spec0 := compileSmallTerms p n tl
      have hmeta0 := compileSmallTerms_meta p n tl
      have hp0 : spec0.p = p := hmeta0.1
      have hr0 : spec0.ranks.length = p.length := hmeta0.2.1
      have hv0 : spec0.votes.length = p.length - 1 := hmeta0.2.2.1
      set spec1 := addAtomSpec n spec0 atom w
      have hmeta1 := compileSmallTerms_meta p n ((atom, w) :: tl)
      have hsp0 : spec0.p.length ≤ n := by rw [hp0]; exact hpa
      have hsp1 : spec1.p.length ≤ n := by
        change (compileSmallTerms p n ((atom, w) :: tl)).p.length ≤ n
        rw [hmeta1.1]; exact hpa
      change expect P (fun f => (smallExtScore spec1 σ hsp1 f : ℝ)) ≤ 0 ∧
        (hasStrictInvTerm ((atom, w) :: tl) = true →
          expect P (fun f => (smallExtScore spec1 σ hsp1 f : ℝ)) < 0)
      -- Helper to rewrite `expect_smallExtScore` difference `E[spec1] - E[spec0]`:
      have hdiff_spec : ∀ (db : ℤ) (dr : Fin p.length → ℤ) (dv : Fin (p.length - 1) → ℤ),
          spec1.base = spec0.base + db →
          (∀ i : Fin p.length, getInt spec1.ranks i.val = getInt spec0.ranks i.val + dr i) →
          (∀ i : Fin (p.length - 1), getInt spec1.votes i.val = getInt spec0.votes i.val + dv i) →
          expect P (fun f => (smallExtScore spec1 σ hsp1 f : ℝ)) -
            expect P (fun f => (smallExtScore spec0 σ hsp0 f : ℝ)) =
            (db : ℝ) +
            (∑ i : Fin p.length, (dr i : ℝ) * expRank P (namedElem σ hpa i)) +
            (∑ i : Fin (p.length - 1), (dv i : ℝ) *
              probLt P (namedElem σ hpa ⟨i.val + 1, by omega⟩) (namedElem σ hpa ⟨i.val, by omega⟩)) := by
        intro db dr dv hdb hdr hdv
        rw [expect_smallExtScore spec1 σ hsp1, expect_smallExtScore spec0 σ hsp0]
        have heq_p1 : spec1.p = p := hmeta1.1
        -- Align sums over `Fin spec1.p.length` and `Fin spec0.p.length` to `Fin p.length`:
        have hsum_r1 : ∑ i : Fin spec1.p.length, (getInt spec1.ranks i.val : ℝ) * expRank P (namedElem σ hsp1 i) =
            ∑ i : Fin p.length, (getInt spec1.ranks i.val : ℝ) * expRank P (namedElem σ hpa i) := by
          refine Fintype.sum_equiv (finCongr (by rw [heq_p1])) _ _ fun i => ?_
          simp [namedElem]
        have hsum_r0 : ∑ i : Fin spec0.p.length, (getInt spec0.ranks i.val : ℝ) * expRank P (namedElem σ hsp0 i) =
            ∑ i : Fin p.length, (getInt spec0.ranks i.val : ℝ) * expRank P (namedElem σ hpa i) := by
          refine Fintype.sum_equiv (finCongr (by rw [hp0])) _ _ fun i => ?_
          simp [namedElem]
        have hsum_v1 : ∑ i : Fin (spec1.p.length - 1), (getInt spec1.votes i.val : ℝ) *
              probLt P (namedElem σ hsp1 ⟨i.val + 1, by omega⟩) (namedElem σ hsp1 ⟨i.val, by omega⟩) =
            ∑ i : Fin (p.length - 1), (getInt spec1.votes i.val : ℝ) *
              probLt P (namedElem σ hpa ⟨i.val + 1, by omega⟩) (namedElem σ hpa ⟨i.val, by omega⟩) := by
          refine Fintype.sum_equiv (finCongr (by rw [heq_p1])) _ _ fun i => ?_
          simp [namedElem]
        have hsum_v0 : ∑ i : Fin (spec0.p.length - 1), (getInt spec0.votes i.val : ℝ) *
              probLt P (namedElem σ hsp0 ⟨i.val + 1, by omega⟩) (namedElem σ hsp0 ⟨i.val, by omega⟩) =
            ∑ i : Fin (p.length - 1), (getInt spec0.votes i.val : ℝ) *
              probLt P (namedElem σ hpa ⟨i.val + 1, by omega⟩) (namedElem σ hpa ⟨i.val, by omega⟩) := by
          refine Fintype.sum_equiv (finCongr (by rw [hp0])) _ _ fun i => ?_
          simp [namedElem]
        rw [hsum_r1, hsum_r0, hsum_v1, hsum_v0, hdb]
        have hsr : (∑ i : Fin p.length, (getInt spec1.ranks i.val : ℝ) * expRank P (namedElem σ hpa i)) -
            (∑ i : Fin p.length, (getInt spec0.ranks i.val : ℝ) * expRank P (namedElem σ hpa i)) =
            ∑ i : Fin p.length, (dr i : ℝ) * expRank P (namedElem σ hpa i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdr i]; push_cast; ring
        have hsv : (∑ i : Fin (p.length - 1), (getInt spec1.votes i.val : ℝ) *
              probLt P (namedElem σ hpa ⟨i.val + 1, by omega⟩) (namedElem σ hpa ⟨i.val, by omega⟩)) -
            (∑ i : Fin (p.length - 1), (getInt spec0.votes i.val : ℝ) *
              probLt P (namedElem σ hpa ⟨i.val + 1, by omega⟩) (namedElem σ hpa ⟨i.val, by omega⟩)) =
            ∑ i : Fin (p.length - 1), (dv i : ℝ) *
              probLt P (namedElem σ hpa ⟨i.val + 1, by omega⟩) (namedElem σ hpa ⟨i.val, by omega⟩) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hdv i]; push_cast; ring
        push_cast; linarith
      have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      -- Now verify each of the 8 `SmallAtom` constructors!
      cases atom with
      | inv i =>
        have hi : i + 2 ≤ p.length := Nat.ble_eq.mp hat
        let iFin : Fin (p.length - 1) := ⟨i, by omega⟩
        have hdiff := hdiff_spec (-4 * (w : ℤ)) (fun _ => 0)
          (fun k => if k = iFin then 12 * (w : ℤ) else 0)
          (by simp [spec1, addAtomSpec])
          (fun _ => by simp [spec1, addAtomSpec])
          (fun k => by
            simp only [spec1, addAtomSpec]
            rw [getInt_addAt _ i _ k.val (by omega)]
            have hiff : k.val = i ↔ k = iFin := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp [hiff])
        simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hdiff
        have hvsum : (∑ k : Fin (p.length - 1),
              ((if k = iFin then 12 * (w : ℤ) else 0 : ℤ) : ℝ) *
                probLt P (namedElem σ hpa ⟨k.val + 1, by omega⟩) (namedElem σ hpa ⟨k.val, by omega⟩)) =
            12 * (w : ℝ) * probLt P (namedElem σ hpa ⟨i + 1, by omega⟩) (namedElem σ hpa ⟨i, by omega⟩) := by
          rw [Finset.sum_eq_single iFin]
          · simp [iFin]
          · intro b _ hb; simp [hb]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hvsum] at hdiff
        have hplt : probLt P (namedElem σ hpa ⟨i + 1, by omega⟩) (namedElem σ hpa ⟨i, by omega⟩) < 1 / 3 := by
          have hcon := (consec_probLt_and_strict_of_le_third hord hnb3 (show i + 1 < n by omega)).1
          exact lt_of_le_of_lt hcon hlt
        have hatom_le : ((-4 * (w : ℤ) : ℤ) : ℝ) +
            12 * (w : ℝ) * probLt P (namedElem σ hpa ⟨i + 1, by omega⟩) (namedElem σ hpa ⟨i, by omega⟩) ≤ 0 := by
          push_cast
          have := mul_le_mul_of_nonneg_left (le_of_lt hplt) (show (0 : ℝ) ≤ 12 * (w : ℝ) by linarith)
          linarith
        refine ⟨by linarith [hdiff, hatom_le, htl_le], fun hst => ?_⟩
        simp only [hasStrictInvTerm] at hst
        cases hw1 : Nat.ble 1 w
        · rw [hw1] at hst; linarith [hdiff, hatom_le, htl_lt hst]
        · have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (Nat.ble_eq.mp hw1)
          have hatom_lt : ((-4 * (w : ℤ) : ℤ) : ℝ) +
              12 * (w : ℝ) * probLt P (namedElem σ hpa ⟨i + 1, by omega⟩) (namedElem σ hpa ⟨i, by omega⟩) < 0 := by
            push_cast
            have := mul_lt_mul_of_pos_left hplt (show (0 : ℝ) < 12 * (w : ℝ) by linarith)
            linarith
          linarith [hdiff, hatom_lt, htl_le]
      | gap i =>
        have hi : i + 2 ≤ p.length := Nat.ble_eq.mp hat
        let i0 : Fin p.length := ⟨i, by omega⟩
        let i1 : Fin p.length := ⟨i + 1, by omega⟩
        have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
        set g12 : ℤ := match hasBit (getNat p (i + 1)) i with | true => 12 | false => 8
        have hdiff := hdiff_spec (g12 * (w : ℤ))
          (fun k => (if k = i0 then 12 * (w : ℤ) else 0) + (if k = i1 then -12 * (w : ℤ) else 0))
          (fun _ => 0)
          (by simp [spec1, addAtomSpec, hp0, g12]; left; rfl)
          (fun k => by
            simp only [spec1, addAtomSpec]
            rw [getInt_addAt _ (i + 1) _ k.val (by
              have hlen : (addAt spec0.ranks i (Int.mul 12 (w : ℤ))).length = p.length := by
                clear hdiff_spec hval hat htl_le htl_lt
                have hadd : ∀ (xs : List ℤ) (idx : ℕ) (d : ℤ), (addAt xs idx d).length = xs.length := by
                  intro xs; induction xs with
                  | nil => intro _ _; rfl
                  | cons _ _ ihx => intro idx d; cases idx <;> simp [addAt, ihx]
                rw [hadd, hr0]
              omega),
              getInt_addAt _ i _ k.val (by omega)]
            have hiff0 : k.val = i ↔ k = i0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            have hiff1 : k.val = i + 1 ↔ k = i1 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp only [hiff0, hiff1, Int.mul_def]; ring)
          (fun _ => by simp [spec1, addAtomSpec])
        simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hdiff
        have hrsum : (∑ k : Fin p.length,
              (((if k = i0 then 12 * (w : ℤ) else 0) + (if k = i1 then -12 * (w : ℤ) else 0) : ℤ) : ℝ) *
                expRank P (namedElem σ hpa k)) =
            12 * (w : ℝ) * (expRank P (namedElem σ hpa i0) - expRank P (namedElem σ hpa i1)) := by
          have hsplit : ∀ k : Fin p.length,
              (((if k = i0 then 12 * (w : ℤ) else 0) + (if k = i1 then -12 * (w : ℤ) else 0) : ℤ) : ℝ) *
                expRank P (namedElem σ hpa k) =
              ((if k = i0 then 12 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k) +
              ((if k = i1 then -12 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k) := fun k => by
            push_cast; ring
          simp_rw [hsplit]; rw [Finset.sum_add_distrib]
          rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          rw [Finset.sum_eq_single i1 (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp; ring
        rw [hrsum] at hdiff
        have hgap_ge : (g12 : ℝ) / 12 ≤ expRank P (namedElem σ hpa i1) - expRank P (namedElem σ hpa i0) := by
          dsimp only [g12]
          cases hbit : hasBit (getNat p (i + 1)) i
          · have hg := consec_gap_ge_two_thirds hord hnb3 (show i + 1 < n by omega)
            norm_num; exact hg
          · have hlt_el : namedElem σ hpa i0 < namedElem σ hpa i1 := (hpm.2 i0 i1).mpr hbit
            have h1 := expRank_sub_ge_max_wait hlt_el
            have hw1 := waitTime_ge_one (namedElem σ hpa i0)
            have hml := le_max_left (waitTime P (namedElem σ hpa i0)) (waitTime P (namedElem σ hpa i1))
            norm_num; linarith
        have hatom_le : ((g12 * (w : ℤ) : ℤ) : ℝ) +
            12 * (w : ℝ) * (expRank P (namedElem σ hpa i0) - expRank P (namedElem σ hpa i1)) ≤ 0 := by
          push_cast
          have := mul_le_mul_of_nonneg_left hgap_ge (show (0 : ℝ) ≤ 12 * (w : ℝ) by linarith)
          linarith
        exact ⟨by linarith [hdiff, hatom_le, htl_le], fun hst => by simp only [hasStrictInvTerm] at hst; linarith [hdiff, hatom_le, htl_lt hst]⟩
      | dual i =>
        simp only [atomValid, Bool.and_eq_true] at hat
        have hi : i + 1 ≤ p.length := Nat.ble_eq.mp hat.1
        let i0 : Fin p.length := ⟨0, by omega⟩
        let ii : Fin p.length := ⟨i, by omega⟩
        set ub12 : ℤ := Int.sub (Int.mul 12 ((n + 1 : ℕ) : ℤ)) (Int.mul 8 ((n - 1 - i : ℕ) : ℤ))
        have hdiff := hdiff_spec (-(ub12 * (w : ℤ)))
          (fun k => (if k = i0 then 12 * (w : ℤ) else 0) + (if k = ii then 12 * (w : ℤ) else 0))
          (fun _ => 0)
          (by simp [spec1, addAtomSpec, ub12]; exact Int.sub_eq_add_neg)
          (fun k => by
            simp only [spec1, addAtomSpec]
            rw [getInt_addAt _ i _ k.val (by
              have hadd : ∀ (xs : List ℤ) (idx : ℕ) (d : ℤ), (addAt xs idx d).length = xs.length := by
                intro xs; induction xs with
                | nil => intro _ _; rfl
                | cons _ _ ihx => intro idx d; cases idx <;> simp [addAt, ihx]
              rw [hadd, hr0]; omega),
              getInt_addAt _ 0 _ k.val (by omega)]
            have hiff0 : k.val = 0 ↔ k = i0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            have hiffi : k.val = i ↔ k = ii := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp only [hiff0, hiffi, Int.mul_def]; ring)
          (fun _ => by simp [spec1, addAtomSpec])
        simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hdiff
        have hrsum : (∑ k : Fin p.length,
              (((if k = i0 then 12 * (w : ℤ) else 0) + (if k = ii then 12 * (w : ℤ) else 0) : ℤ) : ℝ) *
                expRank P (namedElem σ hpa k)) =
            12 * (w : ℝ) * (expRank P (namedElem σ hpa i0) + expRank P (namedElem σ hpa ii)) := by
          have hsplit : ∀ k : Fin p.length,
              (((if k = i0 then 12 * (w : ℤ) else 0) + (if k = ii then 12 * (w : ℤ) else 0) : ℤ) : ℝ) *
                expRank P (namedElem σ hpa k) =
              ((if k = i0 then 12 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k) +
              ((if k = ii then 12 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k) := fun k => by
            push_cast; ring
          simp_rw [hsplit]; rw [Finset.sum_add_distrib]
          rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          rw [Finset.sum_eq_single ii (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp; ring
        rw [hrsum] at hdiff
        have hd_gap := expRank_sub_ge_two_thirds_mul hord hnb3 i (n - 1 - i) (by omega)
        have hlast_eq : (⟨i + (n - 1 - i), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hlast_eq] at hd_gap
        have hd_main := hdual (by omega)
        have hub_eq : (ub12 : ℝ) = 12 * ((n : ℝ) + 1) - 8 * ((n - 1 - i : ℕ) : ℝ) := by
          dsimp only [ub12]
          rw [show (Int.sub (Int.mul 12 ((n + 1 : ℕ) : ℤ)) (Int.mul 8 ((n - 1 - i : ℕ) : ℤ))) =
            12 * ((n + 1 : ℕ) : ℤ) - 8 * ((n - 1 - i : ℕ) : ℤ) from rfl]
          push_cast; ring
        have hatom_le : ((-(ub12 * (w : ℤ)) : ℤ) : ℝ) +
            12 * (w : ℝ) * (expRank P (namedElem σ hpa i0) + expRank P (namedElem σ hpa ii)) ≤ 0 := by
          push_cast; rw [hub_eq]
          have hsum_le : expRank P (namedElem σ hpa i0) + expRank P (namedElem σ hpa ii) ≤
              ((n : ℝ) + 1) - (2 / 3 : ℝ) * ((n - 1 - i : ℕ) : ℝ) := by
            dsimp only [namedElem, i0, ii] at hd_gap hd_main ⊢; linarith
          have := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 12 * (w : ℝ) by linarith)
          linarith
        exact ⟨by linarith [hdiff, hatom_le, htl_le], fun hst => by simp only [hasStrictInvTerm] at hst; linarith [hdiff, hatom_le, htl_lt hst]⟩
      | sumR =>
        simp only [atomValid, Bool.and_eq_true] at hat
        have hm1 : 1 ≤ p.length := Nat.ble_eq.mp hat.1
        set k := n - p.length
        let iLast : Fin p.length := ⟨p.length - 1, by omega⟩
        set rhs12 : ℤ := Int.sub ((6 * n * (n + 1) : ℕ) : ℤ) ((4 * k * (k + 1) : ℕ) : ℤ)
        have hdiff := hdiff_spec (-(rhs12 * (w : ℤ)))
          (fun j => 12 * (w : ℤ) + if j = iLast then ((12 * k : ℕ) : ℤ) * (w : ℤ) else 0)
          (fun _ => 0)
          (by simp [spec1, addAtomSpec, hp0, k, rhs12]; exact Int.sub_eq_add_neg)
          (fun j => by
            simp only [spec1, addAtomSpec, hp0, k]
            rw [getInt_addAt _ (p.length - 1) _ j.val (by
              have hadd : ∀ (d : ℤ) (xs : List ℤ), (addAllInt d xs).length = xs.length := by
                intro d xs; induction xs with | nil => rfl | cons _ _ ihx => simp [addAllInt, ihx]
              rw [hadd, hr0]; omega),
              getInt_addAllInt _ _ j.val (by omega)]
            have hiff : j.val = p.length - 1 ↔ j = iLast :=
              ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp only [hiff, Int.mul_def]; ring)
          (fun _ => by simp [spec1, addAtomSpec])
        simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hdiff
        have hrsum : (∑ j : Fin p.length,
              ((12 * (w : ℤ) + if j = iLast then ((12 * k : ℕ) : ℤ) * (w : ℤ) else 0 : ℤ) : ℝ) *
                expRank P (namedElem σ hpa j)) =
            12 * (w : ℝ) * ((∑ j : Fin p.length, expRank P (namedElem σ hpa j)) +
              (k : ℝ) * expRank P (namedElem σ hpa iLast)) := by
          have hsplit : ∀ j : Fin p.length,
              ((12 * (w : ℤ) + if j = iLast then ((12 * k : ℕ) : ℤ) * (w : ℤ) else 0 : ℤ) : ℝ) *
                expRank P (namedElem σ hpa j) =
              12 * (w : ℝ) * expRank P (namedElem σ hpa j) +
              ((if j = iLast then ((12 * k : ℕ) : ℤ) * (w : ℤ) else 0 : ℤ) : ℝ) *
                expRank P (namedElem σ hpa j) := fun j => by push_cast; ring
          simp_rw [hsplit]; rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [show (∑ j : Fin p.length,
              ((if j = iLast then ((12 * k : ℕ) : ℤ) * (w : ℤ) else 0 : ℤ) : ℝ) *
                expRank P (namedElem σ hpa j)) =
              ((12 * k : ℕ) : ℝ) * (w : ℝ) * expRank P (namedElem σ hpa iLast) by
            rw [Finset.sum_eq_single iLast (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
            rw [ite_eq_left rfl]; push_cast; ring]
          push_cast; ring
        rw [hrsum] at hdiff
        -- Bound `∑_{j<m} h_j + k * h_{m-1} ≤ n*(n+1)/2 - k*(k+1)/3` using `sum_expRank`!
        have htot_sum : ∑ j : Fin n, expRank P (σ j) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
          rw [Fintype.sum_equiv σ _ (fun x => expRank P x) (fun _ => rfl)]
          exact sum_expRank
        -- Partition `Fin n` into `j.val < p.length` and `p.length ≤ j.val`:
        have hpart : (∑ j : Fin n, expRank P (σ j)) =
            (∑ j : Fin p.length, expRank P (namedElem σ hpa j)) +
            (∑ d : Fin k, expRank P (σ ⟨p.length + d.val, by omega⟩)) := by
          let S1 := Finset.univ.filter (fun j : Fin n => j.val < p.length)
          let S2 := Finset.univ.filter (fun j : Fin n => ¬ j.val < p.length)
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j.val < p.length)]
          congr 1
          · refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun j1 _ j2 _ h => Fin.ext (congrArg (fun x : Fin p.length => x.val) h))
              (fun i _ => ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
              (fun _ _ => rfl)
          · refine Finset.sum_bij (fun j hj => ⟨j.val - p.length, by
                have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun j1 hj1 j2 hj2 h => Fin.ext (by
                have h1 := (Finset.mem_filter.mp hj1).2
                have h2 := (Finset.mem_filter.mp hj2).2
                have := congrArg (fun x : Fin k => x.val) h; dsimp at this; omega))
              (fun d _ => ⟨⟨p.length + d.val, by omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by simp)⟩)
              (fun j hj => by
                have h1 := (Finset.mem_filter.mp hj).2
                exact congrArg (fun x => expRank P (σ x)) (Fin.ext (by dsimp; omega)))
        have htail_ge : (k : ℝ) * expRank P (namedElem σ hpa iLast) + (k : ℝ) * ((k : ℝ) + 1) / 3 ≤
            ∑ d : Fin k, expRank P (σ ⟨p.length + d.val, by omega⟩) := by
          have hterm : ∀ d : Fin k,
              expRank P (namedElem σ hpa iLast) + (2 / 3 : ℝ) * ((d.val + 1 : ℕ) : ℝ) ≤
                expRank P (σ ⟨p.length + d.val, by omega⟩) := fun d => by
            have hg := expRank_sub_ge_two_thirds_mul hord hnb3 (p.length - 1) (d.val + 1) (by omega)
            have heq : (⟨p.length - 1 + (d.val + 1), by omega⟩ : Fin n) = ⟨p.length + d.val, by omega⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [heq] at hg
            dsimp only [namedElem, iLast]; linarith
          have hsum_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) fun d _ => hterm d
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum] at hsum_le
          have htri : (∑ d : Fin k, ((d.val + 1 : ℕ) : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
            have hnat : 2 * (∑ d : Fin k, (d.val + 1)) = k * (k + 1) := by
              rw [Fin.sum_univ_eq_sum_range (fun m => m + 1) k]
              clear hsum_le hterm hpart htot_sum hdiff hval hat htl_le htl_lt
              induction k with
              | zero => simp
              | succ r ihr => rw [Finset.sum_range_succ, mul_add, ihr]; ring
            have hcast : 2 * (∑ d : Fin k, ((d.val + 1 : ℕ) : ℝ)) = (k : ℝ) * ((k : ℝ) + 1) := by
              exact_mod_cast hnat
            linarith
          rw [htri] at hsum_le; linarith
        have hrhs_eq : (rhs12 : ℝ) = 6 * (n : ℝ) * ((n : ℝ) + 1) - 4 * (k : ℝ) * ((k : ℝ) + 1) := by
          dsimp only [rhs12]
          rw [show (Int.sub ((6 * n * (n + 1) : ℕ) : ℤ) ((4 * k * (k + 1) : ℕ) : ℤ)) =
            ((6 * n * (n + 1) : ℕ) : ℤ) - ((4 * k * (k + 1) : ℕ) : ℤ) from rfl]
          push_cast; ring
        have hatom_le : ((-(rhs12 * (w : ℤ)) : ℤ) : ℝ) +
            12 * (w : ℝ) * ((∑ j : Fin p.length, expRank P (namedElem σ hpa j)) +
              (k : ℝ) * expRank P (namedElem σ hpa iLast)) ≤ 0 := by
          push_cast; rw [hrhs_eq]
          have hsum_le : (∑ j : Fin p.length, expRank P (namedElem σ hpa j)) +
              (k : ℝ) * expRank P (namedElem σ hpa iLast) ≤
              (n : ℝ) * ((n : ℝ) + 1) / 2 - (k : ℝ) * ((k : ℝ) + 1) / 3 := by linarith
          have := mul_le_mul_of_nonneg_left hsum_le (show (0 : ℝ) ≤ 12 * (w : ℝ) by linarith)
          linarith
        exact ⟨by linarith [hdiff, hatom_le, htl_le], fun hst => by simp only [hasStrictInvTerm] at hst; linarith [hdiff, hatom_le, htl_lt hst]⟩
      | minUb i =>
        simp only [atomValid, Bool.and_eq_true] at hat
        have hi : i + 1 ≤ p.length := Nat.ble_eq.mp hat.1
        have hpi0 : getNat p i = 0 := Nat.beq_eq.mp hat.2
        let ii : Fin p.length := ⟨i, by omega⟩
        set ub : ℕ := match hasSuccInPrefix p i with | true => n | false => n + 1
        have hdiff := hdiff_spec (-(((12 * ub : ℕ) : ℤ) * (w : ℤ)))
          (fun k => if k = ii then 24 * (w : ℤ) else 0)
          (fun _ => 0)
          (by simp [spec1, addAtomSpec, hp0, ub]; exact Int.sub_eq_add_neg)
          (fun k => by
            simp only [spec1, addAtomSpec]
            rw [getInt_addAt _ i _ k.val (by omega)]
            have hiff : k.val = i ↔ k = ii := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp [hiff])
          (fun _ => by simp [spec1, addAtomSpec])
        simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hdiff
        have hrsum : (∑ k : Fin p.length,
              ((if k = ii then 24 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k)) =
            24 * (w : ℝ) * expRank P (namedElem σ hpa ii) := by
          rw [Finset.sum_eq_single ii (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp
        rw [hrsum] at hdiff
        have hmin_i := isMin_of_predMask_zero hpa hpm hlin (i := ii) hpi0
        have h2le := two_mul_expRank_minimal_le hmin_i
        have hub_bound : 2 * expRank P (namedElem σ hpa ii) ≤ (ub : ℝ) := by
          dsimp only [ub]
          cases hs : hasSuccInPrefix p i
          · have hnn : (0 : ℝ) ≤ ((succSet (namedElem σ hpa ii)).card : ℝ) := Nat.cast_nonneg _
            push_cast; linarith
          · -- Extract `j < p.length` with `hasBit (getNat p j) i = true`!
            unfold hasSuccInPrefix at hs
            obtain ⟨mask, hmem_p, hbit⟩ := List.any_eq_true.mp hs
            obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem_p
            have hget_j : getNat p j = mask := by
              rw [getNat_eq_getElem p j hj_lt, hj_eq]
            have hlt_ij : namedElem σ hpa ii < namedElem σ hpa ⟨j, hj_lt⟩ :=
              (hpm.2 ii ⟨j, hj_lt⟩).mpr (by rw [hget_j]; exact hbit)
            have hsc : 1 ≤ (succSet (namedElem σ hpa ii)).card :=
              Finset.one_le_card.mpr ⟨namedElem σ hpa ⟨j, hj_lt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_ij⟩⟩
            have hcast : (1 : ℝ) ≤ ((succSet (namedElem σ hpa ii)).card : ℝ) := by exact_mod_cast hsc
            linarith
        have hatom_le : ((-(((12 * ub : ℕ) : ℤ) * (w : ℤ)) : ℤ) : ℝ) +
            24 * (w : ℝ) * expRank P (namedElem σ hpa ii) ≤ 0 := by
          push_cast
          have := mul_le_mul_of_nonneg_left hub_bound (show (0 : ℝ) ≤ 12 * (w : ℝ) by linarith)
          linarith
        exact ⟨by linarith [hdiff, hatom_le, htl_le], fun hst => by simp only [hasStrictInvTerm] at hst; linarith [hdiff, hatom_le, htl_lt hst]⟩
      | min2 i =>
        simp only [atomValid, Bool.and_eq_true] at hat
        have hi1 : 1 ≤ i := Nat.ble_eq.mp hat.1.1
        have hi : i + 1 ≤ p.length := Nat.ble_eq.mp hat.1.2
        have hpi0 : getNat p i = 0 := Nat.beq_eq.mp hat.2
        let ii : Fin p.length := ⟨i, by omega⟩
        have hdiff := hdiff_spec (24 * (w : ℤ))
          (fun k => if k = ii then -12 * (w : ℤ) else 0)
          (fun _ => 0)
          (by simp [spec1, addAtomSpec])
          (fun k => by
            simp only [spec1, addAtomSpec]
            rw [getInt_addAt _ i _ k.val (by omega)]
            have hiff : k.val = i ↔ k = ii := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp [hiff])
          (fun _ => by simp [spec1, addAtomSpec])
        simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hdiff
        have hrsum : (∑ k : Fin p.length,
              ((if k = ii then -12 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k)) =
            -12 * (w : ℝ) * expRank P (namedElem σ hpa ii) := by
          rw [Finset.sum_eq_single ii (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp
        rw [hrsum] at hdiff
        have hmin_i := isMin_of_predMask_zero hpa hpm hlin (i := ii) hpi0
        have hp1_le : prob P (fun f : LinExt P => rank f (namedElem σ hpa ii) = 1) ≤ 1 / 3 := by
          have hsub : prob P (fun f : LinExt P => rank f (namedElem σ hpa ii) = 1) ≤
              probLt P (σ ⟨(i - 1) + 1, by omega⟩) (σ ⟨i - 1, by omega⟩) := by
            refine prob_mono fun f hr1 => ?_
            have heq_ii : σ ⟨(i - 1) + 1, by omega⟩ = namedElem σ hpa ii :=
              congrArg σ (Fin.ext (by dsimp [namedElem, ii]; omega))
            rw [heq_ii]
            have hpos := rank_pos f (σ ⟨i - 1, by omega⟩)
            have hne : rank f (namedElem σ hpa ii) ≠ rank f (σ ⟨i - 1, by omega⟩) := fun h => by
              have := congrArg Fin.val (σ.injective ((rank_eq_rank_iff f _ _).mp h))
              dsimp [namedElem, ii] at this; omega
            rw [← rank_lt_rank_iff]; omega
          have hcon := (consec_probLt_and_strict_of_le_third hord hnb3 (show (i - 1) + 1 < n by omega)).1
          linarith
        have hge2 := expRank_ge_two_of_min_firstSlot_le_third hmin_i hp1_le
        have hatom_le : ((24 * (w : ℤ) : ℤ) : ℝ) + -12 * (w : ℝ) * expRank P (namedElem σ hpa ii) ≤ 0 := by
          push_cast
          have := mul_le_mul_of_nonneg_left hge2 (show (0 : ℝ) ≤ 12 * (w : ℝ) by linarith)
          linarith
        exact ⟨by linarith [hdiff, hatom_le, htl_le], fun hst => by simp only [hasStrictInvTerm] at hst; linarith [hdiff, hatom_le, htl_lt hst]⟩
      | twoM i j =>
        simp only [atomValid, Bool.and_eq_true] at hat
        have hij : i + 1 ≤ j := Nat.ble_eq.mp hat.1.1.1
        have hj : j + 1 ≤ p.length := Nat.ble_eq.mp hat.1.1.2
        have hpi0 : getNat p i = 0 := Nat.beq_eq.mp hat.1.2
        have hbit : hasBit (getNat p j) i = true := hat.2
        let ii : Fin p.length := ⟨i, by omega⟩
        let jj : Fin p.length := ⟨j, by omega⟩
        have hdiff := hdiff_spec 0
          (fun k => (if k = ii then 24 * (w : ℤ) else 0) + (if k = jj then -12 * (w : ℤ) else 0))
          (fun _ => 0)
          (by simp [spec1, addAtomSpec])
          (fun k => by
            simp only [spec1, addAtomSpec]
            rw [getInt_addAt _ j _ k.val (by
              have hadd : ∀ (xs : List ℤ) (idx : ℕ) (d : ℤ), (addAt xs idx d).length = xs.length := by
                intro xs; induction xs with
                | nil => intro _ _; rfl
                | cons _ _ ihx => intro idx d; cases idx <;> simp [addAt, ihx]
              rw [hadd, hr0]; omega),
              getInt_addAt _ i _ k.val (by omega)]
            have hiffi : k.val = i ↔ k = ii := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            have hiffj : k.val = j ↔ k = jj := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp only [hiffi, hiffj, Int.mul_def]; ring)
          (fun _ => by simp [spec1, addAtomSpec])
        simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add] at hdiff
        have hrsum : (∑ k : Fin p.length,
              (((if k = ii then 24 * (w : ℤ) else 0) + (if k = jj then -12 * (w : ℤ) else 0) : ℤ) : ℝ) *
                expRank P (namedElem σ hpa k)) =
            12 * (w : ℝ) * (2 * expRank P (namedElem σ hpa ii) - expRank P (namedElem σ hpa jj)) := by
          have hsplit : ∀ k : Fin p.length,
              (((if k = ii then 24 * (w : ℤ) else 0) + (if k = jj then -12 * (w : ℤ) else 0) : ℤ) : ℝ) *
                expRank P (namedElem σ hpa k) =
              ((if k = ii then 24 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k) +
              ((if k = jj then -12 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k) := fun k => by
            push_cast; ring
          simp_rw [hsplit]; rw [Finset.sum_add_distrib]
          rw [Finset.sum_eq_single ii (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          rw [Finset.sum_eq_single jj (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp; ring
        rw [hrsum] at hdiff
        have hmin_i := isMin_of_predMask_zero hpa hpm hlin (i := ii) hpi0
        have hlt_ij : namedElem σ hpa ii < namedElem σ hpa jj := (hpm.2 ii jj).mpr hbit
        have h2m := expRank_ge_two_mul_of_min_lt hmin_i hlt_ij
        have hatom_le : 12 * (w : ℝ) * (2 * expRank P (namedElem σ hpa ii) - expRank P (namedElem σ hpa jj)) ≤ 0 := by
          have := mul_le_mul_of_nonneg_left (show 2 * expRank P (namedElem σ hpa ii) - expRank P (namedElem σ hpa jj) ≤ 0 by linarith)
            (show (0 : ℝ) ≤ 12 * (w : ℝ) by linarith)
          linarith
        exact ⟨by linarith [hdiff, hatom_le, htl_le], fun hst => by simp only [hasStrictInvTerm] at hst; linarith [hdiff, hatom_le, htl_lt hst]⟩
      | jump i =>
        simp only [atomValid, Bool.and_eq_true] at hat
        have hi : i + 2 ≤ p.length := Nat.ble_eq.mp hat.1
        have hpi1 : getNat p (i + 1) = 0 := Nat.beq_eq.mp hat.2
        let i0 : Fin p.length := ⟨i, by omega⟩
        let i1 : Fin p.length := ⟨i + 1, by omega⟩
        have hdiff := hdiff_spec (4 * (w : ℤ))
          (fun k => (if k = i0 then 15 * (w : ℤ) else 0) + (if k = i1 then -12 * (w : ℤ) else 0))
          (fun _ => 0)
          (by simp [spec1, addAtomSpec])
          (fun k => by
            simp only [spec1, addAtomSpec]
            rw [getInt_addAt _ (i + 1) _ k.val (by
              have hadd : ∀ (xs : List ℤ) (idx : ℕ) (d : ℤ), (addAt xs idx d).length = xs.length := by
                intro xs; induction xs with
                | nil => intro _ _; rfl
                | cons _ _ ihx => intro idx d; cases idx <;> simp [addAt, ihx]
              rw [hadd, hr0]; omega),
              getInt_addAt _ i _ k.val (by omega)]
            have hiff0 : k.val = i ↔ k = i0 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            have hiff1 : k.val = i + 1 ↔ k = i1 := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
            simp only [hiff0, hiff1, Int.mul_def]; ring)
          (fun _ => by simp [spec1, addAtomSpec])
        simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero] at hdiff
        have hrsum : (∑ k : Fin p.length,
              (((if k = i0 then 15 * (w : ℤ) else 0) + (if k = i1 then -12 * (w : ℤ) else 0) : ℤ) : ℝ) *
                expRank P (namedElem σ hpa k)) =
            (w : ℝ) * (15 * expRank P (namedElem σ hpa i0) - 12 * expRank P (namedElem σ hpa i1)) := by
          have hsplit : ∀ k : Fin p.length,
              (((if k = i0 then 15 * (w : ℤ) else 0) + (if k = i1 then -12 * (w : ℤ) else 0) : ℤ) : ℝ) *
                expRank P (namedElem σ hpa k) =
              ((if k = i0 then 15 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k) +
              ((if k = i1 then -12 * (w : ℤ) else 0 : ℤ) : ℝ) * expRank P (namedElem σ hpa k) := fun k => by
            push_cast; ring
          simp_rw [hsplit]; rw [Finset.sum_add_distrib]
          rw [Finset.sum_eq_single i0 (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          rw [Finset.sum_eq_single i1 (fun b _ hb => by simp [hb]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp; ring
        rw [hrsum] at hdiff
        have hmin1 := isMin_of_predMask_zero hpa hpm hlin (i := i1) hpi1
        have h1 : ¬ namedElem σ hpa i0 ≤ namedElem σ hpa i1 := fun h => by
          rcases lt_or_eq_of_le h with hlt' | heq
          · exact hmin1 _ hlt'
          · have := congrArg Fin.val (σ.injective heq); simp [i0, i1] at this
        have h2 : ¬ namedElem σ hpa i1 ≤ namedElem σ hpa i0 := fun h => by
          rcases lt_or_eq_of_le h with hlt' | heq
          · have := Fin.lt_def.mp (hlin hlt'); simp [namedElem, i0, i1] at this
          · have := congrArg Fin.val (σ.injective heq); simp [i0, i1] at this
        have hcon := (consec_probLt_and_strict_of_le_third hord hnb3 (show i + 1 < n by omega)).1
        have hjp := lem_min_jump_third h1 h2 hmin1 (le_trans hcon hnb3)
        have hatom_le : ((4 * (w : ℤ) : ℤ) : ℝ) +
            (w : ℝ) * (15 * expRank P (namedElem σ hpa i0) - 12 * expRank P (namedElem σ hpa i1)) ≤ 0 := by
          push_cast
          have := mul_le_mul_of_nonneg_left (show 4 + 15 * expRank P (namedElem σ hpa i0) - 12 * expRank P (namedElem σ hpa i1) ≤ 0 by linarith)
            hw_nn
          linarith
        exact ⟨by linarith [hdiff, hatom_le, htl_le], fun hst => by simp only [hasStrictInvTerm] at hst; linarith [hdiff, hatom_le, htl_lt hst]⟩

/-! ## 5. Leaf and Tree Soundness (`checkSmallKill_sound`, `checkStructKill_sound`, `checkSmallTree_sound`) -/

/-- Soundness of `checkSmallKill`: kills any matching poset `P` of size `n` under `N(P, σ) < 1 / 3`
    and duality `h_0 + h_{n-1} ≤ n + 1`. -/
theorem checkSmallKill_sound {σ : Fin (Fintype.card P) ≃ P} {p : List ℕ}
    (hord : IsExpectedRankOrder P σ) (hlt : neighborBalance P σ < 1 / 3)
    (hpa : p.length ≤ Fintype.card P) (hpm : PrefixMatches σ p hpa)
    (hdual : ∀ h0 : 0 < Fintype.card P,
      expRank P (σ ⟨0, h0⟩) + expRank P (σ ⟨Fintype.card P - 1, by omega⟩) ≤
        (Fintype.card P : ℝ) + 1)
    {terms : List (SmallAtom × ℕ)} {strictOk : Bool}
    (hok : checkSmallKill p (Fintype.card P) terms strictOk = true) :
    False := by
  classical
  let n := Fintype.card P
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_of_lt hlt
  have hlin : IsLinExt σ.symm := isLinExt_symm_of_le_third hord hnb3
  unfold checkSmallKill at hok
  have hble_t : Nat.ble p.length n = true := Nat.ble_eq.mpr hpa
  have hble_t' : Nat.ble p.length (Fintype.card P) = true := hble_t
  rw [hble_t'] at hok
  dsimp only at hok
  cases hval : allTermsValid p n terms
  · have hval' : allTermsValid p (Fintype.card P) terms = false := hval
    rw [hval'] at hok; simp at hok
  · have hval' : allTermsValid p (Fintype.card P) terms = true := hval
    rw [hval'] at hok
    have hsr_ok : (if strictOk then hasStrictInvTerm terms else true) = true ∧
        checkChainsDFS (compileSmallTerms p n terms).p.length
          (fullMask (compileSmallTerms p n terms).p.length)
          (ideals (compileSmallTerms p n terms).p)
          (buildTrans (compileSmallTerms p n terms) (ideals (compileSmallTerms p n terms).p))
          (buildBwd (fullMask (compileSmallTerms p n terms).p.length)
            (buildTrans (compileSmallTerms p n terms) (ideals (compileSmallTerms p n terms).p)))
          strictOk (n - (compileSmallTerms p n terms).p.length) 0
          (svecInit (compileSmallTerms p n terms) (ideals (compileSmallTerms p n terms).p)) = true := by
      have hm := (compileSmallTerms_meta p n terms).1
      cases strictOk
      · exact ⟨rfl, by rw [hm]; exact hok⟩
      · dsimp only at hok; cases hs : hasStrictInvTerm terms
        · rw [hs] at hok; simp at hok
        · rw [hs] at hok; exact ⟨rfl, by rw [hm]; exact hok⟩
    obtain ⟨hsr, hok'⟩ := hsr_ok
    set spec := compileSmallTerms p n terms
    have hmeta := compileSmallTerms_meta p n terms
    have hsp_p : spec.p = p := hmeta.1
    have hsp_le : spec.p.length ≤ n := by rw [hsp_p]; exact hpa
    have hbonus0 : spec.bonus = 0 := hmeta.2.2.2
    have hvalid_p : ∀ i < spec.p.length, ∀ k, hasBit (getNat spec.p i) k = true → k < i := by
      rw [hsp_p]; exact hpm.1
    have hpm_sp : PrefixMatches σ spec.p hsp_le := by
      revert hsp_le; rw [hsp_p]; intro _; exact hpm
    have hexp := expect_compileSmallTerms_le hord hlt hpa hpm hdual hval
    -- Show the total integer sum `∑ f : LinExt P, smallExtScore spec σ hsp_le f` satisfies `checkFiberSign strictOk`!
    have hids := ideals_pairwise_and_mem hvalid_p
    have h0_id : 0 ∈ ideals spec.p := (hids.2 0).mpr ⟨fun _ h => by simp [hasBit_zero] at h,
      fun _ _ h => by simp [hasBit_zero] at h⟩
    have hinit := svecPlaceInit_sound spec hvalid_p (ideals spec.p) (acc := .cons 0 1 spec.base .nil)
      (fun _ h => h) (by simp [SVecSorted, SVec.keys])
      (fun m hm => by simp [SVec.keys] at hm; rw [hm]; exact h0_id)
    have hv0_sup_vec : ∀ m, m ∉ ideals spec.p → svecEval (svecInit spec (ideals spec.p)) m = (0, 0) :=
      fun m hm => by
        by_contra hne
        have hmem_k : m ∈ (svecInit spec (ideals spec.p)).keys := by
          have hs : SVecSorted (svecInit spec (ideals spec.p)) := hinit.1
          generalize svecInit spec (ideals spec.p) = sv at hne hs ⊢
          clear hm hinit hok hok' hsr hids
          induction sv with
          | nil => exact (hne rfl).elim
          | cons j c b tl ihtl =>
            simp only [SVec.keys, List.mem_cons]
            by_cases hjm : j = m
            · exact Or.inl hjm.symm
            · right; apply ihtl
              · unfold svecEval svecLookup at hne
                have h1 : Nat.beq j m = false := natBeq_eq_false_iff.mpr hjm
                simp only [h1] at hne
                cases h2 : Nat.ble (Nat.succ m) j
                · rw [h2] at hne; exact hne
                · simp [h2] at hne
              · exact (List.pairwise_cons.mp hs).2
        exact hm (hinit.2.1 m hmem_k)
    have hsum_sign : if strictOk then (0 : ℤ) ≤ ∑ f : LinExt P, smallExtScore spec σ hsp_le f
        else (0 : ℤ) < ∑ f : LinExt P, smallExtScore spec σ hsp_le f := by
      by_cases hlt_n : spec.p.length < n
      · -- Case `a < n`: fiberwise sum over `e_ext : LinExt (Exterior σ a)`!
        rw [← Finset.sum_fiberwise_of_maps_to (g := restrictExt σ spec.p.length)
          (t := (Finset.univ : Finset (LinExt (Exterior σ spec.p.length))))
          (fun _ _ => Finset.mem_univ _)]
        have hfib_ok : ∀ e_ext : LinExt (Exterior σ spec.p.length),
            if strictOk then
              (0 : ℤ) ≤ ∑ f ∈ Finset.univ.filter (fun f : LinExt P => restrictExt σ spec.p.length f = e_ext),
                smallExtScore spec σ hsp_le f
            else
              (0 : ℤ) < ∑ f ∈ Finset.univ.filter (fun f : LinExt P => restrictExt σ spec.p.length f = e_ext),
                smallExtScore spec σ hsp_le f := by
          intro e_ext
          have hrestr : (-1 : ℤ) < (predMask σ (le_of_lt hlt_n)
              (e_ext.1.symm ⟨0, by rw [card_exterior σ (le_of_lt hlt_n)]; omega⟩).1 : ℤ) := by omega
          obtain ⟨steps, hpath, hsum_le, hfib⟩ :=
            fiber_sum_extScore spec hlt_n hpm_sp hlin e_ext hrestr
          have hrew : (∑ f ∈ Finset.univ.filter (fun f : LinExt P => restrictExt σ spec.p.length f = e_ext),
              smallExtScore spec σ hsp_le f) =
              ∑ f ∈ Finset.univ.filter (fun f : LinExt P => restrictExt σ spec.p.length f = e_ext),
                extScore spec σ hlt_n f :=
            Finset.sum_congr rfl fun f _ => smallExtScore_eq_extScore spec σ hlt_n hbonus0 f
          rw [hrew, hfib]
          have hv0_filt : vecFilter spec.p.length 0 (svecEval (svecInit spec (ideals spec.p))) =
              svecEval (svecInit spec (ideals spec.p)) := by
            have hsub0 : ∀ m, submask spec.p.length 0 m = true := fun m => by
              rw [submask_iff]; intro _ _ h; simp [hasBit_zero] at h
            ext m <;> (unfold vecFilter; simp [hsub0 m])
          have hexp_st := expandStepsToChain_props spec hvalid_p (-1) steps 0 (n - spec.p.length)
            (svecEval (svecInit spec (ideals spec.p))) h0_id hpath hsum_le hv0_sup_vec hv0_filt
          rw [← hexp_st.2.2.2]
          have hdfs_ok : checkChainsDFS spec.p.length (fullMask spec.p.length) (ideals spec.p)
              (buildTrans spec (ideals spec.p))
              (buildBwd (fullMask spec.p.length) (buildTrans spec (ideals spec.p)))
              strictOk (n - spec.p.length) 0 (svecInit spec (ideals spec.p)) = true := hok'
          have hck := checkChainsDFS_sound spec hvalid_p strictOk (n - spec.p.length) 0
            (svecInit spec (ideals spec.p)) hinit.1 hinit.2.1 hdfs_ok
            (expandStepsToChain 0 steps (n - spec.p.length))
            hexp_st.1 hexp_st.2.1 hexp_st.2.2.1
          exact (checkFiberSign_iff strictOk _).mp hck
        have hne : (Finset.univ : Finset (LinExt (Exterior σ spec.p.length))).Nonempty :=
          Finset.univ_nonempty_iff.mpr (linExt_nonempty _)
        cases strictOk
        · exact Finset.sum_pos (fun e _ => hfib_ok e) hne
        · exact Finset.sum_nonneg (fun e _ => hfib_ok e)
      · -- Case `a = n` (`k = 0`): direct `total_sum_extScore_full`!
        have ha_eq : spec.p.length = n := by omega
        have htot := total_sum_extScore_full spec ha_eq hbonus0 hpm_sp hlin
        have hsum_eq : (∑ f : LinExt P, smallExtScore spec σ hsp_le f) =
            (svecEval (svecInit spec (ideals spec.p)) (fullMask spec.p.length)).2 := by
          simpa [smallExtScore] using htot
        rw [hsum_eq]
        have hzero : n - spec.p.length = 0 := by omega
        have hdfs_ok : checkChainsDFS spec.p.length (fullMask spec.p.length) (ideals spec.p)
            (buildTrans spec (ideals spec.p))
            (buildBwd (fullMask spec.p.length) (buildTrans spec (ideals spec.p)))
            strictOk 0 0 (svecInit spec (ideals spec.p)) = true := by
          rwa [hzero] at hok'
        simp only [checkChainsDFS, svecGetScore_eq] at hdfs_ok
        exact (checkFiberSign_iff strictOk _).mp hdfs_ok
    -- Derive contradiction between `hsum_sign` and `hexp`!
    have hcast : expect P (fun f => (smallExtScore spec σ hsp_le f : ℝ)) =
        ((∑ f : LinExt P, smallExtScore spec σ hsp_le f : ℤ) : ℝ) / (linExtCard P : ℝ) := by
      unfold expect; push_cast; rfl
    have hcard_pos := linExtCard_pos_real P
    cases strictOk
    · have hexp_pos : (0 : ℝ) < expect P (fun f => (smallExtScore spec σ hsp_le f : ℝ)) := by
        rw [hcast]; exact div_pos (Int.cast_pos.mpr hsum_sign) hcard_pos
      linarith [hexp.1]
    · have hexp_nn : (0 : ℝ) ≤ expect P (fun f => (smallExtScore spec σ hsp_le f : ℝ)) := by
        rw [hcast]; exact div_nonneg (by exact_mod_cast hsum_sign) hcard_pos.le
      have hexp_lt : expect P (fun f => (smallExtScore spec σ hsp_le f : ℝ)) < 0 := hexp.2 hsr
      linarith

/-- Soundness of `checkStructKill`: rejects any matching complete poset of size `n` that has
    `≥ 2` minima, `≥ 2` maxima, and width `≥ 3` (`¬ HasWidthLeTwo P`). -/
theorem checkStructKill_sound {σ : Fin (Fintype.card P) ≃ P} {p : List ℕ}
    (hord : IsExpectedRankOrder P σ) (hlt : neighborBalance P σ < 1 / 3)
    (hnoMin : ∀ m : P, ¬ ∀ x : P, m ≤ x) (hnoMax : ∀ m : P, ¬ ∀ x : P, x ≤ m)
    (hw3 : ¬ HasWidthLeTwo P)
    (hpa : p.length ≤ Fintype.card P) (hpm : PrefixMatches σ p hpa)
    (hok : checkStructKill p (Fintype.card P) = true) :
    False := by
  classical
  let n := Fintype.card P
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_of_lt hlt
  have hlin : IsLinExt σ.symm := isLinExt_symm_of_le_third hord hnb3
  unfold checkStructKill at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hok
  have hlen : p.length = n := Nat.beq_eq.mp hok.1
  rcases hok.2 with (hmin_le1 | hmax_le1) | hno_ac3
  · -- `countMinima p ≤ 1`: contradicts `hnoMin` (there are `≥ 2` distinct minimal elements)!
    have hle1 : countMinima p ≤ 1 := Nat.ble_eq.mp hmin_le1
    have hcount_eq : countMinima p = (Finset.univ.filter fun i : Fin p.length => getNat p i.val = 0).card := by
      have h1 : ∀ (l : List ℕ), (Finset.univ.filter fun i : Fin l.length => getNat l i.val = 0).card = countMinima l := by
        intro l; induction l with
        | nil => simp [countMinima]
        | cons x xs ihx =>
          simp only [countMinima]
          rw [show (x :: xs).length = xs.length + 1 from rfl, Fin.card_filter_univ_succ]
          have hget0 : getNat (x :: xs) 0 = x := rfl
          have hgetS : ∀ i : Fin xs.length, getNat (x :: xs) i.succ.val = getNat xs i.val := fun _ => rfl
          simp only [hgetS, ihx]
          cases hx : Nat.beq x 0
          · rw [ite_eq_right (by change ¬getNat (x :: xs) 0 = 0; rw [hget0]; exact natBeq_eq_false_iff.mp hx)]
          · rw [ite_eq_left (by change getNat (x :: xs) 0 = 0; rw [hget0]; exact Nat.beq_eq.mp hx), add_comm]
      exact (h1 p).symm
    -- Find two distinct minimal elements `m1 ≠ m2` in `P`!
    have hex_m1 : ∃ m1 : P, ∀ u : P, ¬ u < m1 := by
      have : Nonempty P := by by_contra h; exact hw3 fun x _ _ => ((not_nonempty_iff.mp h).false x).elim
      obtain ⟨m1, _, hm1⟩ := (Finset.univ : Finset P).exists_minimal Finset.univ_nonempty
      exact ⟨m1, fun u hu => ne_of_lt hu (le_antisymm (le_of_lt hu) (hm1 (Finset.mem_univ u) (le_of_lt hu)))⟩
    obtain ⟨m1, hm1⟩ := hex_m1
    have hex_not : ∃ y : P, ¬ m1 ≤ y := by by_contra hall; push Not at hall; exact hnoMin m1 hall
    let S := Finset.univ.filter fun y : P => ¬ m1 ≤ y
    obtain ⟨m2, hm2S, hm2min⟩ := S.exists_minimal (by
      obtain ⟨y, hy⟩ := hex_not; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩)
    have hnot12 : ¬ m1 ≤ m2 := (Finset.mem_filter.mp hm2S).2
    have hm2 : ∀ u : P, ¬ u < m2 := fun u hu => by
      by_cases h1u : m1 ≤ u
      · exact hnot12 (le_trans h1u (le_of_lt hu))
      · exact ne_of_lt hu (le_antisymm (le_of_lt hu)
          (hm2min (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1u⟩) (le_of_lt hu)))
    have hm12_ne : m1 ≠ m2 := fun h => hnot12 (h ▸ le_rfl)
    have hzero_of_min : ∀ x : P, (∀ u : P, ¬ u < x) → getNat p (σ.symm x).val = 0 := fun x hx => by
      apply Nat.eq_of_testBit_eq; intro k
      rw [← hasBit_eq_testBit, Nat.zero_testBit]
      cases hb : hasBit (getNat p (σ.symm x).val) k
      · rfl
      · exfalso
        have hk_lt : k < (σ.symm x).val := hpm.1 (σ.symm x).val (by omega) k hb
        have hlt_x := (hpm.2 ⟨k, by omega⟩ ⟨(σ.symm x).val, by omega⟩).mpr hb
        change σ ⟨k, by omega⟩ < σ (σ.symm x) at hlt_x
        rw [Equiv.apply_symm_apply] at hlt_x
        exact hx _ hlt_x
    let i1 : Fin p.length := ⟨(σ.symm m1).val, by omega⟩
    let i2 : Fin p.length := ⟨(σ.symm m2).val, by omega⟩
    have hi12 : i1 ≠ i2 := fun h => hm12_ne (σ.symm.injective (Fin.ext (congrArg (fun x : Fin p.length => x.val) h)))
    have hsub : ({i1, i2} : Finset (Fin p.length)) ⊆
        Finset.univ.filter fun i : Fin p.length => getNat p i.val = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hi with rfl | rfl
      · exact hzero_of_min m1 hm1
      · exact hzero_of_min m2 hm2
    have hcard2 := Finset.card_le_card hsub
    rw [Finset.card_pair hi12, ← hcount_eq] at hcard2; omega
  · -- `countMaxima p ≤ 1`: contradicts `hnoMax` (there are `≥ 2` distinct maximal elements)!
    have hle1 : countMaxima p ≤ 1 := Nat.ble_eq.mp hmax_le1
    have hcount_eq : ∀ k ≤ p.length,
        countMaximaAux p k = (Finset.univ.filter fun i : Fin p.length =>
          i.val < k ∧ hasSuccInPrefix p i.val = false).card := by
      intro k; induction k with
      | zero => intro _; simp [countMaximaAux]
      | succ k ihk =>
        intro hk
        simp only [countMaximaAux]
        have hsplit : (Finset.univ.filter fun i : Fin p.length => i.val < k + 1 ∧ hasSuccInPrefix p i.val = false) =
            (Finset.univ.filter fun i : Fin p.length => i.val < k ∧ hasSuccInPrefix p i.val = false) ∪
            (if hasSuccInPrefix p k = false then {⟨k, hk⟩} else ∅) := by
          ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hs
          · simp only [Finset.mem_singleton, Fin.ext_iff]
            constructor
            · rintro ⟨hlt', hf⟩
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt') with h | h
              · exact Or.inl ⟨h, hf⟩
              · exact Or.inr h
            · rintro (⟨h, hf⟩ | rfl)
              · exact ⟨by omega, hf⟩
              · exact ⟨by omega, hs⟩
          · simp only [Finset.notMem_empty, or_false]
            constructor
            · rintro ⟨hlt', hf⟩
              refine ⟨?_, hf⟩
              by_contra hge; have heq : i.val = k := by omega
              rw [heq] at hf; exact hs hf
            · rintro ⟨h, hf⟩; exact ⟨by omega, hf⟩
        rw [hsplit]
        cases hs : hasSuccInPrefix p k
        · rw [ite_eq_left rfl, Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_singleton_right]; simp)]
          rw [Finset.card_singleton, ihk (by omega)]
        · rw [ite_eq_right (by simp), Finset.union_empty, ihk (by omega)]
    -- Find two distinct maximal elements `M1 ≠ M2` in `P`!
    have hex_M1 : ∃ M1 : P, ∀ u : P, ¬ M1 < u := by
      have : Nonempty P := by by_contra h; exact hw3 fun x _ _ => ((not_nonempty_iff.mp h).false x).elim
      obtain ⟨M1, _, hM1⟩ := (Finset.univ : Finset P).exists_maximal Finset.univ_nonempty
      exact ⟨M1, fun u hu => ne_of_lt hu (le_antisymm (le_of_lt hu) (hM1 (Finset.mem_univ u) (le_of_lt hu)))⟩
    obtain ⟨M1, hM1⟩ := hex_M1
    have hex_not : ∃ y : P, ¬ y ≤ M1 := by by_contra hall; push Not at hall; exact hnoMax M1 hall
    let S := Finset.univ.filter fun y : P => ¬ y ≤ M1
    obtain ⟨M2, hM2S, hM2max⟩ := S.exists_maximal (by
      obtain ⟨y, hy⟩ := hex_not; exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩)
    have hnot21 : ¬ M2 ≤ M1 := (Finset.mem_filter.mp hM2S).2
    have hM2 : ∀ u : P, ¬ M2 < u := fun u hu => by
      by_cases hu1 : u ≤ M1
      · exact hnot21 (le_trans (le_of_lt hu) hu1)
      · exact ne_of_lt hu (le_antisymm (le_of_lt hu)
          (hM2max (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩) (le_of_lt hu)))
    have hM12_ne : M1 ≠ M2 := fun h => hnot21 (h ▸ le_rfl)
    have hnosucc_of_max : ∀ x : P, (∀ u : P, ¬ x < u) → hasSuccInPrefix p (σ.symm x).val = false := fun x hx => by
      cases hs : hasSuccInPrefix p (σ.symm x).val
      · rfl
      · exfalso
        unfold hasSuccInPrefix at hs
        obtain ⟨mask, hmem_p, hbit⟩ := List.any_eq_true.mp hs
        obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem_p
        have hget_j : getNat p j = mask := by
          rw [getNat_eq_getElem p j hj_lt, hj_eq]
        have hlt_xj := (hpm.2 ⟨(σ.symm x).val, by omega⟩ ⟨j, hj_lt⟩).mpr (by rw [hget_j]; exact hbit)
        change σ (σ.symm x) < σ ⟨j, by omega⟩ at hlt_xj
        rw [Equiv.apply_symm_apply] at hlt_xj
        exact hx _ hlt_xj
    let i1 : Fin p.length := ⟨(σ.symm M1).val, by omega⟩
    let i2 : Fin p.length := ⟨(σ.symm M2).val, by omega⟩
    have hi12 : i1 ≠ i2 := fun h => hM12_ne (σ.symm.injective (Fin.ext (congrArg (fun x : Fin p.length => x.val) h)))
    have hsub : ({i1, i2} : Finset (Fin p.length)) ⊆
        Finset.univ.filter fun i : Fin p.length => i.val < p.length ∧ hasSuccInPrefix p i.val = false := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt, ?_⟩
      rcases hi with rfl | rfl
      · exact hnosucc_of_max M1 hM1
      · exact hnosucc_of_max M2 hM2
    have hcard2 := Finset.card_le_card hsub
    rw [Finset.card_pair hi12, ← hcount_eq p.length le_rfl] at hcard2
    unfold countMaxima at hle1; omega
  · -- `hasAC3 p = false`: contradicts `hw3` (exists 3 pairwise incomparable elements)!
    unfold HasWidthLeTwo at hw3
    push Not at hw3
    obtain ⟨x, y, z, hxy, hyx, hxz, hzx, hyz, hzy⟩ := hw3
    -- Sort `{x, y, z}` by `σ.symm` into `i < j < k < p.length`!
    have hsort3 : ∃ a b c : P, (σ.symm a).val < (σ.symm b).val ∧ (σ.symm b).val < (σ.symm c).val ∧
        ¬ a ≤ b ∧ ¬ a ≤ c ∧ ¬ b ≤ c := by
      have hne_xy : (σ.symm x).val ≠ (σ.symm y).val := fun h => hxy (le_of_eq (σ.symm.injective (Fin.ext h)))
      have hne_xz : (σ.symm x).val ≠ (σ.symm z).val := fun h => hxz (le_of_eq (σ.symm.injective (Fin.ext h)))
      have hne_yz : (σ.symm y).val ≠ (σ.symm z).val := fun h => hyz (le_of_eq (σ.symm.injective (Fin.ext h)))
      rcases lt_or_gt_of_ne hne_xy with h1 | h1 <;>
        rcases lt_or_gt_of_ne hne_xz with h2 | h2 <;>
        rcases lt_or_gt_of_ne hne_yz with h3 | h3
      · exact ⟨x, y, z, h1, h3, hxy, hxz, hyz⟩
      · exact ⟨x, z, y, h2, h3, hxz, hxy, hzy⟩
      · omega
      · exact ⟨z, x, y, h2, h1, hzx, hzy, hxy⟩
      · exact ⟨y, x, z, h1, h2, hyx, hyz, hxz⟩
      · omega
      · exact ⟨y, z, x, h3, h2, hyz, hyx, hzx⟩
      · exact ⟨z, y, x, h3, h1, hzy, hzx, hyx⟩
    obtain ⟨a, b, c, hab, hbc, hnab, hnac, hnbc⟩ := hsort3
    let i := (σ.symm a).val; let j := (σ.symm b).val; let k := (σ.symm c).val
    have hk_lt : k < p.length := by omega
    have hb_ij : hasBit (getNat p j) i = false := by
      cases h : hasBit (getNat p j) i
      · rfl
      · exfalso
        have hlt_ab := (hpm.2 ⟨i, by omega⟩ ⟨j, by omega⟩).mpr h
        change σ (σ.symm a) < σ (σ.symm b) at hlt_ab
        simp only [Equiv.apply_symm_apply] at hlt_ab
        exact hnab (le_of_lt hlt_ab)
    have hb_ik : hasBit (getNat p k) i = false := by
      cases h : hasBit (getNat p k) i
      · rfl
      · exfalso
        have hlt_ac := (hpm.2 ⟨i, by omega⟩ ⟨k, by omega⟩).mpr h
        change σ (σ.symm a) < σ (σ.symm c) at hlt_ac
        simp only [Equiv.apply_symm_apply] at hlt_ac
        exact hnac (le_of_lt hlt_ac)
    have hb_jk : hasBit (getNat p k) j = false := by
      cases h : hasBit (getNat p k) j
      · rfl
      · exfalso
        have hlt_bc := (hpm.2 ⟨j, by omega⟩ ⟨k, by omega⟩).mpr h
        change σ (σ.symm b) < σ (σ.symm c) at hlt_bc
        simp only [Equiv.apply_symm_apply] at hlt_bc
        exact hnbc (le_of_lt hlt_bc)
    -- Show `hasAC3 p = true` from `i < j < k < p.length` and `hb_ij, hb_ik, hb_jk`!
    have hACk : ∀ m, k < m → hasAC3k p i j m = true := by
      intro m; induction m with
      | zero => intro h; omega
      | succ m ihm =>
        intro hm
        unfold hasAC3k
        have hjm : Nat.ble (j + 1) m = true := Nat.ble_eq.mpr (by omega)
        simp only [hjm]
        by_cases hkm : k = m
        · subst hkm; simp [hb_ik, hb_jk]
        · cases hasBit (getNat p m) i <;> cases hasBit (getNat p m) j <;> simp [ihm (by omega)]
    have hACj : ∀ m, j < m → hasAC3j p p.length i m = true := by
      intro m; induction m with
      | zero => intro h; omega
      | succ m ihm =>
        intro hm
        unfold hasAC3j
        have him : Nat.ble (i + 1) m = true := Nat.ble_eq.mpr (by omega)
        simp only [him]
        by_cases hjm : j = m
        · subst hjm; simp [hb_ij, hACk p.length hk_lt]
        · cases hasBit (getNat p m) i <;> cases hasAC3k p i m p.length <;> simp [ihm (by omega)]
    have hACi : ∀ m, i < m → hasAC3i p p.length m = true := by
      intro m; induction m with
      | zero => intro h; omega
      | succ m ihm =>
        intro hm
        unfold hasAC3i
        by_cases him : i = m
        · subst him; simp [hACj p.length (by omega)]
        · cases hasAC3j p p.length m p.length <;> simp [ihm (by omega)]
    have htrue : hasAC3 p = true := hACi p.length (by omega)
    rw [htrue] at hno_ac3; simp at hno_ac3

/-- Helper: extending a matching prefix `p` by `mask := predMask σ hpa (σ ⟨p.length, hlt⟩)`
    preserves `PrefixMatches` and satisfies `mask ∈ ideals p`. -/
lemma prefixMatches_snoc {σ : Fin (Fintype.card P) ≃ P} {p : List ℕ}
    (hpa : p.length < Fintype.card P) (hpm : PrefixMatches σ p (le_of_lt hpa))
    (hlin : IsLinExt σ.symm) :
    let mask := predMask σ (le_of_lt hpa) (σ ⟨p.length, hpa⟩)
    mask ∈ ideals p ∧ PrefixMatches σ (p ++ [mask]) (by simp; omega) := by
  set a := p.length
  set mask := predMask σ (le_of_lt hpa) (σ ⟨a, hpa⟩)
  have hids := ideals_pairwise_and_mem hpm.1
  have hmask_id : mask ∈ ideals p := by
    rw [hids.2]
    refine ⟨fun k hk => ((hasBit_predMask σ (le_of_lt hpa) _ k).mp hk).1, fun i hia hbi => ?_⟩
    rw [submask_iff]; intro k hka hbk
    have hki : namedElem σ (le_of_lt hpa) ⟨k, hka⟩ < namedElem σ (le_of_lt hpa) ⟨i, hia⟩ :=
      (hpm.2 ⟨k, hka⟩ ⟨i, hia⟩).mpr hbk
    have hia' : namedElem σ (le_of_lt hpa) ⟨i, hia⟩ < σ ⟨a, hpa⟩ :=
      ((hasBit_predMask σ (le_of_lt hpa) _ i).mp hbi).2
    rw [hasBit_predMask]; exact ⟨hka, lt_trans hki hia'⟩
  have hget_snoc : ∀ i : ℕ, i < a + 1 →
      getNat (p ++ [mask]) i = if i < a then getNat p i else mask := by
    have haux : ∀ (l : List ℕ) (i : ℕ), i < l.length + 1 →
        getNat (l ++ [mask]) i = if i < l.length then getNat l i else mask := by
      intro l; induction l with
      | nil => intro i hi; cases i with | zero => rfl | succ _ => simp at hi
      | cons x xs ihx =>
        intro i hi; cases i with
        | zero => simp [getNat]
        | succ i' =>
          simp only [List.cons_append, getNat, List.length_cons, Nat.succ_lt_succ_iff]
          exact ihx i' (by simpa using hi)
    exact haux p
  refine ⟨hmask_id, ?_, ?_⟩
  · intro i hi k hbk
    have hlen_snoc : (p ++ [mask]).length = a + 1 := by simp [a]
    rw [hlen_snoc] at hi
    rw [hget_snoc i hi] at hbk
    split_ifs at hbk with hia
    · exact hpm.1 i hia k hbk
    · have hieq : i = a := by omega
      subst hieq
      exact ((hasBit_predMask σ (le_of_lt hpa) _ k).mp hbk).1
  · intro i j
    have hi_lt : i.val < a + 1 := by simpa [a] using i.isLt
    have hj_lt : j.val < a + 1 := by simpa [a] using j.isLt
    rw [hget_snoc j.val hj_lt]
    split_ifs with hja
    · by_cases hia : i.val < a
      · exact hpm.2 ⟨i.val, hia⟩ ⟨j.val, hja⟩
      · have hieq : i.val = a := by omega
        constructor
        · intro hlt
          have := Fin.lt_def.mp (hlin hlt); simp [namedElem] at this; omega
        · intro hbit
          have := hpm.1 j.val hja i.val hbit; omega
    · have hjeq : j.val = a := by omega
      by_cases hia : i.val < a
      · rw [hasBit_predMask]
        have hji : σ ⟨j.val, by omega⟩ = σ ⟨a, hpa⟩ := congrArg σ (Fin.ext hjeq)
        constructor
        · intro hlt; exact ⟨hia, by
            change σ ⟨i.val, _⟩ < σ ⟨j.val, _⟩ at hlt
            rw [hji] at hlt; exact hlt⟩
        · rintro ⟨_, hlt⟩
          change σ ⟨i.val, _⟩ < σ ⟨j.val, _⟩
          rw [hji]; exact hlt
      · have hieq : i.val = a := by omega
        have hij : σ ⟨i.val, by omega⟩ = σ ⟨j.val, by omega⟩ := congrArg σ (Fin.ext (by dsimp only; omega))
        constructor
        · intro hlt; change σ ⟨i.val, _⟩ < σ ⟨j.val, _⟩ at hlt; rw [hij] at hlt; exact (lt_irrefl _ hlt).elim
        · intro hbit
          have := ((hasBit_predMask σ (le_of_lt hpa) _ i.val).mp hbit).1; omega

/-- **Main certificate-tree soundness**: if `checkSmallTree n p tree = true`, then NO reduced
    width `≥ 3` poset `P` of size `n` with `N(P, σ) < 1 / 3` and `h_0 + h_{n-1} ≤ n + 1`
    can match prefix `p`! -/
theorem checkSmallTree_sound {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hlt : neighborBalance P σ < 1 / 3)
    (hnoMin : ∀ m : P, ¬ ∀ x : P, m ≤ x) (hnoMax : ∀ m : P, ¬ ∀ x : P, x ≤ m)
    (hw3 : ¬ HasWidthLeTwo P)
    (hdual : ∀ h0 : 0 < Fintype.card P,
      expRank P (σ ⟨0, h0⟩) + expRank P (σ ⟨Fintype.card P - 1, by omega⟩) ≤
        (Fintype.card P : ℝ) + 1) :
    ∀ (tree : SmallTree) (p : List ℕ) (hpa : p.length ≤ Fintype.card P),
      PrefixMatches σ p hpa →
      checkSmallTree (Fintype.card P) p tree = true →
      False := by
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_of_lt hlt
  have hlin : IsLinExt σ.symm := isLinExt_symm_of_le_third hord hnb3
  -- Mutual induction over `SmallTree` and `SmallList`!
  intro tree
  refine SmallTree.rec
    (motive_1 := fun t =>
      ∀ (p : List ℕ) (hpa : p.length ≤ Fintype.card P),
        PrefixMatches σ p hpa → checkSmallTree (Fintype.card P) p t = true → False)
    (motive_2 := fun cs =>
      ∀ (p : List ℕ) (hpa : p.length < Fintype.card P) (ms : List ℕ),
        checkSmallList (Fintype.card P) p ms cs = true →
        ∀ mask ∈ ms, PrefixMatches σ (p ++ [mask]) (by simp; omega) → False)
    ?_ ?_ ?_ ?_ ?_ tree
  · -- `.struct`
    intro p hpa hpm hok
    exact checkStructKill_sound hord hlt hnoMin hnoMax hw3 hpa hpm hok
  · -- `.kill terms strictOk`
    intro terms strictOk p hpa hpm hok
    exact checkSmallKill_sound hord hlt hpa hpm hdual hok
  · -- `.branch cs`
    intro cs ihcs p hpa hpm hok
    by_cases hlt_n : p.length < Fintype.card P
    · have hsnoc := prefixMatches_snoc hlt_n hpm hlin
      exact ihcs p hlt_n (ideals p) hok _ hsnoc.1 hsnoc.2
    · exfalso
      have hlen_le : ∀ (t : SmallTree) (q : List ℕ),
          checkSmallTree (Fintype.card P) q t = true → q.length ≤ Fintype.card P := by
        intro t
        refine SmallTree.rec
          (motive_1 := fun t' => ∀ q, checkSmallTree (Fintype.card P) q t' = true → q.length ≤ Fintype.card P)
          (motive_2 := fun l => ∀ q ms, checkSmallList (Fintype.card P) q ms l = true →
            ms ≠ [] → q.length + 1 ≤ Fintype.card P)
          ?_ ?_ ?_ ?_ ?_ t
        · intro q h; unfold checkSmallTree checkStructKill at h
          simp only [Bool.and_eq_true] at h; exact le_of_eq (Nat.beq_eq.mp h.1)
        · intro terms strictOk q h; unfold checkSmallTree checkSmallKill at h
          cases hb : Nat.ble q.length (Fintype.card P)
          · rw [hb] at h; simp at h
          · exact Nat.ble_eq.mp hb
        · intro l ihl q h
          unfold checkSmallTree at h
          have h0_in : ∀ (w i : ℕ) (ms acc : List ℕ), 0 ∈ acc → 0 ∈ idealsAux w i ms acc := by
            intro w i ms; induction ms generalizing i with
            | nil => intro _ h0; exact h0
            | cons m ms ihms =>
              intro acc h0; apply ihms; exact (mem_mergeSortedNat _ _).mpr (Or.inl h0)
          have hne : ideals q ≠ [] := fun hemp => by
            have : 0 ∈ ideals q := h0_in q.length 0 q [0] (by simp)
            rw [hemp] at this; simp at this
          have := ihl q (ideals q) h hne; omega
        · intro q ms h hne; cases ms with
          | nil => exact (hne rfl).elim
          | cons _ _ => simp [checkSmallList] at h
        · intro hd tl ihhd _ q ms h hne
          cases ms with
          | nil => exact (hne rfl).elim
          | cons m0 ms0 =>
            unfold checkSmallList at h
            cases h1 : checkSmallTree (Fintype.card P) (q ++ [m0]) hd
            · rw [h1] at h; simp at h
            · have := ihhd (q ++ [m0]) h1; simpa using this
      have h0_in : ∀ (w i : ℕ) (ms acc : List ℕ), 0 ∈ acc → 0 ∈ idealsAux w i ms acc := by
        intro w i ms; induction ms generalizing i with
        | nil => intro _ h0; exact h0
        | cons m ms ihms =>
          intro acc h0; apply ihms; exact (mem_mergeSortedNat _ _).mpr (Or.inl h0)
      have hne : ideals p ≠ [] := fun hemp => by
        have : 0 ∈ ideals p := h0_in p.length 0 p [0] (by simp)
        rw [hemp] at this; simp at this
      unfold checkSmallTree at hok
      cases hms : ideals p with
      | nil => exact hne hms
      | cons m0 ms0 =>
        rw [hms] at hok
        cases cs with
        | nil => simp [checkSmallList] at hok
        | cons hd tl =>
          unfold checkSmallList at hok
          cases h1 : checkSmallTree (Fintype.card P) (p ++ [m0]) hd
          · rw [h1] at hok; simp at hok
          · have := hlen_le hd (p ++ [m0]) h1; simp at this; omega
  · -- `.nil`
    intro p _ ms hok mask hmask _
    cases ms with
    | nil => simp at hmask
    | cons _ _ => simp [checkSmallList] at hok
  · -- `.cons hd tl`
    intro hd tl ihhd ihtl p hpa ms hok mask hmask hpm'
    cases ms with
    | nil => simp at hmask
    | cons m0 ms0 =>
      unfold checkSmallList at hok
      cases h1 : checkSmallTree (Fintype.card P) (p ++ [m0]) hd
      · rw [h1] at hok; simp at hok
      · rw [h1] at hok
        rcases List.mem_cons.mp hmask with rfl | hms0
        · exact ihhd (p ++ [mask]) (by simpa using hpa) hpm' h1
        · exact ihtl p hpa ms0 hok mask hms0 hpm'

/-- Root wrapper: starts from the length-`1` prefix `[0]` (valid for every nonempty poset!). -/
theorem checkSmallTree_root_sound {σ : Fin (Fintype.card P) ≃ P}
    (hord : IsExpectedRankOrder P σ) (hlt : neighborBalance P σ < 1 / 3)
    (hnoMin : ∀ m : P, ¬ ∀ x : P, m ≤ x) (hnoMax : ∀ m : P, ¬ ∀ x : P, x ≤ m)
    (hw3 : ¬ HasWidthLeTwo P) (hn : 1 ≤ Fintype.card P)
    (hdual : ∀ h0 : 0 < Fintype.card P,
      expRank P (σ ⟨0, h0⟩) + expRank P (σ ⟨Fintype.card P - 1, by omega⟩) ≤
        (Fintype.card P : ℝ) + 1)
    {tree : SmallTree} (hok : checkSmallTree (Fintype.card P) [0] tree = true) :
    False := by
  have hnb3 : neighborBalance P σ ≤ 1 / 3 := le_of_lt hlt
  have hlin : IsLinExt σ.symm := isLinExt_symm_of_le_third hord hnb3
  have hpm0 : PrefixMatches σ [0] hn := by
    refine ⟨fun i hi k hk => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; simp [getNat, hasBit_zero] at hk,
      fun i j => by
        have hi0 : i.val = 0 := by have := i.isLt; simp only [List.length_singleton] at this; omega
        have hj0 : j.val = 0 := by have := j.isLt; simp only [List.length_singleton] at this; omega
        have hij : i = j := Fin.ext (by omega)
        subst hij
        simp [getNat, hasBit_zero]⟩
  exact checkSmallTree_sound hord hlt hnoMin hnoMax hw3 hdual tree [0] hn hpm0 hok

end AtomAndTreeSoundness

end PosetNeighbors0311
