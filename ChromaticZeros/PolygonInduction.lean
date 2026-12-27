module

public import ChromaticZeros.PolygonStep

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

open Finset BigOperators
open scoped Classical

/-! ## Unpacking `checkEvalSlacks` and pure helpers -/

/-- Exact affine upper bound `U(t) = σ * (1 - t + t * (u1 / S))` from Section 6. -/
noncomputable def binU (b : BinSpec) (t : ℝ) : ℝ :=
  binSecantReal b * (1 - t + t * ((listMax (b.table.getD b.n []) : ℝ) / (scaleS : ℝ)))

def evalBase (b : BinSpec) : Int :=
  0 - (cosUp (halfTurnP + b.p)) - binSlope b

def evalU1 (b : BinSpec) : Int :=
  listMax (b.table.getD b.n [])

def evalMaxR (b : BinSpec) : List Int :=
  let nI : Int := Int.ofNat b.n
  let u1 := evalU1 b
  (List.range (2 * b.n + 1)).map (fun i =>
    let iI : Int := Int.ofNat i
    mulUp (binSecant b) (cdiv ((2 * nI - iI) * scaleS + iI * u1) (2 * nI)))

def evalG0 (b : BinSpec) : Int :=
  arcBound (binGArc b) (b.table.getD 0 []) 0

def evalSupports (b : BinSpec) : List Int :=
  let g0 := evalG0 b
  b.table.map (fun row => maxInt g0 (arcBound (binGArc b) row 0))

def evalGain (b : BinSpec) (j : Nat) : Int :=
  let xnum := binXNum b
  let xden := binXDen b
  let x2S2 := xnum * xnum * scaleS * scaleS
  let xden2 := xden * xden
  let slice := ((evalSupports b).drop j).take (2 * b.n + 1)
  let vals := List.zipWith (fun w u =>
    let den := if w ≥ 0 then b.a else u
    cdiv (x2S2 * w) (xden2 * den * den)) slice (evalMaxR b)
  0 - listMax vals

def evalGs (b : BinSpec) : List Int :=
  (List.range (b.n + 1)).map (evalGain b)

def evalGam (b : BinSpec) : Int :=
  let nI : Int := Int.ofNat b.n
  let gs := evalGs b
  if b.d > 0 then
    let s := (List.range (b.n - 1)).foldl (fun acc j =>
      acc + (nI - Int.ofNat j - 1) * gs.getD j 0) 0
    fdiv s (nI * nI)
  else
    let s := (List.range b.n).foldl (fun acc j =>
      let gj := gs.getD j 0
      let gj1 := gs.getD (j + 1) 0
      let nj := nI - Int.ofNat j
      acc + (3 * nj - 1) * gj + (3 * nj - 2) * gj1) 0
    fdiv s (6 * nI * nI)

def evalBonus (b : BinSpec) : Int :=
  let gam := evalGam b
  if b.triangle && decide (gam > 0) && decide (binSlope b ≥ 2 * gam) then
    fdiv (5 * gam) 6
  else
    min 0 gam

/-- Unpacked strict inequalities from `checkEvalSlacks`. -/
structure EvalSlacks (b : BinSpec) (B : BinData b) : Prop where
  hu1_pos : 0 < evalU1 b
  hlim_gt : mulUp (listMax (b.table.getD b.endIdx [])) (binSecant b) < b.limit
  hroot_neg : (b.table.getD (if b.d > 0 then b.n + 1 else 2 * b.n) []).getD (b.m / 2) 0 < 0
  hlow_neg : projectRow (b.table.getD b.n []) (b.lower - halfTurnP / 2) < 0
  hhigh_neg : projectRow (b.table.getD b.n []) (b.upper + halfTurnP / 2) < 0
  hpos_neg : (b.table.getD b.n []).getD (b.m / 2) 0 < 0
  hmod_gt : b.a < evalBase b + evalBonus b
  hneed0_gt : B.need0 < evalBase b
  hneed1_gt : B.need1 < evalBase b + evalGam b

lemma unpack_evalSlacks {b : BinSpec} (B : BinData b) : EvalSlacks b B := by
  have h := B.hslacks
  unfold checkEvalSlacks at h
  simp only [seqInt_eq, seqListInt_eq] at h
  cases hu1 : decide (evalU1 b > 0) with
  | false =>
    change (if !decide (evalU1 b > 0) then false else _) = true at h
    rw [hu1] at h; simp at h
  | true =>
    change (if !decide (evalU1 b > 0) then false else _) = true at h
    rw [hu1] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have hu1_pos : 0 < evalU1 b := by simpa using hu1
    have hconj :
        (decide (b.limit - mulUp (listMax (b.table.getD b.endIdx [])) (binSecant b) > 0) &&
         decide (0 - (b.table.getD (if b.d > 0 then b.n + 1 else 2 * b.n) []).getD (b.m / 2) 0 > 0) &&
         decide (0 - projectRow (b.table.getD b.n []) (b.lower - halfTurnP / 2) > 0) &&
         decide (0 - projectRow (b.table.getD b.n []) (b.upper + halfTurnP / 2) > 0) &&
         decide (0 - (b.table.getD b.n []).getD (b.m / 2) 0 > 0) &&
         decide (evalBase b + evalBonus b - b.a > 0) &&
         decide (evalBase b - B.need0 > 0) &&
         decide (evalBase b + evalGam b - B.need1 > 0)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hconj
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hconj
    exact {
      hu1_pos := hu1_pos
      hlim_gt := by omega
      hroot_neg := by omega
      hlow_neg := by omega
      hhigh_neg := by omega
      hpos_neg := by omega
      hmod_gt := by omega
      hneed0_gt := by omega
      hneed1_gt := by omega
    }

lemma foldl_add_range (f : ℕ → ℤ) :
    ∀ (n : ℕ) (acc : ℤ),
      (List.range n).foldl (fun a j => a + f j) acc = acc + ∑ j ∈ Finset.range n, f j
  | 0, acc => by simp
  | n + 1, acc => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      foldl_add_range f n acc, Finset.sum_range_succ, add_assoc]

lemma binAngle_sub_half (j : ℤ) : binAngle (j - halfTurnP / 2) = binAngle j - Real.pi / 2 := by
  unfold binAngle
  have hP : (halfTurnP : ℝ) = 240000 := by norm_num [halfTurnP]
  have hP2 : ((halfTurnP / 2 : ℤ) : ℝ) = 120000 := by norm_num [halfTurnP]
  push_cast; rw [hP2, hP]; ring

lemma binAngle_add_half (j : ℤ) : binAngle (j + halfTurnP / 2) = binAngle j + Real.pi / 2 := by
  unfold binAngle
  have hP : (halfTurnP : ℝ) = 240000 := by norm_num [halfTurnP]
  have hP2 : ((halfTurnP / 2 : ℤ) : ℝ) = 120000 := by norm_num [halfTurnP]
  push_cast; rw [hP2, hP]; ring

lemma BinData.hlower_bounds {b : BinSpec} (B : BinData b) :
    -(Real.pi / 2) < binAngle b.lower ∧ binAngle b.lower ≤ 0 := by
  unfold binAngle
  have hP : (halfTurnP : ℝ) = 240000 := by norm_num [halfTurnP]
  have h1 : (-120000 : ℝ) < (b.lower : ℝ) := by
    have := B.hlowerLo; have h2 : -(halfTurnP / 2) = -120000 := rfl; rw [h2] at this; exact_mod_cast this
  have h2 : (b.lower : ℝ) ≤ 0 := by exact_mod_cast B.hlower0
  rw [hP]
  constructor
  · rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 240000)]; nlinarith [Real.pi_pos]
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h2 Real.pi_pos.le) (by norm_num)

lemma BinData.hupper_bounds {b : BinSpec} (B : BinData b) :
    0 ≤ binAngle b.upper ∧ binAngle b.upper < Real.pi / 2 := by
  unfold binAngle
  have hP : (halfTurnP : ℝ) = 240000 := by norm_num [halfTurnP]
  have h1 : (0 : ℝ) ≤ (b.upper : ℝ) := by exact_mod_cast B.hupper0
  have h2 : (b.upper : ℝ) < 120000 := by
    have := B.hupperHi; have h3 : halfTurnP / 2 = 120000 := rfl; rw [h3] at this; exact_mod_cast this
  rw [hP]
  constructor
  · exact div_nonneg (mul_nonneg h1 Real.pi_pos.le) (by norm_num)
  · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 240000)]; nlinarith [Real.pi_pos]

lemma evalBase_le_cos_sub_slope {b : BinSpec} :
    ((evalBase b : ℤ) : ℝ) / (scaleS : ℝ) ≤
      Real.cos (binAngle b.p) - ((binSlope b : ℤ) : ℝ) / (scaleS : ℝ) := by
  have hcos := cos_le_cosUp (halfTurnP + b.p)
  have harg : ((halfTurnP + b.p : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) = binAngle b.p + Real.pi := by
    unfold binAngle; push_cast; field_simp [halfTurnP_pos.ne']; ring
  rw [harg, Real.cos_add_pi] at hcos
  unfold evalBase; push_cast
  have hdiv : (0 - (cosUp (halfTurnP + b.p) : ℝ) - (binSlope b : ℝ)) / (scaleS : ℝ) =
      -((cosUp (halfTurnP + b.p) : ℝ) / (scaleS : ℝ)) - (binSlope b : ℝ) / (scaleS : ℝ) := by ring
  rw [hdiv]; linarith

/-- Tight exact-intercept modulus bound stopping before `mulUp` rounding (for `U(t)`). -/
lemma norm_le_exact_chord_tight {b : BinSpec} (B : BinData b)
    (row : List Int) (hrow : row.length = b.m) (hmax_nn : 0 ≤ listMax row)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {w : ℂ}
    (hw : ∀ k : ℕ, k < b.m →
      projDir (gridDir b k) w ≤ (1 - lam) * Real.cos (gridDir b k) + lam * ((row.getD k 0 : ℝ) / (scaleS : ℝ))) :
    ‖w‖ ≤ (1 - lam) + lam * (binSecantReal b * ((listMax row : ℝ) / (scaleS : ℝ))) := by
  obtain ⟨φ, hφ⟩ := exists_projDir_eq_norm w
  rw [← hφ]
  set H₀ := (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)
  set idx := ⌊φ / H₀⌋
  set φ₁ := (idx : ℝ) * H₀
  set φ₂ := ((idx + 1 : ℤ) : ℝ) * H₀
  have h1 : φ₁ ≤ φ := (le_div_iff₀ B.hH0_pos).mp (Int.floor_le (φ / H₀))
  have h2 : φ ≤ φ₂ := le_of_lt ((div_lt_iff₀ B.hH0_pos).mp (by push_cast; exact Int.lt_floor_add_one (φ / H₀)))
  have hlen : φ₂ - φ₁ ≤ H₀ := by dsimp [φ₁, φ₂]; push_cast; linarith
  obtain ⟨c₁, c₂, hc₁, hc₂, _hsum1, hsum2, hdecomp⟩ :=
    exists_subarc_coeffs B.hH0_pos B.hH0_lt_pi h1 h2 hlen B.hsecant_ge
  have hcos_id : c₁ * Real.cos φ₁ + c₂ * Real.cos φ₂ = Real.cos φ := by
    have h1' := hdecomp 1
    simpa [projDir_one] using h1'.symm
  have hgrid : ∀ t : ℤ,
      projDir ((t : ℝ) * H₀) w ≤ (1 - lam) * Real.cos ((t : ℝ) * H₀) + lam * ((listMax row : ℝ) / (scaleS : ℝ)) := by
    intro t
    have hmZ : (0 : ℤ) < (b.m : ℤ) := by exact_mod_cast B.hm_pos
    set r := (t % (b.m : ℤ)).toNat
    have hmod_nn : 0 ≤ t % (b.m : ℤ) := Int.emod_nonneg t hmZ.ne'
    have hmod_lt : t % (b.m : ℤ) < (b.m : ℤ) := Int.emod_lt_of_pos t hmZ
    have hr_lt : r < b.m := by omega
    have hr_eq : (r : ℤ) = t % (b.m : ℤ) := Int.toNat_of_nonneg hmod_nn
    set q := t / (b.m : ℤ)
    have ht_eq : t = (r : ℤ) + q * (b.m : ℤ) := by
      have h := Int.ediv_mul_add_emod t (b.m : ℤ); rw [← hr_eq] at h; dsimp [q]; linarith
    have hmhR : (b.m : ℝ) * (gridStep b : ℝ) = 2 * (halfTurnP : ℝ) := by exact_mod_cast B.hmh
    have hang : (t : ℝ) * H₀ = gridDir b r + (q : ℝ) * (2 * Real.pi) := by
      unfold gridDir; dsimp [H₀]; rw [ht_eq]; push_cast
      have hP : (halfTurnP : ℝ) ≠ 0 := halfTurnP_pos.ne'
      calc ((r : ℝ) + (q : ℝ) * (b.m : ℝ)) * ((gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ))
          = (r : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) +
            (q : ℝ) * (((b.m : ℝ) * (gridStep b : ℝ)) * Real.pi / (halfTurnP : ℝ)) := by ring
        _ = (r : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) + (q : ℝ) * (2 * Real.pi) := by
            rw [hmhR]; field_simp [hP]
    rw [hang, projDir_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    have hrmax : row.getD r 0 ≤ listMax row := listMax_ge row r (by omega)
    have hrmaxR : (row.getD r 0 : ℝ) / (scaleS : ℝ) ≤ (listMax row : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrmax) scaleS_pos.le
    linarith [hw r hr_lt, mul_le_mul_of_nonneg_left hrmaxR hlam0]
  rw [hdecomp]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left (hgrid idx) hc₁)
    (mul_le_mul_of_nonneg_left (hgrid (idx + 1)) hc₂)
  have hre : c₁ * ((1 - lam) * Real.cos φ₁ + lam * ((listMax row : ℝ) / (scaleS : ℝ))) +
      c₂ * ((1 - lam) * Real.cos φ₂ + lam * ((listMax row : ℝ) / (scaleS : ℝ))) =
      (1 - lam) * (c₁ * Real.cos φ₁ + c₂ * Real.cos φ₂) +
      lam * ((c₁ + c₂) * ((listMax row : ℝ) / (scaleS : ℝ))) := by ring
  rw [hre, hcos_id] at hcomb
  have hcos_le1 : (1 - lam) * Real.cos φ ≤ 1 - lam := by nlinarith [Real.cos_le_one φ, hlam1]
  have hnn : (0 : ℝ) ≤ (listMax row : ℝ) / (scaleS : ℝ) :=
    div_nonneg (by exact_mod_cast hmax_nn) scaleS_pos.le
  have htail := mul_le_mul_of_nonneg_right hsum2 hnn
  unfold binSecantReal
  linarith [mul_le_mul_of_nonneg_left htail hlam0]

lemma binU_pos {b : BinSpec} (B : BinData b) (ES : EvalSlacks b B) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < binU b t := by
  unfold binU binSecantReal
  have hsec : 0 < (binSecant b : ℝ) / (scaleS : ℝ) := lt_of_lt_of_le zero_lt_one B.hsecant_ge_one
  have hu1 : 0 < (listMax (b.table.getD b.n []) : ℝ) / (scaleS : ℝ) :=
    div_pos (by exact_mod_cast ES.hu1_pos) scaleS_pos
  apply mul_pos hsec
  by_cases ht : t = 0
  · subst ht; norm_num
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith

lemma binU_le_umax {b : BinSpec} (B : BinData b) (_ES : EvalSlacks b B) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    binU b t ≤ binUmaxReal b := by
  unfold binU binSecantReal binUmaxReal binUmax
  set u1 := listMax (b.table.getD b.n [])
  have hsec0 : 0 ≤ (binSecant b : ℝ) / (scaleS : ℝ) := le_trans zero_le_one B.hsecant_ge_one
  have h1 : 1 ≤ (maxInt scaleS u1 : ℝ) / (scaleS : ℝ) := by
    rw [one_le_div scaleS_pos, maxInt_eq]; exact_mod_cast le_max_left scaleS u1
  have h2 : (u1 : ℝ) / (scaleS : ℝ) ≤ (maxInt scaleS u1 : ℝ) / (scaleS : ℝ) := by
    rw [maxInt_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right scaleS u1) scaleS_pos.le
  have hcomb : 1 - t + t * ((u1 : ℝ) / (scaleS : ℝ)) ≤ (maxInt scaleS u1 : ℝ) / (scaleS : ℝ) := by
    nlinarith
  calc ((binSecant b : ℝ) / (scaleS : ℝ)) * (1 - t + t * ((u1 : ℝ) / (scaleS : ℝ)))
      ≤ ((binSecant b : ℝ) / (scaleS : ℝ)) * ((maxInt scaleS u1 : ℝ) / (scaleS : ℝ)) :=
        mul_le_mul_of_nonneg_left hcomb hsec0
    _ = ((maxInt scaleS u1 : ℝ) / (scaleS : ℝ)) * ((binSecant b : ℝ) / (scaleS : ℝ)) := mul_comm _ _
    _ ≤ ((mulUp (maxInt scaleS u1) (binSecant b) : ℤ) : ℝ) / (scaleS : ℝ) := mul_le_mulUp_real _ _

lemma binU_le_evalMaxR {b : BinSpec} (B : BinData b) {i : ℕ} (hi : i ≤ 2 * b.n) :
    binU b ((i : ℝ) / (2 * (b.n : ℝ))) ≤ (((evalMaxR b).getD i 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
  have hi_lt : i < 2 * b.n + 1 := by omega
  have hget : (evalMaxR b).getD i 0 =
      mulUp (binSecant b) (cdiv ((2 * Int.ofNat b.n - Int.ofNat i) * scaleS + Int.ofNat i * evalU1 b)
        (2 * Int.ofNat b.n)) := by
    unfold evalMaxR
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi_lt,
      Option.map_some, Option.getD_some]
  rw [hget]
  have h2nZ : (0 : ℤ) < 2 * Int.ofNat b.n := by
    change (0 : ℤ) < 2 * (b.n : ℤ); have := B.hn_pos; omega
  have hc := real_le_cdiv ((2 * Int.ofNat b.n - Int.ofNat i) * scaleS + Int.ofNat i * evalU1 b)
    (2 * Int.ofNat b.n) h2nZ
  have hS := scaleS_pos
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hlin : 1 - (i : ℝ) / (2 * (b.n : ℝ)) + (i : ℝ) / (2 * (b.n : ℝ)) * ((evalU1 b : ℝ) / (scaleS : ℝ)) =
      (((2 * (b.n : ℝ) - (i : ℝ)) * (scaleS : ℝ) + (i : ℝ) * (evalU1 b : ℝ)) / (2 * (b.n : ℝ))) / (scaleS : ℝ) := by
    field_simp [hnR.ne', hS.ne']
  have hc' : (((2 * (b.n : ℝ) - (i : ℝ)) * (scaleS : ℝ) + (i : ℝ) * (evalU1 b : ℝ)) / (2 * (b.n : ℝ))) / (scaleS : ℝ) ≤
      ((cdiv ((2 * Int.ofNat b.n - Int.ofNat i) * scaleS + Int.ofNat i * evalU1 b) (2 * Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ) := by
    apply div_le_div_of_nonneg_right _ hS.le
    simpa [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast] using hc
  have hsec0 : 0 ≤ binSecantReal b := le_trans zero_le_one B.hsecant_ge_one
  unfold binU
  calc binSecantReal b * (1 - (i : ℝ) / (2 * (b.n : ℝ)) +
          (i : ℝ) / (2 * (b.n : ℝ)) * ((listMax (b.table.getD b.n []) : ℝ) / (scaleS : ℝ)))
      ≤ binSecantReal b * (((cdiv ((2 * Int.ofNat b.n - Int.ofNat i) * scaleS + Int.ofNat i * evalU1 b)
          (2 * Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ)) := by
        change binSecantReal b * (1 - (i : ℝ) / (2 * (b.n : ℝ)) +
          (i : ℝ) / (2 * (b.n : ℝ)) * ((evalU1 b : ℝ) / (scaleS : ℝ))) ≤ _
        rw [hlin]; exact mul_le_mul_of_nonneg_left hc' hsec0
    _ ≤ ((mulUp (binSecant b) (cdiv ((2 * Int.ofNat b.n - Int.ofNat i) * scaleS + Int.ofNat i * evalU1 b)
          (2 * Int.ofNat b.n)) : ℤ) : ℝ) / (scaleS : ℝ) := mul_le_mulUp_real _ _

lemma evalGain_bound {b : BinSpec} (B : BinData b) (ES : EvalSlacks b B)
    {j i : ℕ} (hj : j ≤ b.n) (hi : i ≤ 2 * b.n) :
    let w := (evalSupports b).getD (j + i) 0
    let u := (evalMaxR b).getD i 0
    let den := if w ≥ 0 then b.a else u
    0 < u ∧
    ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) / (((den : ℝ) / (scaleS : ℝ)) ^ 2) ≤
      -((evalGain b j : ℝ) / (scaleS : ℝ)) := by
  intro w u den
  have hS := scaleS_pos
  have hu_posR : 0 < (u : ℝ) / (scaleS : ℝ) := by
    have hnR : (0 : ℝ) < (b.n : ℝ) := Nat.cast_pos.mpr B.hn_pos
    have hhiR : (i : ℝ) ≤ 2 * (b.n : ℝ) := by
      have h1 : (i : ℝ) ≤ ((2 * b.n : ℕ) : ℝ) := Nat.cast_le.mpr hi
      simpa using h1
    have hU := binU_pos B ES (by positivity) ((div_le_one (by linarith)).mpr hhiR)
    exact lt_of_lt_of_le hU (binU_le_evalMaxR B hi)
  have hu_pos : 0 < u := by
    have : (0 : ℝ) < (u : ℝ) := (div_pos_iff_of_pos_right hS).mp hu_posR
    exact_mod_cast this
  refine ⟨hu_pos, ?_⟩
  have hsup_len : (evalSupports b).length = b.endIdx + 1 := by
    unfold evalSupports; rw [List.length_map, B.htable_len]
  have hslice_len : (((evalSupports b).drop j).take (2 * b.n + 1)).length = 2 * b.n + 1 := by
    rw [List.length_take, List.length_drop, hsup_len]; have := B.hend3n; omega
  have hmaxr_len : (evalMaxR b).length = 2 * b.n + 1 := by unfold evalMaxR; simp
  set xnum := binXNum b
  set xden := binXDen b
  set x2S2 := xnum * xnum * scaleS * scaleS
  set xden2 := xden * xden
  set vals := List.zipWith (fun w0 u0 =>
    let d0 := if w0 ≥ 0 then b.a else u0
    cdiv (x2S2 * w0) (xden2 * d0 * d0))
    (((evalSupports b).drop j).take (2 * b.n + 1)) (evalMaxR b)
  have hvals_len : vals.length = 2 * b.n + 1 := by
    dsimp [vals]; rw [List.length_zipWith, hslice_len, hmaxr_len, min_self]
  have hi_lt : i < vals.length := by omega
  have hle_max : vals.getD i 0 ≤ listMax vals := listMax_ge vals i hi_lt
  have hslice_i : (((evalSupports b).drop j).take (2 * b.n + 1)).getD i 0 = w := by
    have hlt1 : i < 2 * b.n + 1 := by omega
    have hlt2 : j + i < (evalSupports b).length := by rw [hsup_len]; have := B.hend3n; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hlt1, ↓reduceIte, List.getElem?_drop, w]
  have hvals_i : vals.getD i 0 = cdiv (x2S2 * w) (xden2 * den * den) := by
    dsimp only [vals]
    rw [zipWith_getD_eq _ _ _ 0 (by omega) (by omega), hslice_i]
  have hden_pos : 0 < den := by dsimp [den]; split_ifs <;> [exact B.ha0; exact hu_pos]
  have hdiv_den_pos : 0 < xden2 * den * den :=
    mul_pos (mul_pos (mul_pos B.hxden_pos B.hxden_pos) hden_pos) hden_pos
  have hc := real_le_cdiv (x2S2 * w) (xden2 * den * den) hdiv_den_pos
  have hgain_eq : -((evalGain b j : ℝ) / (scaleS : ℝ)) = (listMax vals : ℝ) / (scaleS : ℝ) := by
    have hg : evalGain b j = 0 - listMax vals := rfl
    rw [hg]; push_cast; ring
  rw [hgain_eq]
  have hxden_ne : (xden : ℝ) ≠ 0 := by exact_mod_cast B.hxden_pos.ne'
  have hden_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  calc ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) / (((den : ℝ) / (scaleS : ℝ)) ^ 2)
      = (((x2S2 * w : ℤ) : ℝ) / ((xden2 * den * den : ℤ) : ℝ)) / (scaleS : ℝ) := by
          unfold binXReal; dsimp [x2S2, xden2, xnum, xden]; push_cast
          field_simp [hxden_ne, hden_ne, hS.ne']
    _ ≤ ((cdiv (x2S2 * w) (xden2 * den * den) : ℤ) : ℝ) / (scaleS : ℝ) :=
          div_le_div_of_nonneg_right hc hS.le
    _ ≤ (listMax vals : ℝ) / (scaleS : ℝ) := by
          rw [← hvals_i]; exact div_le_div_of_nonneg_right (by exact_mod_cast hle_max) hS.le

/-! ## Discrete Bernoulli helpers (for `U(t)` and discrete Lemma 5.3) -/

section DiscreteBernoulli

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma bernoulli_card_expectation (T : Finset V) (f : V → ℝ) :
    ∑ W ∈ T.powerset, (∏ x ∈ T, if x ∈ W then f x else 1 - f x) * (W.card : ℝ) =
      ∑ x ∈ T, f x := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have h1 : ∑ W ∈ s.powerset, (∏ x ∈ insert a s, if x ∈ W then f x else 1 - f x) * (W.card : ℝ) =
          (1 - f a) * ∑ W ∈ s.powerset, (∏ x ∈ s, if x ∈ W then f x else 1 - f x) * (W.card : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W hW => ?_
        have haW : a ∉ W := fun h => ha (Finset.mem_powerset.mp hW h)
        rw [Finset.prod_insert ha]; simp only [haW, ↓reduceIte]; ring
      have h2 : ∑ W ∈ s.powerset, (∏ x ∈ insert a s, if x ∈ insert a W then f x else 1 - f x) * ((insert a W).card : ℝ) =
          f a * ∑ W ∈ s.powerset, (∏ x ∈ s, if x ∈ W then f x else 1 - f x) * ((W.card : ℝ) + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun W hW => ?_
        have haW : a ∉ W := fun h => ha (Finset.mem_powerset.mp hW h)
        rw [Finset.prod_insert ha, Finset.card_insert_of_notMem haW]
        simp only [Finset.mem_insert_self, ↓reduceIte]
        have hprod : ∏ x ∈ s, (if x ∈ insert a W then f x else 1 - f x) =
            ∏ x ∈ s, (if x ∈ W then f x else 1 - f x) := by
          refine Finset.prod_congr rfl fun x hx => ?_
          have hxa : x ≠ a := fun h => ha (h ▸ hx)
          simp [hxa]
        rw [hprod]; push_cast; ring
      rw [h1, h2, ih, Finset.sum_insert ha]
      have hsplit : ∑ W ∈ s.powerset, (∏ x ∈ s, if x ∈ W then f x else 1 - f x) * ((W.card : ℝ) + 1) =
          (∑ W ∈ s.powerset, (∏ x ∈ s, if x ∈ W then f x else 1 - f x) * (W.card : ℝ)) +
          (∑ W ∈ s.powerset, ∏ x ∈ s, if x ∈ W then f x else 1 - f x) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun W _ => by ring
      rw [hsplit, ih, bernoulli_weights_sum s f]; ring
    · intro W₁ hW₁ W₂ hW₂ heq
      have h1 : a ∉ W₁ := fun h => ha (Finset.mem_powerset.mp hW₁ h)
      have h2 : a ∉ W₂ := fun h => ha (Finset.mem_powerset.mp hW₂ h)
      ext x
      by_cases hxa : x = a
      · subst hxa; simp [h1, h2]
      · have := Finset.ext_iff.mp heq x
        simpa [hxa] using this
    · rw [Finset.disjoint_left]
      intro W hW hmem
      rcases Finset.mem_image.mp hmem with ⟨W', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hW (Finset.mem_insert_self a W'))

lemma fieldZ_bernoulli_or {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S T : Finset V) (hTS : T ⊆ S) (f g : V → ℝ) :
    fieldZ G p q S (fieldOr f g) =
      ∑ B ∈ T.powerset,
        ((∏ x ∈ T, if x ∈ B then f x else 1 - f x : ℝ) : ℂ) *
        fieldZ G p q S (fieldOr (fun x => if x ∈ T then (if x ∈ B then 1 else 0) else f x) g) := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp
  | insert a s ha ih =>
    have haS : a ∈ S := hTS (Finset.mem_insert_self a s)
    have hsS : s ⊆ S := (Finset.subset_insert a s).trans hTS
    -- Affine step in coordinate `a` of `f`!
    have haff : fieldZ G p q S (fieldOr f g) =
        ((1 - f a : ℝ) : ℂ) * fieldZ G p q S (fieldOr (Function.update f a 0) g) +
        ((f a : ℝ) : ℂ) * fieldZ G p q S (fieldOr (Function.update f a 1) g) := by
      have h0 := fieldZ_affine_coord hp q S (fieldOr f g) haS
      have h0_u0 := fieldZ_affine_coord hp q S (fieldOr (Function.update f a 0) g) haS
      have h0_u1 := fieldZ_affine_coord hp q S (fieldOr (Function.update f a 1) g) haS
      have hup0 : Function.update (fieldOr (Function.update f a 0) g) a 0 =
          Function.update (fieldOr f g) a 0 := by
        funext x; by_cases hx : x = a <;> simp [Function.update, fieldOr, hx]
      have hup1 : Function.update (fieldOr (Function.update f a 0) g) a 1 =
          Function.update (fieldOr f g) a 1 := by
        funext x; by_cases hx : x = a <;> simp [Function.update, fieldOr, hx]
      have hup10 : Function.update (fieldOr (Function.update f a 1) g) a 0 =
          Function.update (fieldOr f g) a 0 := by
        funext x; by_cases hx : x = a <;> simp [Function.update, fieldOr, hx]
      have hup11 : Function.update (fieldOr (Function.update f a 1) g) a 1 =
          Function.update (fieldOr f g) a 1 := by
        funext x; by_cases hx : x = a <;> simp [Function.update, fieldOr, hx]
      rw [hup0, hup1] at h0_u0
      rw [hup10, hup11] at h0_u1
      have hva0 : fieldOr (Function.update f a 0) g a = g a := by simp [fieldOr]
      have hva1 : fieldOr (Function.update f a 1) g a = 1 := by simp [fieldOr]
      rw [hva0] at h0_u0
      rw [hva1] at h0_u1
      rw [h0, h0_u0, h0_u1]
      dsimp only [fieldOr]; push_cast; ring
    rw [haff, ih hsS (Function.update f a 0), ih hsS (Function.update f a 1)]
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun B hB => ?_
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
        rw [Finset.prod_insert ha]; simp only [haB, ↓reduceIte]; rw [← mul_assoc]
        congr 1
        · push_cast; congr 1; apply Finset.prod_congr rfl; intro x hx
          have hxa : x ≠ a := fun h => ha (h ▸ hx); simp [Function.update, hxa]
        · apply fieldZ_depends_on_S; intro x _
          by_cases hxa : x = a
          · subst hxa; simp [fieldOr, ha, haB]
          · simp [fieldOr, Function.update, hxa]
      · refine Finset.sum_congr rfl fun B hB => ?_
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
        rw [Finset.prod_insert ha]; simp only [Finset.mem_insert_self, ↓reduceIte]; rw [← mul_assoc]
        congr 1
        · push_cast; congr 1; apply Finset.prod_congr rfl; intro x hx
          have hxa : x ≠ a := fun h => ha (h ▸ hx); simp [Function.update, hxa]
        · apply fieldZ_depends_on_S; intro x _
          by_cases hxa : x = a
          · subst hxa; simp [fieldOr, ha]
          · simp [fieldOr, Function.update, hxa]
    · intro B₁ hB₁ B₂ hB₂ heq
      have h1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.mp hB₁ h)
      have h2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.mp hB₂ h)
      ext x; by_cases hxa : x = a
      · subst hxa; simp [h1, h2]
      · have := Finset.ext_iff.mp heq x; simpa [hxa] using this
    · rw [Finset.disjoint_left]
      intro W hW hmem
      rcases Finset.mem_image.mp hmem with ⟨W', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hW (Finset.mem_insert_self a W'))

lemma fieldQ_bernoulli_or {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) (S T : Finset V) (hTS : T ⊆ S) (f g : V → ℝ)
    (hf_supp : ∀ x ∈ S, x ∉ T → f x = 0) :
    fieldQ G p q S (fieldOr f g) =
      ∑ B ∈ T.powerset,
        ((∏ x ∈ T, if x ∈ B then f x else 1 - f x : ℝ) : ℂ) *
        fieldQ G p q S (fieldOr (indField B) g) := by
  unfold fieldQ
  rw [fieldZ_bernoulli_or hp q S T hTS f g, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [← div_eq_mul_inv, mul_div_assoc]
  congr 1; refine congrArg (· / fieldZ G p q S 0) ?_
  apply fieldZ_depends_on_S; intro x hx
  have hBT := Finset.mem_powerset.mp hB
  by_cases hxT : x ∈ T
  · simp [fieldOr, indField, hxT]
  · have hxB : x ∉ B := fun h => hxT (hBT h)
    simp [fieldOr, indField, hxT, hxB, hf_supp x hx hxT]

omit [Fintype V] in
lemma fieldOr_indField (A B : Finset V) :
    fieldOr (indField A) (indField B) = indField (A ∪ B) := by
  funext x; unfold fieldOr indField
  by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;> simp [hA, hB]

/-- Independent 3-way Bernoulli expansion of `Q_{S''}(A ∨ N_i ∨ N_j)` over `T`, `N₁'` (including `j`),
    and `N₂` (discrete Lemma 5.3). -/
lemma fieldQ_bernoulli_triple {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) (q : ℂ) {S₁ : Finset V} {i j : V}
    (T : Finset V) (hT : T ⊆ (S₁.erase i).erase j)
    (A : V → ℝ) (hA_supp : ∀ x ∈ (S₁.erase i).erase j, x ∉ T → A x = 0) :
    let S₃ := (S₁.erase i).erase j
    let N₁ := (S₁.erase i).filter (G.Adj i)
    let N₂ := S₃.filter (G.Adj j)
    fieldQ G p q S₃ (fieldOr (fieldOr A (nbhdField p i)) (nbhdField p j)) =
      ∑ BA ∈ T.powerset, ∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
        (((∏ x ∈ T, if x ∈ BA then A x else 1 - A x) *
          (∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
          (∏ x ∈ N₂, if x ∈ B₂ then p j x else 1 - p j x) : ℝ) : ℂ) *
        fieldQ G p q S₃ (indField (BA ∪ (B₁.erase j) ∪ B₂)) := by
  intro S₃ N₁ N₂
  set N₁₀ := N₁.erase j
  have hN₁₀_sub : N₁₀ ⊆ S₃ := by
    intro x hx
    have h1 := Finset.mem_erase.mp hx
    exact Finset.mem_erase.mpr ⟨h1.1, (Finset.mem_filter.mp h1.2).1⟩
  have hN₂_sub : N₂ ⊆ S₃ := Finset.filter_subset _ _
  have hN₁₀_supp : ∀ x ∈ S₃, x ∉ N₁₀ → nbhdField p i x = 0 := by
    intro x hx hxN
    have hxj : x ≠ j := Finset.ne_of_mem_erase hx
    have hxSi : x ∈ S₁.erase i := Finset.mem_of_mem_erase hx
    have hnot : ¬ G.Adj i x := fun h => hxN (Finset.mem_erase.mpr ⟨hxj, Finset.mem_filter.mpr ⟨hxSi, h⟩⟩)
    exact hp.zero_of_not_adj i x hnot
  have hN₂_supp : ∀ x ∈ S₃, x ∉ N₂ → nbhdField p j x = 0 := by
    intro x hx hxN
    have hnot : ¬ G.Adj j x := fun h => hxN (Finset.mem_filter.mpr ⟨hx, h⟩)
    exact hp.zero_of_not_adj j x hnot
  -- Step 1: Expand `A` on `T`
  rw [fieldOr_assoc, fieldQ_bernoulli_or hp q S₃ T hT A _ hA_supp]
  refine Finset.sum_congr rfl fun BA _ => ?_
  -- Step 2: Expand `nbhdField p i` on `N₁₀`
  rw [fieldOr_comm (indField BA), fieldOr_assoc,
    fieldQ_bernoulli_or hp q S₃ N₁₀ hN₁₀_sub (nbhdField p i) _ hN₁₀_supp, Finset.mul_sum]
  -- Lift sum over `N₁₀.powerset` to `N₁.powerset` (adding dummy coin flip on `j` if `j ∈ N₁`)!
  have hlift : ∀ F : Finset V → ℂ,
      ∑ B₁₀ ∈ N₁₀.powerset, ((∏ x ∈ N₁₀, if x ∈ B₁₀ then p i x else 1 - p i x : ℝ) : ℂ) * F B₁₀ =
      ∑ B₁ ∈ N₁.powerset, ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x : ℝ) : ℂ) * F (B₁.erase j) := by
    intro F
    by_cases hjN : j ∈ N₁
    · have hN₁_eq : N₁ = insert j N₁₀ := (Finset.insert_erase hjN).symm
      have hjN0 : j ∉ N₁₀ := Finset.notMem_erase j N₁
      conv_rhs => rw [hN₁_eq, Finset.powerset_insert]
      rw [Finset.sum_union, Finset.sum_image]
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun B₁₀ hB₁₀ => ?_
        have hjB : j ∉ B₁₀ := fun h => hjN0 (Finset.mem_powerset.mp hB₁₀ h)
        have he1 : B₁₀.erase j = B₁₀ := Finset.erase_eq_of_notMem hjB
        have he2 : (insert j B₁₀).erase j = B₁₀ := Finset.erase_insert hjB
        rw [he1, he2, Finset.prod_insert hjN0, Finset.prod_insert hjN0]
        simp only [hjB, Finset.mem_insert_self, ↓reduceIte]
        have hp2 : ∏ x ∈ N₁₀, (if x ∈ insert j B₁₀ then p i x else 1 - p i x) =
            ∏ x ∈ N₁₀, (if x ∈ B₁₀ then p i x else 1 - p i x) := by
          refine Finset.prod_congr rfl fun x hx => ?_
          have hxj : x ≠ j := fun h => hjN0 (h ▸ hx); simp [hxj]
        rw [hp2]; push_cast; ring
      · intro W₁ hW₁ W₂ hW₂ heq
        have h1 : j ∉ W₁ := fun h => hjN0 (Finset.mem_powerset.mp hW₁ h)
        have h2 : j ∉ W₂ := fun h => hjN0 (Finset.mem_powerset.mp hW₂ h)
        ext x; by_cases hxj : x = j
        · subst hxj; simp [h1, h2]
        · have := Finset.ext_iff.mp heq x; simpa [hxj] using this
      · rw [Finset.disjoint_left]
        intro W hW hmem
        rcases Finset.mem_image.mp hmem with ⟨W', _, rfl⟩
        exact hjN0 (Finset.mem_powerset.mp hW (Finset.mem_insert_self j W'))
    · have hN₁_eq : N₁₀ = N₁ := Finset.erase_eq_of_notMem hjN
      rw [hN₁_eq]
      refine Finset.sum_congr rfl fun B₁ hB₁ => ?_
      have hjB : j ∉ B₁ := fun h => hjN (Finset.mem_powerset.mp hB₁ h)
      rw [Finset.erase_eq_of_notMem hjB]
  -- Pull out `BA` weight and apply `hlift`, then expand `nbhdField p j` on `N₂`!
  have hstep2 : ∑ B₁₀ ∈ N₁₀.powerset,
        ((∏ x ∈ T, if x ∈ BA then A x else 1 - A x : ℝ) : ℂ) *
          (((∏ x ∈ N₁₀, if x ∈ B₁₀ then nbhdField p i x else 1 - nbhdField p i x : ℝ) : ℂ) *
            fieldQ G p q S₃ (fieldOr (indField B₁₀) (fieldOr (nbhdField p j) (indField BA)))) =
      ∑ B₁ ∈ N₁.powerset,
        ((∏ x ∈ T, if x ∈ BA then A x else 1 - A x : ℝ) : ℂ) *
          (((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x : ℝ) : ℂ) *
            fieldQ G p q S₃ (fieldOr (indField (B₁.erase j)) (fieldOr (nbhdField p j) (indField BA)))) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    exact hlift (fun B => fieldQ G p q S₃ (fieldOr (indField B) (fieldOr (nbhdField p j) (indField BA))))
  rw [hstep2]
  refine Finset.sum_congr rfl fun B₁ _ => ?_
  -- Step 3: Expand `nbhdField p j` on `N₂`
  have hreord : fieldOr (indField (B₁.erase j)) (fieldOr (nbhdField p j) (indField BA)) =
      fieldOr (nbhdField p j) (indField (BA ∪ B₁.erase j)) := by
    rw [← fieldOr_assoc, fieldOr_comm (indField (B₁.erase j)) (nbhdField p j),
      fieldOr_assoc, fieldOr_comm (indField (B₁.erase j)) (indField BA), fieldOr_indField]
  rw [hreord, fieldQ_bernoulli_or hp q S₃ N₂ hN₂_sub (nbhdField p j) _ hN₂_supp,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun B₂ _ => ?_
  rw [fieldOr_comm (indField B₂), fieldOr_indField]
  dsimp only [nbhdField]; push_cast; ring

end DiscreteBernoulli

/-! ## Continuous Lemma 5.3 and Simultaneous Induction (Lemma 6.1) -/

section ContinuousInduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Continuous inductive invariant on an induced subgraph `S ⊆ V`. -/
def ContInv (G : SimpleGraph V) (p : V → V → ℝ) (b : BinSpec) (q : ℂ) (Bparam : ℝ) (S : Finset V) : Prop :=
  fieldZ G p q S 0 ≠ 0 ∧
  (∀ v, ContEligible p Bparam S v →
    let R := delRatio G p q S v
    let τ := Bparam⁻¹ * ∑ u ∈ S.erase v, p v u
    binAngle b.lower ≤ Complex.arg R ∧ Complex.arg R ≤ binAngle b.upper ∧
    binAReal b ≤ ‖R‖ ∧ ‖R‖ ≤ binU b τ ∧
    (Bparam / ‖q‖) * (2 + (Real.exp 1 - 2) * contLambda p Bparam S v) ≤ ‖R‖) ∧
  (∀ A, ContEligibleField p Bparam S A → contFieldSize Bparam S A ≤ binTReal b →
    ∀ m < b.m, projDir (gridDir b m) (fieldQ G p q S A) ≤ Ypwl b m (contFieldSize Bparam S A)) ∧
  (∀ A, ContEligibleField p Bparam S A →
    ‖fieldQ G p q S A‖ ≤ contM (binLReal b) (binTReal b) (contFieldSize Bparam S A)) ∧
  (∀ v, ContEligible p Bparam S v → ∀ A, ContEligibleField p Bparam (S.erase v) A →
    (∀ u ∈ S.erase v, A u ≤ beta p v u) →
    ‖contK G p q S v A‖ ≤ contM (binLReal b) (binTReal b) (contFieldSize Bparam (S.erase v) A) / (Bparam / ‖q‖))

set_option maxHeartbeats 800000 in
/-- Continuous Lemma 5.3 (Lower curvature bound): from `ContInv` on proper subsets of `S - v`,
    for every `j < n`, `s ∈ [j/n, (j+1)/n]`, eligible `i, k`, and eligible `A'` of size `≤ s`,
    `g_j + (g_{j+1} - g_j) * (n * s - j) ≤ projDir (binAngle b.p) (pairCurv ...)`. -/
lemma lower_curv_continuous {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {b : BinSpec} (B : BinData b) (ES : EvalSlacks b B)
    {q : ℂ} (hq : q ≠ 0) {θ Bparam : ℝ}
    (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hBpos : 0 < Bparam) (hBD : weightedRemDeg G p ≤ Bparam)
    (hscale : Bparam / ‖q‖ = binXReal b)
    (hθ1 : binAngle b.left ≤ θ) (hθ2 : θ ≤ binAngle b.right)
    (S' : Finset V) (hInvS' : ContInv G p b q Bparam S')
    (hInvSub : ∀ S'' : Finset V, S'' ⊂ S' → ContInv G p b q Bparam S'')
    {j : ℕ} (hj : j < b.n) {s : ℝ} (hs : s ∈ Set.Icc ((j : ℝ) / (b.n : ℝ)) (((j + 1 : ℕ) : ℝ) / (b.n : ℝ)))
    {i k : V} (hi : ContEligible p Bparam S' i) (hk : ContEligible p Bparam (S'.erase i) k)
    {A' : V → ℝ} (hA' : ContEligibleField p Bparam S' A') (hsA' : contFieldSize Bparam S' A' ≤ s) :
    let g : ℕ → ℝ := fun r => ((evalGain b r : ℤ) : ℝ) / (scaleS : ℝ)
    g j + (g (j + 1) - g j) * ((b.n : ℝ) * s - (j : ℝ)) ≤
      projDir (binAngle b.p) (pairCurv G p q Bparam S' i k A') := by
  intro g
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hS := scaleS_pos
  have hSi_ss : S'.erase i ⊂ S' := Finset.erase_ssubset hi.1
  have hSik_ss : (S'.erase i).erase k ⊂ S' :=
    (Finset.erase_ssubset hk.1).trans hSi_ss
  have hInvSi := hInvSub (S'.erase i) hSi_ss
  have hInvSik := hInvSub ((S'.erase i).erase k) hSik_ss
  set R1 := delRatio G p q S' i
  set R2 := delRatio G p q (S'.erase i) k
  set t1 := Bparam⁻¹ * ∑ x ∈ S'.erase i, p i x
  set t2 := Bparam⁻¹ * ∑ x ∈ (S'.erase i).erase k, p k x
  obtain ⟨harg1_lo, harg1_hi, hR1_lo, hR1_U, _⟩ := hInvS'.2.1 i hi
  obtain ⟨harg2_lo, harg2_hi, hR2_lo, hR2_U, _⟩ := hInvSi.2.1 k hk
  have ht1_0 : 0 ≤ t1 := mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x _ => hp.nonneg i x)
  have ht2_0 : 0 ≤ t2 := mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x _ => hp.nonneg k x)
  have ht1_1 : t1 ≤ 1 := by
    dsimp [t1]; rw [inv_mul_le_iff₀ hBpos, mul_one]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i S') (fun x _ _ => hp.nonneg i x)).trans hi.2
  have ht2_1 : t2 ≤ 1 := by
    dsimp [t2]; rw [inv_mul_le_iff₀ hBpos, mul_one]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k _) (fun x _ _ => hp.nonneg k x)).trans hk.2
  have hR1_pos : 0 < ‖R1‖ := lt_of_lt_of_le B.haReal_pos hR1_lo
  have hR2_pos : 0 < ‖R2‖ := lt_of_lt_of_le B.haReal_pos hR2_lo
  have hR1_ne : R1 ≠ 0 := norm_pos_iff.mp hR1_pos
  have hR2_ne : R2 ≠ 0 := norm_pos_iff.mp hR2_pos
  -- Bound `-projDir (binAngle b.p) (pairCurv) = projDir (binAngle b.p + π) (pairCurv)` from above!
  suffices hneg : projDir (binAngle b.p + Real.pi) (pairCurv G p q Bparam S' i k A') ≤
      (1 - ((b.n : ℝ) * s - (j : ℝ))) * (-g j) + ((b.n : ℝ) * s - (j : ℝ)) * (-g (j + 1)) by
    rw [projDir_add_pi] at hneg; linarith
  rw [projDir_pairCurv_eq hq hz hscale S' i k A' hR1_ne hR2_ne (binAngle b.p + Real.pi)]
  set φ' := binAngle b.p + Real.pi + Complex.arg R1 + Complex.arg R2 - 2 * θ
  set F := fieldOr (fieldOr A' (nbhdField p i)) (nbhdField p k)
  set S'' := (S'.erase i).erase k
  have hF_elig : ContEligibleField p Bparam S'' F :=
    (contEligibleField_pairCurv_arg hp hBpos hBD hi hk hA').1
  set tF := contFieldSize Bparam S'' F
  have htF0 : 0 ≤ tF := mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x hx => (hF_elig x hx).1)
  set u := t1 + t2
  have hu0 : 0 ≤ u := add_nonneg ht1_0 ht2_0
  have hu2 : u ≤ 2 := by linarith
  have htF_le : tF ≤ s + u := by
    have hS''_sub : S'' ⊆ S' := (Finset.erase_subset k _).trans (Finset.erase_subset i S')
    have hpoint : ∀ x ∈ S'', F x ≤ A' x + p i x + p k x := by
      intro x hx
      have hAx := (hA' x (hS''_sub hx)).1
      have hpi := hp.nonneg i x; have hpk := hp.nonneg k x
      have h1 := fieldOr_mem_Icc (B := nbhdField p i) hAx (hA' x (hS''_sub hx)).2.1 hpi (hp.le_one i x)
      have h1_nn : 0 ≤ A' x + p i x - A' x * p i x := h1.1
      dsimp [F, fieldOr, nbhdField]; nlinarith [mul_nonneg hAx hpi, mul_nonneg h1_nn hpk]
    have hsum : ∑ x ∈ S'', F x ≤ ∑ x ∈ S', A' x + ∑ x ∈ S'.erase i, p i x + ∑ x ∈ S'', p k x := by
      calc ∑ x ∈ S'', F x ≤ ∑ x ∈ S'', (A' x + p i x + p k x) := Finset.sum_le_sum hpoint
        _ = (∑ x ∈ S'', A' x) + (∑ x ∈ S'', p i x) + (∑ x ∈ S'', p k x) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ (∑ x ∈ S', A' x) + (∑ x ∈ S'.erase i, p i x) + (∑ x ∈ S'', p k x) :=
            add_le_add (add_le_add
              (Finset.sum_le_sum_of_subset_of_nonneg hS''_sub (fun x hx _ => (hA' x hx).1))
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k _) (fun x _ _ => hp.nonneg i x)))
              (le_refl _)
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hBpos.le)
    rw [mul_add, mul_add] at hmul
    change tF ≤ contFieldSize Bparam S' A' + t1 + t2 at hmul
    linarith
  set θs := (b.n : ℝ) * s - (j : ℝ)
  have hθs0 : 0 ≤ θs := by dsimp [θs]; linarith [(div_le_iff₀ hnR).mp hs.1]
  have hθs1 : θs ≤ 1 := by
    have := (le_div_iff₀ hnR).mp hs.2; push_cast at this; dsimp [θs]; linarith
  -- Locate cell `i0 < 2 * b.n` containing `u ∈ [0, 2]`!
  set i0 := min (2 * b.n - 1) ⌊u * (b.n : ℝ)⌋₊
  have hi0_lt : i0 < 2 * b.n := by have := B.hn_pos; dsimp [i0]; omega
  have hu_c1 : (i0 : ℝ) / (b.n : ℝ) ≤ u := by
    rw [div_le_iff₀ hnR]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (mul_nonneg hu0 hnR.le))
  have hu_c2 : u ≤ ((i0 + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
    rw [le_div_iff₀ hnR]
    by_cases hfl : ⌊u * (b.n : ℝ)⌋₊ ≤ 2 * b.n - 1
    · have : i0 = ⌊u * (b.n : ℝ)⌋₊ := min_eq_right hfl
      rw [this]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
    · have : i0 = 2 * b.n - 1 := min_eq_left (by omega)
      rw [this, Nat.sub_add_cancel (by have := B.hn_pos; omega : 1 ≤ 2 * b.n)]
      push_cast; nlinarith
  set η := u * (b.n : ℝ) - (i0 : ℝ)
  have hη0 : 0 ≤ η := by dsimp [η]; linarith [(div_le_iff₀ hnR).mp hu_c1]
  have hη1 : η ≤ 1 := by
    have := (le_div_iff₀ hnR).mp hu_c2; push_cast at this; dsimp [η]; linarith
  have hsup_len : (evalSupports b).length = b.endIdx + 1 := by
    unfold evalSupports; rw [List.length_map, B.htable_len]
  have hji_le : j + i0 + 2 ≤ b.endIdx := by have := B.hend3n; omega
  -- Bound `projDir φ' (Q_{S''}(F))` by the 4-knot convex combination of `evalSupports`!
  have hQ_bound : projDir φ' (fieldQ G p q S'' F) ≤
      (1 - θs) * ((1 - η) * (((evalSupports b).getD (j + i0) 0 : ℤ) : ℝ) / (scaleS : ℝ) +
                  η * (((evalSupports b).getD (j + i0 + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ)) +
      θs * ((1 - η) * (((evalSupports b).getD (j + 1 + i0) 0 : ℤ) : ℝ) / (scaleS : ℝ) +
            η * (((evalSupports b).getD (j + 1 + i0 + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
    have hsu_T : s + u ≤ binTReal b := by
      unfold binTReal
      have hs2 := hs.2; push_cast at hs2
      have h1 : s + u ≤ (((j + i0 + 2 : ℕ) : ℝ)) / (b.n : ℝ) := by
        push_cast; have := hu_c2; push_cast at this
        calc s + u ≤ ((j : ℝ) + 1) / (b.n : ℝ) + ((i0 : ℝ) + 1) / (b.n : ℝ) := add_le_add hs2 this
          _ = ((j : ℝ) + (i0 : ℝ) + 2) / (b.n : ℝ) := by ring
      exact h1.trans (div_le_div_of_nonneg_right (by exact_mod_cast hji_le) hnR.le)
    have htF_T : tF ≤ binTReal b := htF_le.trans hsu_T
    have hφ1 : (((b.p + halfTurnP + 2 * (b.lower - b.right) + 0 * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ φ' := by
      dsimp [φ']; unfold binAngle at harg1_lo harg2_lo hθ2 ⊢
      have heq : ((b.p + halfTurnP + 2 * (b.lower - b.right) + 0 * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
          (b.p : ℝ) * Real.pi / (halfTurnP : ℝ) + Real.pi +
          2 * ((b.lower : ℝ) * Real.pi / (halfTurnP : ℝ)) - 2 * ((b.right : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
        push_cast; field_simp [halfTurnP_pos.ne']; ring
      rw [heq]; linarith
    have hφ2 : φ' ≤ (((b.p + halfTurnP + 2 * (b.upper - b.left) + 0 * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
      dsimp [φ']; unfold binAngle at harg1_hi harg2_hi hθ1 ⊢
      have heq : ((b.p + halfTurnP + 2 * (b.upper - b.left) + 0 * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
          (b.p : ℝ) * Real.pi / (halfTurnP : ℝ) + Real.pi +
          2 * ((b.upper : ℝ) * Real.pi / (halfTurnP : ℝ)) - 2 * ((b.left : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
        push_cast; field_simp [halfTurnP_pos.ne']; ring
      rw [heq]; linarith
    have hlr_g : b.p + halfTurnP + 2 * (b.lower - b.right) ≤ b.p + halfTurnP + 2 * (b.upper - b.left) := by
      have := B.hlower0; have := B.hupper0; have := B.hlr; omega
    have hsup_ge : ∀ idx ≤ b.endIdx,
        evalG0 b ≤ (evalSupports b).getD idx 0 ∧
        arcBound (binGArc b) (b.table.getD idx []) 0 ≤ (evalSupports b).getD idx 0 := by
      intro idx hidx
      unfold evalSupports
      rw [map_getD_eq (fun row => maxInt (evalG0 b) (arcBound (binGArc b) row 0)) b.table [] 0
        (by rw [B.htable_len]; omega), maxInt_eq]
      exact ⟨le_max_left _ _, le_max_right _ _⟩
    -- Define `lam ∈ [0, 1]` (`0` if `s + u = 0`, else `tF / (s + u)`)
    set lam := if s + u = 0 then 0 else tF / (s + u)
    have hlam0 : 0 ≤ lam := by
      dsimp [lam]; split_ifs with h0
      · exact le_refl 0
      · exact div_nonneg htF0 (by have hs0 : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg _) hnR.le) hs.1; linarith)
    have hlam1 : lam ≤ 1 := by
      dsimp [lam]; split_ifs with h0
      · exact zero_le_one
      · have hpos : 0 < s + u := by
          have hs0 : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg _) hnR.le) hs.1
          exact lt_of_le_of_ne (by linarith) (Ne.symm h0)
        exact (div_le_one hpos).mpr htF_le
    -- 5-way convex combination over `Fin 5`: `row0`, `row(j+i0)`, `row(j+i0+1)`, `row(j+1+i0)`, `row(j+1+i0+1)`
    let c5 : Fin 5 → ℝ := fun idx =>
      match idx.val with
      | 0 => 1 - lam
      | 1 => lam * ((1 - θs) * (1 - η))
      | 2 => lam * ((1 - θs) * η)
      | 3 => lam * (θs * (1 - η))
      | _ => lam * (θs * η)
    let r5 : Fin 5 → List Int := fun idx =>
      match idx.val with
      | 0 => b.table.getD 0 []
      | 1 => b.table.getD (j + i0) []
      | 2 => b.table.getD (j + i0 + 1) []
      | 3 => b.table.getD (j + 1 + i0) []
      | _ => b.table.getD (j + 1 + i0 + 1) []
    have hc0 : c5 0 = 1 - lam := rfl
    have hc1 : c5 1 = lam * ((1 - θs) * (1 - η)) := rfl
    have hc2 : c5 2 = lam * ((1 - θs) * η) := rfl
    have hc3 : c5 3 = lam * (θs * (1 - η)) := rfl
    have hc4 : c5 4 = lam * (θs * η) := rfl
    have hr0 : r5 0 = b.table.getD 0 [] := rfl
    have hr1 : r5 1 = b.table.getD (j + i0) [] := rfl
    have hr2 : r5 2 = b.table.getD (j + i0 + 1) [] := rfl
    have hr3 : r5 3 = b.table.getD (j + 1 + i0) [] := rfl
    have hr4 : r5 4 = b.table.getD (j + 1 + i0 + 1) [] := rfl
    have hc5_nn : ∀ idx ∈ (Finset.univ : Finset (Fin 5)), 0 ≤ c5 idx := by
      intro idx _
      have h1lam : 0 ≤ 1 - lam := sub_nonneg.mpr hlam1
      have h1θs : 0 ≤ 1 - θs := sub_nonneg.mpr hθs1
      have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη1
      fin_cases idx
      · change 0 ≤ 1 - lam; exact h1lam
      · change 0 ≤ lam * ((1 - θs) * (1 - η)); positivity
      · change 0 ≤ lam * ((1 - θs) * η); positivity
      · change 0 ≤ lam * (θs * (1 - η)); positivity
      · change 0 ≤ lam * (θs * η); positivity
    have hr5_len : ∀ idx ∈ (Finset.univ : Finset (Fin 5)), (r5 idx).length = b.m := by
      intro idx _
      fin_cases idx
      · change (b.table.getD 0 []).length = b.m; exact B.hrow_len _ (by omega)
      · change (b.table.getD (j + i0) []).length = b.m; exact B.hrow_len _ (by omega)
      · change (b.table.getD (j + i0 + 1) []).length = b.m; exact B.hrow_len _ (by omega)
      · change (b.table.getD (j + 1 + i0) []).length = b.m; exact B.hrow_len _ (by omega)
      · change (b.table.getD (j + 1 + i0 + 1) []).length = b.m; exact B.hrow_len _ (by omega)
    -- Show `∀ d < b.m, projDir (gridDir b d) (Q(F)) ≤ ∑ idx : Fin 5, c5 idx * (r5 idx [d] / S)`!
    have hz_grid : ∀ d < b.m, projDir (gridDir b d) (fieldQ G p q S'' F) ≤
        ∑ idx ∈ (Finset.univ : Finset (Fin 5)), c5 idx * (((r5 idx).getD d 0 : ℝ) / (scaleS : ℝ)) := by
      intro d hd
      rw [Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4, hr0, hr1, hr2, hr3, hr4]
      have hpoly := hInvSik.2.2.1 F hF_elig htF_T d hd
      -- First prove `Ypwl b d tF ≤ (1 - lam) * cos(α_d) + lam * Ypwl b d (s + u)`!
      have horig : Ypwl b d tF ≤ (1 - lam) * Real.cos (gridDir b d) + lam * Ypwl b d (s + u) := by
        dsimp [lam]
        by_cases hsu0 : s + u = 0
        · simp only [hsu0, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
          have htF0' : tF = 0 := le_antisymm (by linarith) htF0
          rw [htF0']
          have h0k := Ypwl_knot B d 0 (Nat.zero_le _)
          simp only [Nat.cast_zero, zero_div] at h0k
          rw [h0k, Ytilde_zero B hd]
        · simp only [hsu0, ↓reduceIte]
          have hpos : 0 < s + u := by
            have hs0 : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg _) hnR.le) hs.1
            exact lt_of_le_of_ne (by linarith) (Ne.symm hsu0)
          exact Ypwl_le_origin_chord B hd htF0 htF_le hpos hsu_T
      -- Next prove `Ypwl b d (s + u) ≤ (1-θs)(1-η) Ytilde(j+i0) + ((1-θs)η + θs(1-η)) Ytilde(j+i0+1) + θs η Ytilde(j+i0+2)`!
      have hconv4 : Ypwl b d (s + u) ≤
          ((1 - θs) * (1 - η)) * Ytilde b (j + i0) d +
          ((1 - θs) * η) * Ytilde b (j + i0 + 1) d +
          (θs * (1 - η)) * Ytilde b (j + 1 + i0) d +
          (θs * η) * Ytilde b (j + 1 + i0 + 1) d := by
        have hstep_conv := Ytilde_convex_step B (j := j + i0) (k := d) hji_le hd
        have heq1 : j + 1 + i0 = j + i0 + 1 := by omega
        have heq2 : j + i0 + 1 + 1 = j + i0 + 2 := by omega
        rw [heq1, heq2]
        have hsn_eq : (s + u) * (b.n : ℝ) = ((j + i0 : ℕ) : ℝ) + (θs + η) := by
          dsimp [θs, η]; push_cast; ring
        by_cases hsum1 : θs + η ≤ 1
        · have hc1 : ((j + i0 : ℕ) : ℝ) / (b.n : ℝ) ≤ s + u := by
            rw [div_le_iff₀ hnR, hsn_eq]; linarith
          have hc2 : s + u ≤ ((j + i0 + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
            rw [le_div_iff₀ hnR, hsn_eq]; push_cast; linarith
          rw [Ypwl_eq_cell B d (j + i0) (by omega) hc1 hc2, hsn_eq]
          have hdiff : ((1 - θs) * (1 - η)) * Ytilde b (j + i0) d +
              ((1 - θs) * η) * Ytilde b (j + i0 + 1) d +
              (θs * (1 - η)) * Ytilde b (j + i0 + 1) d +
              (θs * η) * Ytilde b (j + i0 + 2) d -
              (Ytilde b (j + i0) d + (Ytilde b (j + i0 + 1) d - Ytilde b (j + i0) d) *
                (((j + i0 : ℕ) : ℝ) + (θs + η) - ((j + i0 : ℕ) : ℝ))) =
              (θs * η) * (Ytilde b (j + i0) d + Ytilde b (j + i0 + 2) d - 2 * Ytilde b (j + i0 + 1) d) := by ring
          have hnn : 0 ≤ (θs * η) * (Ytilde b (j + i0) d + Ytilde b (j + i0 + 2) d - 2 * Ytilde b (j + i0 + 1) d) :=
            mul_nonneg (mul_nonneg hθs0 hη0) (by linarith [hstep_conv])
          linarith
        · have hsum1' : 1 ≤ θs + η := le_of_lt (not_le.mp hsum1)
          have hc1 : ((j + i0 + 1 : ℕ) : ℝ) / (b.n : ℝ) ≤ s + u := by
            rw [div_le_iff₀ hnR, hsn_eq]; push_cast; linarith
          have hc2 : s + u ≤ ((j + i0 + 1 + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
            rw [le_div_iff₀ hnR, hsn_eq]; push_cast; linarith
          rw [Ypwl_eq_cell B d (j + i0 + 1) (by omega) hc1 hc2, hsn_eq]
          have h2eq : j + i0 + 1 + 1 = j + i0 + 2 := by omega
          rw [h2eq]
          have hdiff : ((1 - θs) * (1 - η)) * Ytilde b (j + i0) d +
              ((1 - θs) * η) * Ytilde b (j + i0 + 1) d +
              (θs * (1 - η)) * Ytilde b (j + i0 + 1) d +
              (θs * η) * Ytilde b (j + i0 + 2) d -
              (Ytilde b (j + i0 + 1) d + (Ytilde b (j + i0 + 2) d - Ytilde b (j + i0 + 1) d) *
                (((j + i0 : ℕ) : ℝ) + (θs + η) - ((j + i0 + 1 : ℕ) : ℝ))) =
              ((1 - θs) * (1 - η)) * (Ytilde b (j + i0) d + Ytilde b (j + i0 + 2) d - 2 * Ytilde b (j + i0 + 1) d) := by
            push_cast; ring
          have hnn : 0 ≤ ((1 - θs) * (1 - η)) * (Ytilde b (j + i0) d + Ytilde b (j + i0 + 2) d - 2 * Ytilde b (j + i0 + 1) d) :=
            mul_nonneg (mul_nonneg (sub_nonneg.mpr hθs1) (sub_nonneg.mpr hη1)) (by linarith [hstep_conv])
          linarith
      have h0_le : Real.cos (gridDir b d) ≤ ((b.table.getD 0 []).getD d 0 : ℝ) / (scaleS : ℝ) := by
        rw [B.hrow0]; exact B.hco_ge_cos hd
      have ht0_le := Ytilde_le_table B (j + i0) hd
      have ht1_le := Ytilde_le_table B (j + i0 + 1) hd
      have ht2_le := Ytilde_le_table B (j + 1 + i0) hd
      have ht3_le := Ytilde_le_table B (j + 1 + i0 + 1) hd
      have hcomb_y : Ypwl b d (s + u) ≤
          ((1 - θs) * (1 - η)) * (((b.table.getD (j + i0) []).getD d 0 : ℝ) / (scaleS : ℝ)) +
          ((1 - θs) * η) * (((b.table.getD (j + i0 + 1) []).getD d 0 : ℝ) / (scaleS : ℝ)) +
          (θs * (1 - η)) * (((b.table.getD (j + 1 + i0) []).getD d 0 : ℝ) / (scaleS : ℝ)) +
          (θs * η) * (((b.table.getD (j + 1 + i0 + 1) []).getD d 0 : ℝ) / (scaleS : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left ht0_le (mul_nonneg (by linarith : 0 ≤ 1 - θs) (by linarith : 0 ≤ 1 - η))
        have h2 := mul_le_mul_of_nonneg_left ht1_le (mul_nonneg (by linarith : 0 ≤ 1 - θs) hη0)
        have h3 := mul_le_mul_of_nonneg_left ht2_le (mul_nonneg hθs0 (by linarith : 0 ≤ 1 - η))
        have h4 := mul_le_mul_of_nonneg_left ht3_le (mul_nonneg hθs0 hη0)
        linarith
      have h5 := add_le_add (mul_le_mul_of_nonneg_left h0_le (by linarith : 0 ≤ 1 - lam))
        (mul_le_mul_of_nonneg_left hcomb_y hlam0)
      have h6 := hpoly.trans (horig.trans h5)
      simpa only [mul_add, mul_assoc, add_assoc] using h6
    have hab := projDir_le_arcBound_combo B Finset.univ c5 hc5_nn r5 hr5_len
      (b.p + halfTurnP + 2 * (b.lower - b.right)) (b.p + halfTurnP + 2 * (b.upper - b.left)) 0
      hlr_g hz_grid φ' hφ1 hφ2
    rw [Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4, hr0, hr1, hr2, hr3, hr4] at hab
    have hs00 := hsup_ge (j + i0) (Nat.le_trans (Nat.le_add_right _ 2) hji_le)
    have hs01 := hsup_ge (j + i0 + 1) (Nat.le_trans (Nat.le_succ _) hji_le)
    have h10_le : j + 1 + i0 ≤ b.endIdx := by
      rw [Nat.add_right_comm]; exact Nat.le_trans (Nat.le_succ _) hji_le
    have h11_le : j + 1 + i0 + 1 ≤ b.endIdx := by
      rw [Nat.add_right_comm j 1 i0]; exact hji_le
    have hs10 := hsup_ge (j + 1 + i0) h10_le
    have hs11 := hsup_ge (j + 1 + i0 + 1) h11_le
    have hRHS_ge : (1 - lam) * ((arcBound (binGArc b) (b.table.getD 0 []) 0 : ℝ) / (scaleS : ℝ)) +
        lam * ((1 - θs) * (1 - η)) * ((arcBound (binGArc b) (b.table.getD (j + i0) []) 0 : ℝ) / (scaleS : ℝ)) +
        lam * ((1 - θs) * η) * ((arcBound (binGArc b) (b.table.getD (j + i0 + 1) []) 0 : ℝ) / (scaleS : ℝ)) +
        lam * (θs * (1 - η)) * ((arcBound (binGArc b) (b.table.getD (j + 1 + i0) []) 0 : ℝ) / (scaleS : ℝ)) +
        lam * (θs * η) * ((arcBound (binGArc b) (b.table.getD (j + 1 + i0 + 1) []) 0 : ℝ) / (scaleS : ℝ)) ≤
        (1 - θs) * ((1 - η) * (((evalSupports b).getD (j + i0) 0 : ℤ) : ℝ) / (scaleS : ℝ) +
                    η * (((evalSupports b).getD (j + i0 + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ)) +
        θs * ((1 - η) * (((evalSupports b).getD (j + 1 + i0) 0 : ℤ) : ℝ) / (scaleS : ℝ) +
              η * (((evalSupports b).getD (j + 1 + i0 + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
      simp_rw [mul_div_assoc]
      set S00 := (((evalSupports b).getD (j + i0) 0 : ℤ) : ℝ) / (scaleS : ℝ)
      set S01 := (((evalSupports b).getD (j + i0 + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ)
      set S10 := (((evalSupports b).getD (j + 1 + i0) 0 : ℤ) : ℝ) / (scaleS : ℝ)
      set S11 := (((evalSupports b).getD (j + 1 + i0 + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ)
      set M := (1 - θs) * ((1 - η) * S00 + η * S01) + θs * ((1 - η) * S10 + η * S11)
      have hg0_M : ((evalG0 b : ℤ) : ℝ) / (scaleS : ℝ) ≤ M := by
        have h1 : ((evalG0 b : ℤ) : ℝ) / (scaleS : ℝ) ≤ S00 := div_le_div_of_nonneg_right (by exact_mod_cast hs00.1) hS.le
        have h2 : ((evalG0 b : ℤ) : ℝ) / (scaleS : ℝ) ≤ S01 := div_le_div_of_nonneg_right (by exact_mod_cast hs01.1) hS.le
        have h3 : ((evalG0 b : ℤ) : ℝ) / (scaleS : ℝ) ≤ S10 := div_le_div_of_nonneg_right (by exact_mod_cast hs10.1) hS.le
        have h4 : ((evalG0 b : ℤ) : ℝ) / (scaleS : ℝ) ≤ S11 := div_le_div_of_nonneg_right (by exact_mod_cast hs11.1) hS.le
        have h12 : ((evalG0 b : ℤ) : ℝ) / (scaleS : ℝ) ≤ (1 - η) * S00 + η * S01 := by
          have := add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hη1)) (mul_le_mul_of_nonneg_left h2 hη0)
          linarith
        have h34 : ((evalG0 b : ℤ) : ℝ) / (scaleS : ℝ) ≤ (1 - η) * S10 + η * S11 := by
          have := add_le_add (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hη1)) (mul_le_mul_of_nonneg_left h4 hη0)
          linarith
        have := add_le_add (mul_le_mul_of_nonneg_left h12 (sub_nonneg.mpr hθs1)) (mul_le_mul_of_nonneg_left h34 hθs0)
        dsimp [M]; linarith
      have ha1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr hs00.2) hS.le)
        (mul_nonneg hlam0 (mul_nonneg (sub_nonneg.mpr hθs1) (sub_nonneg.mpr hη1)))
      have ha2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr hs01.2) hS.le)
        (mul_nonneg hlam0 (mul_nonneg (sub_nonneg.mpr hθs1) hη0))
      have ha3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr hs10.2) hS.le)
        (mul_nonneg hlam0 (mul_nonneg hθs0 (sub_nonneg.mpr hη1)))
      have ha4 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((Int.cast_le (R := ℝ)).mpr hs11.2) hS.le)
        (mul_nonneg hlam0 (mul_nonneg hθs0 hη0))
      have ha0 := mul_le_mul_of_nonneg_left hg0_M (sub_nonneg.mpr hlam1)
      have htot := add_le_add (add_le_add (add_le_add (add_le_add ha0 ha1) ha2) ha3) ha4
      have hsum_id : (1 - lam) * M + lam * ((1 - θs) * (1 - η)) * S00 + lam * ((1 - θs) * η) * S01 +
          lam * (θs * (1 - η)) * S10 + lam * (θs * η) * S11 = M := by dsimp [M]; ring
      rw [show arcBound (binGArc b) (b.table.getD 0 []) 0 = evalG0 b from rfl]
      exact htot.trans (le_of_eq hsum_id)
    exact hab.trans hRHS_ge
  -- Now bound each `r ∈ {j, j + 1}` row by `-g r` using AM-GM and concavity!
  have hrow_gain : ∀ r ≤ b.n,
      ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) *
        ((1 - η) * (((evalSupports b).getD (r + i0) 0 : ℤ) : ℝ) / (scaleS : ℝ) +
         η * (((evalSupports b).getD (r + i0 + 1) 0 : ℤ) : ℝ) / (scaleS : ℝ)) ≤ -g r := by
    intro r hr
    simp_rw [mul_div_assoc]
    set Mr := -g r
    have h0 := evalGain_bound B ES hr (by omega : i0 ≤ 2 * b.n)
    have h1 := evalGain_bound B ES hr (by omega : i0 + 1 ≤ 2 * b.n)
    rw [← Nat.add_assoc r i0 1] at h1
    set w0 := (evalSupports b).getD (r + i0) 0
    set w1 := (evalSupports b).getD (r + i0 + 1) 0
    set u0 := (evalMaxR b).getD i0 0
    set u1 := (evalMaxR b).getD (i0 + 1) 0
    have hR12_pos : 0 < ‖R1‖ * ‖R2‖ := mul_pos hR1_pos hR2_pos
    have hR12_lo : (binAReal b) ^ 2 ≤ ‖R1‖ * ‖R2‖ := by
      rw [sq]; exact mul_le_mul hR1_lo hR2_lo B.haReal_pos.le hR1_pos.le
    by_cases hMr : 0 ≤ Mr
    · -- Case `Mr ≥ 0`: each term `≤ Mr` directly!
      have hterm : ∀ (w : ℤ) (u_i : ℤ),
          ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) /
            ((((if w ≥ 0 then b.a else u_i : ℤ) : ℝ) / (scaleS : ℝ)) ^ 2) ≤ Mr →
          ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((w : ℝ) / (scaleS : ℝ)) ≤ Mr := by
        intro w u_i hbd
        by_cases hw : w ≥ 0
        · simp only [hw, ↓reduceIte] at hbd
          have hnn : 0 ≤ (binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ)) :=
            mul_nonneg (sq_nonneg _) (div_nonneg (by exact_mod_cast hw) hS.le)
          calc ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((w : ℝ) / (scaleS : ℝ))
              = ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) / (‖R1‖ * ‖R2‖) := by ring
            _ ≤ ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) / (binAReal b) ^ 2 :=
                div_le_div_of_nonneg_left hnn (sq_pos_of_pos B.haReal_pos) hR12_lo
            _ ≤ Mr := hbd
        · have hnp : ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((w : ℝ) / (scaleS : ℝ)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity)
              (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hw))) hS.le)
          exact hnp.trans hMr
      have ht0 := hterm w0 u0 h0.2
      have ht1 := hterm w1 u1 h1.2
      have hre : ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) *
          ((1 - η) * ((w0 : ℝ) / (scaleS : ℝ)) + η * ((w1 : ℝ) / (scaleS : ℝ))) =
          (1 - η) * (((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((w0 : ℝ) / (scaleS : ℝ))) +
          η * (((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((w1 : ℝ) / (scaleS : ℝ))) := by ring
      rw [hre]; nlinarith
    · -- Case `Mr < 0`: BOTH `w0 < 0` and `w1 < 0`, use concavity of `Mr * U(v/2)^2` + AM-GM!
      have hMr_neg : Mr < 0 := not_le.mp hMr
      have hneg_w : ∀ (w : ℤ) (u_i : ℤ), 0 < u_i →
          ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) /
            ((((if w ≥ 0 then b.a else u_i : ℤ) : ℝ) / (scaleS : ℝ)) ^ 2) ≤ Mr →
          (binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ)) ≤ Mr * (((u_i : ℝ) / (scaleS : ℝ)) ^ 2) := by
        intro w u_i hu_i hbd
        have hw_neg : ¬ w ≥ 0 := by
          intro hw_nn
          simp only [hw_nn, ↓reduceIte] at hbd
          have hnn : 0 ≤ ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) / (((b.a : ℝ) / (scaleS : ℝ)) ^ 2) := by
            have : (0 : ℝ) ≤ (w : ℝ) / (scaleS : ℝ) := div_nonneg (by exact_mod_cast hw_nn) hS.le
            positivity
          linarith
        simp only [hw_neg, ↓reduceIte] at hbd
        have hu_sq_pos : 0 < ((u_i : ℝ) / (scaleS : ℝ)) ^ 2 :=
          sq_pos_of_pos (div_pos (by exact_mod_cast hu_i) hS)
        exact (div_le_iff₀ hu_sq_pos).mp hbd
      have hbound0 := hneg_w w0 u0 h0.1 h0.2
      have hbound1 := hneg_w w1 u1 h1.1 h1.2
      set U0 := binU b ((i0 : ℝ) / (2 * (b.n : ℝ)))
      set U1 := binU b (((i0 + 1 : ℕ) : ℝ) / (2 * (b.n : ℝ)))
      have hU0_pos : 0 < U0 := binU_pos B ES (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : i0 ≤ 2 * b.n)))
      have hU1_pos : 0 < U1 := binU_pos B ES (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast (by omega : i0 + 1 ≤ 2 * b.n)))
      have hU0_le : U0 ≤ (u0 : ℝ) / (scaleS : ℝ) := binU_le_evalMaxR B (by omega)
      have hU1_le : U1 ≤ (u1 : ℝ) / (scaleS : ℝ) := binU_le_evalMaxR B (by omega)
      have hsq0 : U0 ^ 2 ≤ ((u0 : ℝ) / (scaleS : ℝ)) ^ 2 := pow_le_pow_left₀ hU0_pos.le hU0_le 2
      have hsq1 : U1 ^ 2 ≤ ((u1 : ℝ) / (scaleS : ℝ)) ^ 2 := pow_le_pow_left₀ hU1_pos.le hU1_le 2
      have hb0 : (binXReal b) ^ 2 * ((w0 : ℝ) / (scaleS : ℝ)) ≤ Mr * U0 ^ 2 :=
        hbound0.trans (mul_le_mul_of_nonpos_left hsq0 hMr_neg.le)
      have hb1 : (binXReal b) ^ 2 * ((w1 : ℝ) / (scaleS : ℝ)) ≤ Mr * U1 ^ 2 :=
        hbound1.trans (mul_le_mul_of_nonpos_left hsq1 hMr_neg.le)
      -- Concavity of `x ↦ Mr * x^2`: `(1-η) U0^2 + η U1^2 ≥ ((1-η) U0 + η U1)^2`
      have hconv_sq : ((1 - η) * U0 + η * U1) ^ 2 ≤ (1 - η) * U0 ^ 2 + η * U1 ^ 2 := by
        have hdiff : (1 - η) * U0 ^ 2 + η * U1 ^ 2 - ((1 - η) * U0 + η * U1) ^ 2 =
            (1 - η) * η * (U0 - U1) ^ 2 := by ring
        have hnn : 0 ≤ (1 - η) * η * (U0 - U1) ^ 2 :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr hη1) hη0) (sq_nonneg _)
        linarith [hdiff, hnn]
      -- Affine identity: `(1 - η) * U0 + η * U1 = (binU b t1 + binU b t2) / 2`!
      have hU_mid : (1 - η) * U0 + η * U1 = (binU b t1 + binU b t2) / 2 := by
        have hlin_u : (1 - η) * ((i0 : ℝ) / (2 * (b.n : ℝ))) + η * (((i0 + 1 : ℕ) : ℝ) / (2 * (b.n : ℝ))) =
            (t1 + t2) / 2 := by
          dsimp [η, u]; push_cast; field_simp [hnR.ne']; ring
        dsimp only [U0, U1]; unfold binU
        linear_combination binSecantReal b * (((listMax (b.table.getD b.n []) : ℝ) / (scaleS : ℝ)) - 1) * hlin_u
      -- AM-GM: `‖R1‖ * ‖R2‖ ≤ binU b t1 * binU b t2 ≤ ((binU b t1 + binU b t2) / 2)^2`!
      have hamgm : ‖R1‖ * ‖R2‖ ≤ ((1 - η) * U0 + η * U1) ^ 2 := by
        rw [hU_mid]
        have h1 : ‖R1‖ * ‖R2‖ ≤ binU b t1 * binU b t2 :=
          mul_le_mul hR1_U hR2_U hR2_pos.le (binU_pos B ES ht1_0 ht1_1).le
        have h2 : binU b t1 * binU b t2 ≤ ((binU b t1 + binU b t2) / 2) ^ 2 := by
          have hdiff : ((binU b t1 + binU b t2) / 2) ^ 2 - binU b t1 * binU b t2 =
              ((binU b t1 - binU b t2) / 2) ^ 2 := by ring
          have hnn : 0 ≤ ((binU b t1 - binU b t2) / 2) ^ 2 := sq_nonneg _
          linarith [hdiff, hnn]
        exact h1.trans h2
      have hcomb_w : (binXReal b) ^ 2 * ((1 - η) * ((w0 : ℝ) / (scaleS : ℝ)) + η * ((w1 : ℝ) / (scaleS : ℝ))) ≤
          Mr * (‖R1‖ * ‖R2‖) := by
        have h1 : (binXReal b) ^ 2 * ((1 - η) * ((w0 : ℝ) / (scaleS : ℝ)) + η * ((w1 : ℝ) / (scaleS : ℝ))) ≤
            Mr * ((1 - η) * U0 ^ 2 + η * U1 ^ 2) := by
          have hadd := add_le_add (mul_le_mul_of_nonneg_left hb0 (sub_nonneg.mpr hη1))
            (mul_le_mul_of_nonneg_left hb1 hη0)
          exact (le_of_eq (by ring)).trans (hadd.trans (le_of_eq (by ring)))
        exact h1.trans (mul_le_mul_of_nonpos_left (hamgm.trans hconv_sq) hMr_neg.le)
      rw [div_mul_eq_mul_div, div_le_iff₀ hR12_pos]
      exact hcomb_w
  have hfac_nn : 0 ≤ (binXReal b) ^ 2 / (‖R1‖ * ‖R2‖) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hQ_bound hfac_nn
  have hj0 := hrow_gain j hj.le
  have hj1 := hrow_gain (j + 1) hj
  rw [mul_add, ← mul_assoc, ← mul_assoc,
    mul_comm ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) (1 - θs),
    mul_comm ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) θs,
    mul_assoc, mul_assoc] at hmul
  exact hmul.trans (add_le_add (mul_le_mul_of_nonneg_left hj0 (sub_nonneg.mpr hθs1))
    (mul_le_mul_of_nonneg_left hj1 hθs0))

/-- **Lemma 6.1 (Continuous simultaneous induction)**:
    For any certified continuous bin `b` (`checkBin b = true`, `b.d = 0`), if `q ≠ 0` has
    `‖q‖ / q = exp(I * θ)` with `θ ∈ [binAngle b.left, binAngle b.right]`, `Bparam = ‖q‖ * binXReal b`,
    `weightedRemDeg G p ≤ Bparam`, and (if `b.triangle = true`) `G` is triangle-free with
    `6 * maxEdgeWeight G p ≤ Bparam`, then `pottsZ G p q ≠ 0`. -/
theorem bin_zero_free_continuous {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {b : BinSpec} (hcheck : checkBin b = true) (hd0 : b.d = 0)
    {q : ℂ} (hq : q ≠ 0) {θ Bparam : ℝ}
    (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hBpos : 0 < Bparam) (hBD : weightedRemDeg G p ≤ Bparam)
    (hscale : Bparam / ‖q‖ = binXReal b)
    (hθ1 : binAngle b.left ≤ θ) (hθ2 : θ ≤ binAngle b.right)
    (htri : b.triangle = true → IsTriangleFree G ∧ 6 * maxEdgeWeight G p ≤ Bparam) :
    pottsZ G p q ≠ 0 := by
  let B := unpack_checkBin hcheck
  have ES := unpack_evalSlacks B
  have hS := scaleS_pos
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  -- Strong induction on `S.card` proving `ContInv G p b q Bparam S` for all `S : Finset V`!
  have hInd : ∀ k : ℕ, ∀ S : Finset V, S.card = k → ContInv G p b q Bparam S := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hScard
      have hSub : ∀ S' : Finset V, S' ⊂ S → ContInv G p b q Bparam S' := fun S' hS' =>
        ih S'.card (hScard ▸ Finset.card_lt_card hS') S' rfl
      by_cases hSe : S = ∅
      · -- Base case `S = ∅`
        subst hSe
        refine ⟨by rw [fieldZ_empty]; exact one_ne_zero,
          fun v hv => absurd hv.1 (Finset.notMem_empty v),
          fun A _ htT m hm => ?_, fun A _ => ?_,
          fun v hv => absurd hv.1 (Finset.notMem_empty v)⟩
        · have ht0 : contFieldSize Bparam ∅ A = 0 := by simp [contFieldSize]
          have hQ1 : fieldQ G p q ∅ A = 1 := by simp [fieldQ, fieldZ_empty]
          rw [ht0, hQ1]
          have h0k := Ypwl_knot B m 0 (Nat.zero_le _)
          simp only [Nat.cast_zero, zero_div] at h0k
          rw [h0k, Ytilde_zero B hm, projDir_one]
        · have ht0 : contFieldSize Bparam ∅ A = 0 := by simp [contFieldSize]
          have hQ1 : fieldQ G p q ∅ A = 1 := by simp [fieldQ, fieldZ_empty]
          rw [ht0, hQ1, norm_one,
            contM_eq_L_of_le _ _ _ B.hTReal_nonneg]
          exact B.hLReal_ge_one
      · -- Inductive step: `S` is nonempty!
        -- (1) Unrestricted `root` test → `fieldZ G p q S 0 ≠ 0`!
        obtain ⟨v0, hv0⟩ := Finset.ne_empty_iff_nonempty.mp hSe
        have hInv_v0 := hSub (S.erase v0) (Finset.erase_ssubset hv0)
        have hZ : fieldZ G p q S 0 ≠ 0 := by
          have hNv_elig : ContEligibleField p Bparam (S.erase v0) (nbhdField p v0) :=
            contEligibleField_nbhd hp hBD S v0
          have hNv_size : contFieldSize Bparam (S.erase v0) (nbhdField p v0) ≤ 2 := by
            unfold contFieldSize nbhdField
            rw [inv_mul_le_iff₀ hBpos]
            have h1 : ∑ x ∈ S.erase v0, p v0 x ≤ ∑ x : V, p v0 x :=
              Finset.sum_le_univ_sum_of_nonneg (fun x => hp.nonneg v0 x)
            have h2 := sum_le_two_mul_weightedRemDeg hp Finset.univ v0
            linarith
          have h2_T : (2 : ℝ) ≤ binTReal b := by
            unfold binTReal; rw [le_div_iff₀ hnR]
            have : 2 * b.n ≤ b.endIdx := by have := B.hend3n; omega
            exact_mod_cast this
          have hpoly := hInv_v0.2.2.1 (nbhdField p v0) hNv_elig (hNv_size.trans h2_T) (b.m / 2)
            (by have := B.hm_pos; omega)
          have h2_eq : ((2 * b.n : ℕ) : ℝ) / (b.n : ℝ) = 2 := by
            push_cast; field_simp [hnR.ne']
          have hch := Ypwl_le_origin_chord B (by have := B.hm_pos; omega : b.m / 2 < b.m)
            (mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x _ => hp.nonneg v0 x))
            hNv_size (by norm_num : (0 : ℝ) < 2) h2_T
          have hknot2 : Ypwl b (b.m / 2) 2 ≤ (((b.table.getD (2 * b.n) []).getD (b.m / 2) 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
            rw [← h2_eq, Ypwl_knot B (b.m / 2) (2 * b.n) (by have := B.hend3n; omega)]
            exact Ytilde_le_table B (2 * b.n) (by have := B.hm_pos; omega)
          have hroot_negR : (((b.table.getD (2 * b.n) []).getD (b.m / 2) 0 : ℤ) : ℝ) / (scaleS : ℝ) < 0 := by
            have hr := ES.hroot_neg; simp only [hd0, lt_self_iff_false, ↓reduceIte] at hr
            exact div_neg_of_neg_of_pos (by exact_mod_cast hr) hS
          have hgrid_pi := B.hgrid_half
          have hcos_pi : Real.cos (gridDir b ((b.m / 2 : ℕ) : ℤ)) = -1 := by rw [hgrid_pi, Real.cos_pi]
          have hproj_neg : projDir (gridDir b ((b.m / 2 : ℕ) : ℤ))
              (fieldQ G p q (S.erase v0) (nbhdField p v0)) < 0 := by
            have ht0 : 0 ≤ contFieldSize Bparam (S.erase v0) (nbhdField p v0) :=
              mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x _ => hp.nonneg v0 x)
            have hlam0 : 0 ≤ contFieldSize Bparam (S.erase v0) (nbhdField p v0) / 2 := div_nonneg ht0 (by norm_num)
            have hlam1 : 0 ≤ 1 - contFieldSize Bparam (S.erase v0) (nbhdField p v0) / 2 := by linarith
            rw [hcos_pi] at hch
            change Ypwl b (b.m / 2) (contFieldSize Bparam (S.erase v0) (nbhdField p v0)) ≤
              (1 - contFieldSize Bparam (S.erase v0) (nbhdField p v0) / 2) * (-1) +
              contFieldSize Bparam (S.erase v0) (nbhdField p v0) / 2 * Ypwl b (b.m / 2) 2 at hch
            by_cases htzero : contFieldSize Bparam (S.erase v0) (nbhdField p v0) = 0
            · rw [htzero] at hch hpoly; linarith
            · have htp : 0 < contFieldSize Bparam (S.erase v0) (nbhdField p v0) / 2 :=
                div_pos (lt_of_le_of_ne ht0 (Ne.symm htzero)) (by norm_num)
              have hy2_neg : Ypwl b (b.m / 2) 2 < 0 := lt_of_le_of_lt hknot2 hroot_negR
              have hprod_neg : contFieldSize Bparam (S.erase v0) (nbhdField p v0) / 2 * Ypwl b (b.m / 2) 2 < 0 :=
                mul_neg_of_pos_of_neg htp hy2_neg
              linarith
          rw [hgrid_pi, projDir_pi] at hproj_neg
          have hQne : fieldQ G p q (S.erase v0) (nbhdField p v0) ≠ 0 := fun h => by
            rw [h, Complex.zero_re] at hproj_neg; linarith
          rw [← delRatio_eq_fieldQ_nbhd hp hq hv0] at hQne
          rw [fieldZ_eq_mul_delRatio hq hInv_v0.1]
          exact mul_ne_zero (mul_ne_zero hq hQne) hInv_v0.1
        -- (2) Ratio invariants on `S` (`pos`, `low`, `high`, `U(τ)`, `ratio modulus`, `tail at 0/1`)!
        have hRatios : ∀ v, ContEligible p Bparam S v →
            let R := delRatio G p q S v
            let τ := Bparam⁻¹ * ∑ u ∈ S.erase v, p v u
            binAngle b.lower ≤ Complex.arg R ∧ Complex.arg R ≤ binAngle b.upper ∧
            binAReal b ≤ ‖R‖ ∧ ‖R‖ ≤ binU b τ ∧
            (Bparam / ‖q‖) * (2 + (Real.exp 1 - 2) * contLambda p Bparam S v) ≤ ‖R‖ := by
          intro v hv R τ
          have hInv_v := hSub (S.erase v) (Finset.erase_ssubset hv.1)
          have hNv_elig : ContEligibleField p Bparam (S.erase v) (nbhdField p v) :=
            contEligibleField_nbhd hp hBD S v
          have hτ0 : 0 ≤ τ := mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x _ => hp.nonneg v x)
          have hτ1 : τ ≤ 1 := by
            dsimp [τ]; rw [inv_mul_le_iff₀ hBpos, mul_one]
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset v S) (fun x _ _ => hp.nonneg v x)).trans hv.2
          have h1_T : (1 : ℝ) ≤ binTReal b := by
            unfold binTReal; rw [le_div_iff₀ hnR, one_mul]; have := B.hend3n; exact_mod_cast (by omega : b.n ≤ b.endIdx)
          have hR_eq : R = fieldQ G p q (S.erase v) (nbhdField p v) := delRatio_eq_fieldQ_nbhd hp hq hv.1
          -- Exact-intercept chord at knot `n` (`t = 1`) for `R`!
          have hchord_R : ∀ m < b.m,
              projDir (gridDir b m) R ≤ (1 - τ) * Real.cos (gridDir b m) +
                τ * (((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
            intro m hm
            rw [hR_eq]
            have hpoly := hInv_v.2.2.1 (nbhdField p v) hNv_elig (hτ1.trans h1_T) m hm
            have hch := Ypwl_le_origin_chord B hm hτ0 hτ1 zero_lt_one h1_T
            have h1eq : (b.n : ℝ) / (b.n : ℝ) = 1 := div_self hnR.ne'
            have hkn : Ypwl b m 1 ≤ (((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
              rw [← h1eq, Ypwl_knot B m b.n (by have := B.hend3n; omega)]
              exact Ytilde_le_table B b.n hm
            simp only [div_one] at hch
            have hmul := mul_le_mul_of_nonneg_left hkn hτ0
            change projDir (gridDir b m) (fieldQ G p q (S.erase v) (nbhdField p v)) ≤ Ypwl b m τ at hpoly
            linarith [show τ * (((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) =
                τ * ((((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) by ring]
          -- (2a) `pos`: `0 < R.re`
          have hRe_pos : 0 < R.re := by
            have hc := hchord_R (b.m / 2) (by have := B.hm_pos; omega)
            rw [B.hgrid_half, projDir_pi, Real.cos_pi, mul_div_assoc] at hc
            have hneg : (((b.table.getD b.n []).getD (b.m / 2) 0 : ℤ) : ℝ) / (scaleS : ℝ) < 0 :=
              div_neg_of_neg_of_pos (by exact_mod_cast ES.hpos_neg) hS
            by_cases hτz : τ = 0
            · rw [hτz] at hc; linarith
            · have hτp : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
              have hprod_neg := mul_neg_of_pos_of_neg hτp hneg
              linarith
          -- (2b) `low` & `high` → `arg R ∈ [lower, upper]`!
          have hrowN_len : (b.table.getD b.n []).length = b.m := B.hrow_len b.n (by have := B.hend3n; omega)
          have hlow : projDir (binAngle b.lower - Real.pi / 2) R ≤ 0 := by
            have hp_l := projDir_le_exact_intercept_projectRow B (b.table.getD b.n []) hrowN_len hτ0 hτ1
              (fun m hm => by simpa [mul_div_assoc] using hchord_R m hm) (b.lower - halfTurnP / 2)
            rw [binAngle_sub_half] at hp_l
            have hcos_np : Real.cos (binAngle b.lower - Real.pi / 2) ≤ 0 := by
              rw [Real.cos_sub_pi_div_two]
              have hl := B.hlower_bounds
              have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -binAngle b.lower by linarith)
                (show -binAngle b.lower ≤ Real.pi by linarith [Real.pi_pos])
              rw [Real.sin_neg] at this; linarith
            have hpr_neg : (((projectRow (b.table.getD b.n []) (b.lower - halfTurnP / 2) : ℤ) : ℝ) / (scaleS : ℝ)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ES.hlow_neg.le) hS.le
            nlinarith
          have hhigh : projDir (binAngle b.upper + Real.pi / 2) R ≤ 0 := by
            have hp_h := projDir_le_exact_intercept_projectRow B (b.table.getD b.n []) hrowN_len hτ0 hτ1
              (fun m hm => by simpa [mul_div_assoc] using hchord_R m hm) (b.upper + halfTurnP / 2)
            rw [binAngle_add_half] at hp_h
            have hcos_np : Real.cos (binAngle b.upper + Real.pi / 2) ≤ 0 := by
              rw [Real.cos_add_pi_div_two]
              have hu := B.hupper_bounds
              have := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [Real.pi_pos])
              linarith
            have hpr_neg : (((projectRow (b.table.getD b.n []) (b.upper + halfTurnP / 2) : ℤ) : ℝ) / (scaleS : ℝ)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ES.hhigh_neg.le) hS.le
            nlinarith
          have harg := arg_mem_Icc_of_sector_rays B.hlower_bounds.1 B.hlower_bounds.2
            B.hupper_bounds.1 B.hupper_bounds.2 hRe_pos hlow hhigh
          -- (2c) Upper modulus bound `‖R‖ ≤ binU b τ`!
          have hRU : ‖R‖ ≤ binU b τ := by
            have ht := norm_le_exact_chord_tight B (b.table.getD b.n []) hrowN_len ES.hu1_pos.le hτ0 hτ1
              (fun m hm => by simpa [mul_div_assoc] using hchord_R m hm)
            have hsec1 := B.hsecant_ge_one
            unfold binU binSecantReal at ht ⊢
            nlinarith
          -- (2d) Reverse second-order lower bound on `projDir (binAngle b.p) R`!
          set gR : ℕ → ℝ := fun r => ((evalGain b r : ℤ) : ℝ) / (scaleS : ℝ)
          set l_p : ℝ := ((binSlope b : ℤ) : ℝ) / (scaleS : ℝ)
          have hlp : -projDir (binAngle b.p) (-(Bparam : ℂ) / q) ≤ l_p :=
            neg_projDir_neg_scale_div_q_le_slope B hq hz hscale hθ1 hθ2
          have hrev := continuous_reverse_ratio_lower hp hq hBpos hBD S hv (binAngle b.p) l_p hlp B.hn_pos gR
            hInv_v.1 (fun i hi => (hSub ((S.erase v).erase i)
              ((Finset.erase_ssubset hi.1).trans (Finset.erase_ssubset hv.1))).1)
            (fun i hi i2 hi2 => (hSub (((S.erase v).erase i).erase i2)
              (((Finset.erase_ssubset hi2.1).trans (Finset.erase_ssubset hi.1)).trans (Finset.erase_ssubset hv.1))).1)
            (fun j hj s hs i hi i2 hi2 A' hA' hsA' =>
              lower_curv_continuous hp B ES hq hz hBpos hBD hscale hθ1 hθ2 (S.erase v) hInv_v
                (fun S'' hS'' => hSub S'' (hS''.trans (Finset.erase_ssubset hv.1))) hj hs hi hi2 hA' hsA')
          set γ_real : ℝ := (6 * (b.n : ℝ) ^ 2)⁻¹ *
            ∑ j ∈ Finset.range b.n, ((3 * ((b.n : ℝ) - (j : ℝ)) - 1) * gR j + (3 * ((b.n : ℝ) - (j : ℝ)) - 2) * gR (j + 1))
          have hgam_le : ((evalGam b : ℤ) : ℝ) / (scaleS : ℝ) ≤ γ_real := by
            set num : ℤ := ∑ j ∈ Finset.range b.n,
              ((3 * (Int.ofNat b.n - Int.ofNat j) - 1) * (evalGs b).getD j 0 +
               (3 * (Int.ofNat b.n - Int.ofNat j) - 2) * (evalGs b).getD (j + 1) 0)
            have hgam_eq : evalGam b = fdiv num (6 * Int.ofNat b.n * Int.ofNat b.n) := by
              unfold evalGam; simp only [hd0, lt_self_iff_false, ↓reduceIte]
              congr 1
              have hf := foldl_add_range (fun j =>
                (3 * (Int.ofNat b.n - Int.ofNat j) - 1) * (evalGs b).getD j 0 +
                (3 * (Int.ofNat b.n - Int.ofNat j) - 2) * (evalGs b).getD (j + 1) 0) b.n 0
              simp only [zero_add] at hf
              convert hf using 2; funext acc j; ring
            rw [hgam_eq]
            have h6n2 : (0 : ℤ) < 6 * Int.ofNat b.n * Int.ofNat b.n := by
              change (0 : ℤ) < 6 * (b.n : ℤ) * (b.n : ℤ); have := B.hn_pos; nlinarith
            have hfd := fdiv_le_real num (6 * Int.ofNat b.n * Int.ofNat b.n) h6n2
            have hgs_get : ∀ r ≤ b.n, (evalGs b).getD r 0 = evalGain b r := fun r hr => by
              unfold evalGs; simp [List.getD_eq_getElem?_getD, show r < b.n + 1 by omega]
            have hsum_cast : (num : ℝ) / (scaleS : ℝ) =
                ∑ j ∈ Finset.range b.n,
                  ((3 * ((b.n : ℝ) - (j : ℝ)) - 1) * gR j + (3 * ((b.n : ℝ) - (j : ℝ)) - 2) * gR (j + 1)) := by
              dsimp only [num]
              rw [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjn : j < b.n := Finset.mem_range.mp hj
              rw [hgs_get j hjn.le, hgs_get (j + 1) hjn]
              dsimp [gR]; push_cast; ring
            calc ((fdiv num (6 * Int.ofNat b.n * Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ)
                ≤ ((num : ℝ) / ((6 * Int.ofNat b.n * Int.ofNat b.n : ℤ) : ℝ)) / (scaleS : ℝ) :=
                  div_le_div_of_nonneg_right hfd hS.le
              _ = (6 * (b.n : ℝ) ^ 2)⁻¹ * ((num : ℝ) / (scaleS : ℝ)) := by
                  simp only [Int.cast_mul, Int.cast_ofNat, Int.ofNat_eq_natCast, Int.cast_natCast]
                  field_simp [hnR.ne', hS.ne']
              _ = γ_real := by rw [hsum_cast]
          have hbase_le : ((evalBase b : ℤ) : ℝ) / (scaleS : ℝ) ≤ Real.cos (binAngle b.p) - l_p :=
            evalBase_le_cos_sub_slope
          have hlp_nn : 0 ≤ l_p := by
            dsimp [l_p]; unfold binSlope
            have h1 : (0 : ℝ) ≤ ((hiRat (binXNum b) (binXDen b) : ℤ) : ℝ) / (scaleS : ℝ) :=
              le_trans B.hxReal_pos.le (hiRat_ge_real _ _ B.hxden_pos)
            have h2 : (0 : ℝ) ≤ ((maxInt 0 (cosMax (b.left - b.p) (b.right - b.p)) : ℤ) : ℝ) / (scaleS : ℝ) := by
              rw [maxInt_eq]; exact div_nonneg (by exact_mod_cast le_max_left 0 _) hS.le
            exact (mul_nonneg h1 h2).trans (mul_le_mulUp_real _ _)
          have hlam_nn := contLambda_nonneg hp hBpos S v
          have hlam_le1 := contLambda_le_one hp hBpos hv
          have hR_ge_proj : Real.cos (binAngle b.p) - l_p * τ + γ_real * contLambda p Bparam S v ≤ ‖R‖ :=
            hrev.trans (projDir_le_norm _ _)
          -- (2e) Uniform modulus `binAReal b ≤ ‖R‖` (with triangle-free `5/6` bonus!)
          have hR_a : binAReal b ≤ ‖R‖ := by
            have hmod : binAReal b ≤ ((evalBase b : ℤ) : ℝ) / (scaleS : ℝ) + ((evalBonus b : ℤ) : ℝ) / (scaleS : ℝ) := by
              have h1 : (b.a : ℝ) / (scaleS : ℝ) ≤ ((evalBase b + evalBonus b : ℤ) : ℝ) / (scaleS : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast ES.hmod_gt.le) hS.le
              unfold binAReal; push_cast at h1; rwa [add_div] at h1
            unfold evalBonus at hmod
            dsimp only at hmod
            by_cases htf : b.triangle = true ∧ evalGam b > 0 ∧ binSlope b ≥ 2 * evalGam b
            · have hcond : (b.triangle && decide (evalGam b > 0) && decide (binSlope b ≥ 2 * evalGam b)) = true := by
                simp [htf.1, htf.2.1, htf.2.2]
              rw [hcond] at hmod; simp only [↓reduceIte] at hmod
              obtain ⟨htf_G, h6p⟩ := htri htf.1
              have hlam_tf := contLambda_triangle_free_ge hp htf_G hBpos h6p S v
              have hgam_pos : (0 : ℝ) < ((evalGam b : ℤ) : ℝ) / (scaleS : ℝ) :=
                div_pos (by exact_mod_cast htf.2.1) hS
              have hlp_ge2 : 2 * (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) ≤ l_p := by
                dsimp [l_p]
                have h1 : ((2 * evalGam b : ℤ) : ℝ) / (scaleS : ℝ) ≤ (binSlope b : ℝ) / (scaleS : ℝ) :=
                  div_le_div_of_nonneg_right (by exact_mod_cast htf.2.2) hS.le
                push_cast at h1
                exact (le_of_eq (by ring)).trans h1
              have h56 : ((fdiv (5 * evalGam b) 6 : ℤ) : ℝ) / (scaleS : ℝ) ≤
                  (5 / 6 : ℝ) * (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) := by
                have hf := fdiv_le_real (5 * evalGam b) 6 (by decide)
                have hf' := div_le_div_of_nonneg_right hf hS.le
                push_cast at hf'
                exact hf'.trans (le_of_eq (by ring))
              -- Quadratic `c_p - l_p * τ + γ * (τ^2 - τ / 6)` minimized at `τ = 1` when `l_p ≥ 2 γ > 0`!
              have hquad : Real.cos (binAngle b.p) - l_p + (5 / 6 : ℝ) * (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) ≤
                  Real.cos (binAngle b.p) - l_p * τ + (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) * (τ ^ 2 - τ / 6) := by
                have hfac : (Real.cos (binAngle b.p) - l_p * τ + (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) * (τ ^ 2 - τ / 6)) -
                    (Real.cos (binAngle b.p) - l_p + (5 / 6 : ℝ) * (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ))) =
                    (1 - τ) * (l_p - (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) * (τ + 5 / 6)) := by ring
                have hpos2 : 0 ≤ l_p - (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) * (τ + 5 / 6) := by nlinarith
                have := mul_nonneg (show 0 ≤ 1 - τ by linarith) hpos2
                linarith
              have hlam_mul : (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) * (τ ^ 2 - τ / 6) ≤
                  γ_real * contLambda p Bparam S v := by
                calc (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) * (τ ^ 2 - τ / 6)
                    ≤ (((evalGam b : ℤ) : ℝ) / (scaleS : ℝ)) * contLambda p Bparam S v :=
                      mul_le_mul_of_nonneg_left hlam_tf hgam_pos.le
                  _ ≤ γ_real * contLambda p Bparam S v :=
                      mul_le_mul_of_nonneg_right hgam_le hlam_nn
              linarith
            · have hcond : (b.triangle && decide (evalGam b > 0) && decide (binSlope b ≥ 2 * evalGam b)) = false := by
                by_contra hne
                have ht : (b.triangle && decide (evalGam b > 0) && decide (binSlope b ≥ 2 * evalGam b)) = true :=
                  Bool.eq_true_of_not_eq_false hne
                simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
                exact htf ⟨ht.1.1, ht.1.2, ht.2⟩
              rw [hcond] at hmod; simp only [Bool.false_eq_true, ↓reduceIte] at hmod
              have hmin_le : ((min 0 (evalGam b) : ℤ) : ℝ) / (scaleS : ℝ) ≤ γ_real * contLambda p Bparam S v := by
                have hmin_le0 : ((min 0 (evalGam b) : ℤ) : ℝ) / (scaleS : ℝ) ≤ 0 :=
                  div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast min_le_left 0 (evalGam b)) hS.le
                have hmin_leg : ((min 0 (evalGam b) : ℤ) : ℝ) / (scaleS : ℝ) ≤ γ_real :=
                  (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right 0 (evalGam b)) hS.le).trans hgam_le
                by_cases hγ : 0 ≤ γ_real
                · exact hmin_le0.trans (mul_nonneg hγ hlam_nn)
                · calc ((min 0 (evalGam b) : ℤ) : ℝ) / (scaleS : ℝ) ≤ γ_real := hmin_leg
                    _ = γ_real * 1 := (mul_one _).symm
                    _ ≤ γ_real * contLambda p Bparam S v := mul_le_mul_of_nonpos_left hlam_le1 (le_of_not_ge hγ)
              nlinarith
          -- (2f) Tail lower bound `(Bparam / ‖q‖) * (2 + (exp 1 - 2) * λ_v) ≤ ‖R‖`!
          have hR_tail : (Bparam / ‖q‖) * (2 + (Real.exp 1 - 2) * contLambda p Bparam S v) ≤ ‖R‖ := by
            obtain ⟨_, hn0, hn1⟩ := tail_continuous_spec B hd0
            have hb0 : 2 * binXReal b ≤ ((evalBase b : ℤ) : ℝ) / (scaleS : ℝ) :=
              hn0.trans (div_le_div_of_nonneg_right (by exact_mod_cast ES.hneed0_gt.le) hS.le)
            have hb1 : binXReal b * Real.exp 1 ≤ ((evalBase b : ℤ) : ℝ) / (scaleS : ℝ) + ((evalGam b : ℤ) : ℝ) / (scaleS : ℝ) := by
              have h1 : binXReal b * Real.exp 1 ≤ ((evalBase b + evalGam b : ℤ) : ℝ) / (scaleS : ℝ) :=
                hn1.trans (div_le_div_of_nonneg_right (by exact_mod_cast ES.hneed1_gt.le) hS.le)
              push_cast at h1; rwa [add_div] at h1
            rw [hscale]
            have hconv : binXReal b * (2 + (Real.exp 1 - 2) * contLambda p Bparam S v) =
                (1 - contLambda p Bparam S v) * (2 * binXReal b) +
                contLambda p Bparam S v * (binXReal b * Real.exp 1) := by ring
            rw [hconv]
            have hcomb := add_le_add
              (mul_le_mul_of_nonneg_left hb0 (show 0 ≤ 1 - contLambda p Bparam S v by linarith))
              (mul_le_mul_of_nonneg_left hb1 hlam_nn)
            have hgam_mul := mul_le_mul_of_nonneg_right hgam_le hlam_nn
            nlinarith
          exact ⟨harg.1, harg.2, hR_a, hRU, hR_tail⟩
        -- (3) Polygon update step on `S` (Lemma 5.2)!
        have hPoly_S : ∀ A, ContEligibleField p Bparam S A → contFieldSize Bparam S A ≤ binTReal b →
            ∀ m < b.m, projDir (gridDir b m) (fieldQ G p q S A) ≤ Ypwl b m (contFieldSize Bparam S A) := by
          refine polygon_step_continuous hp B hd0 hq hz hBpos hBD hscale hθ1 hθ2 S hZ
            (fun i hi => (hSub (S.erase i) (Finset.erase_ssubset hi.1)).1)
            (fun i hi i2 hi2 => (hSub ((S.erase i).erase i2)
              ((Finset.erase_ssubset hi2.1).trans (Finset.erase_ssubset hi.1))).1)
            (fun i hi => by
              obtain ⟨h1, h2, h3, h4, _⟩ := hRatios i hi
              have ht0 : 0 ≤ Bparam⁻¹ * ∑ u ∈ S.erase i, p i u :=
                mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x _ => hp.nonneg i x)
              have ht1 : Bparam⁻¹ * ∑ u ∈ S.erase i, p i u ≤ 1 := by
                rw [inv_mul_le_iff₀ hBpos, mul_one]
                exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i S) (fun x _ _ => hp.nonneg i x)).trans hi.2
              exact ⟨h1, h2, h3, h4.trans (binU_le_umax B ES ht0 ht1)⟩)
            (fun i hi i2 hi2 => by
              obtain ⟨h1, h2, h3, h4, _⟩ := (hSub (S.erase i) (Finset.erase_ssubset hi.1)).2.1 i2 hi2
              have ht0 : 0 ≤ Bparam⁻¹ * ∑ u ∈ (S.erase i).erase i2, p i2 u :=
                mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x _ => hp.nonneg i2 x)
              have ht1 : Bparam⁻¹ * ∑ u ∈ (S.erase i).erase i2, p i2 u ≤ 1 := by
                rw [inv_mul_le_iff₀ hBpos, mul_one]
                exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i2 _) (fun x _ _ => hp.nonneg i2 x)).trans hi2.2
              exact ⟨h1, h2, h3, h4.trans (binU_le_umax B ES ht0 ht1)⟩)
            (fun i hi i2 hi2 => (hSub ((S.erase i).erase i2)
              ((Finset.erase_ssubset hi2.1).trans (Finset.erase_ssubset hi.1))).2.2.1)
            (fun i hi i2 hi2 => (hSub ((S.erase i).erase i2)
              ((Finset.erase_ssubset hi2.1).trans (Finset.erase_ssubset hi.1))).2.2.2.1)
        -- (4) Tail cap `‖Q_S(A)‖ ≤ L` for `t ≤ T` (`tail`), then `large_field_continuous`!
        have hMsmall : ∀ A, ContEligibleField p Bparam S A → contFieldSize Bparam S A ≤ binTReal b →
            ‖fieldQ G p q S A‖ ≤ binLReal b := by
          intro A hA htT
          set t := contFieldSize Bparam S A
          have ht0 : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hBpos.le) (Finset.sum_nonneg fun x hx => (hA x hx).1)
          have hTpos : 0 < binTReal b := div_pos (by exact_mod_cast (by have := B.hend3n; have := B.hn_pos; omega : 0 < b.endIdx)) hnR
          set lam := t / binTReal b
          have hlam0 : 0 ≤ lam := div_nonneg ht0 hTpos.le
          have hlam1 : lam ≤ 1 := (div_le_one hTpos).mpr htT
          have hchord_T : ∀ m < b.m,
              projDir (gridDir b m) (fieldQ G p q S A) ≤
                (1 - lam) * Real.cos (gridDir b m) + lam * (((b.table.getD b.endIdx []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
            intro m hm
            have hpoly := hPoly_S A hA htT m hm
            have hch := Ypwl_le_origin_chord B hm ht0 htT hTpos (le_refl _)
            have hkn : Ypwl b m (binTReal b) ≤ (((b.table.getD b.endIdx []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
              unfold binTReal; rw [Ypwl_knot B m b.endIdx (le_refl _)]; exact Ytilde_le_table B b.endIdx hm
            have hmul := mul_le_mul_of_nonneg_left hkn hlam0
            linarith [show lam * (((b.table.getD b.endIdx []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) =
                lam * ((((b.table.getD b.endIdx []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) by ring]
          have hnorm := norm_le_of_exact_intercept_chord B (b.table.getD b.endIdx [])
            (B.hrow_len b.endIdx (le_refl _)) hlam0 hlam1
            (fun m hm => by simpa [mul_div_assoc] using hchord_T m hm)
          have hma_le : max 0 (((mulUp (listMax (b.table.getD b.endIdx [])) (binSecant b) : ℤ) : ℝ) / (scaleS : ℝ)) ≤
              binLReal b := by
            apply max_le (le_trans zero_le_one B.hLReal_ge_one)
            exact div_le_div_of_nonneg_right (by exact_mod_cast ES.hlim_gt.le) hS.le
          have hL1 := B.hLReal_ge_one
          nlinarith
        obtain ⟨hKS, hMS⟩ := large_field_continuous hp hq hBpos hBD B.hLReal_ge_one B.hTReal_nonneg S hZ
          (fun v hv => (hSub (S.erase v) (Finset.erase_ssubset hv)).1)
          (fun v hv i hi => (hSub ((S.erase v).erase i) ((Finset.erase_ssubset hi).trans (Finset.erase_ssubset hv))).1)
          (fun v hv => (hRatios v hv).2.2.2.2)
          (fun v hv => (hSub (S.erase v) (Finset.erase_ssubset hv)).2.2.2.1)
          (fun v hv => (hSub (S.erase v) (Finset.erase_ssubset hv)).2.2.2.2)
          hMsmall
        exact ⟨hZ, hRatios, hPoly_S, hMS, hKS⟩
  rw [← fieldZ_univ_zero]
  exact (hInd (Finset.univ : Finset V).card Finset.univ rfl).1

end ContinuousInduction

/-! ## Discrete Lemma 5.3 and Simultaneous Induction (Lemma 6.1) -/

section DiscreteInduction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Discrete inductive invariant on an induced subgraph `S ⊆ V`. -/
def DiscInv (G : SimpleGraph V) (p : V → V → ℝ) (b : BinSpec) (q : ℂ) (S : Finset V) : Prop :=
  fieldZ G p q S 0 ≠ 0 ∧
  (∀ v, DiscEligible G b.d S v →
    let R := delRatio G p q S v
    let τ := (b.d : ℝ)⁻¹ * ∑ u ∈ S.erase v, p v u
    let r := 1 / ‖q‖
    let bStep := 1 / ((b.d : ℝ) - 1)
    let b1 := (r / bStep) * (1 + bStep) ^ b.d
    let δ := min (bStep / (1 + bStep)) (1 - b1 / (binAReal b * (1 + bStep)))
    let b0 := b1 - δ * r * ∑ j ∈ Finset.Ico 1 b.d, (1 + bStep) ^ j
    binAngle b.lower ≤ Complex.arg R ∧ Complex.arg R ≤ binAngle b.upper ∧
    binAReal b ≤ ‖R‖ ∧ ‖R‖ ≤ binU b τ ∧
    b0 + (b1 - b0) * discLambda p b.d S v ≤ ‖R‖) ∧
  (∀ U : Finset V, DiscEligibleSet G b.d S U → U.card ≤ b.endIdx →
    ∀ m < b.m, projDir (gridDir b m) (fieldQ G p q S (indField U)) ≤ Ytilde b U.card m) ∧
  (∀ U : Finset V, DiscEligibleSet G b.d S U →
    ‖fieldQ G p q S (indField U)‖ ≤ discM (binLReal b) (1 / ((b.d : ℝ) - 1)) b.endIdx U.card) ∧
  (∀ v, DiscEligible G b.d S v → ∀ U : Finset V, DiscEligibleSet G b.d (S.erase v) U →
    ‖discK G p q S v U‖ ≤
      ((1 / ((b.d : ℝ) - 1)) / (1 / ‖q‖)) * discM (binLReal b) (1 / ((b.d : ℝ) - 1)) b.endIdx U.card)

/-- Discrete Lemma 5.3 (Lower curvature bound via independent 3-way Bernoulli realization). -/
lemma lower_curv_discrete {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {b : BinSpec} (B : BinData b) (ES : EvalSlacks b B)
    (hd2 : 2 ≤ b.d) (hdn : b.d = b.n) (hdeg : HasMaxDegLe G (b.d + 1))
    {q : ℂ} (hq : q ≠ 0) {θ : ℝ}
    (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hq_norm : ‖q‖ = (b.rnum : ℝ) / (b.rden : ℝ))
    (hθ1 : binAngle b.left ≤ θ) (hθ2 : θ ≤ binAngle b.right)
    (S' : Finset V) (hInvS' : DiscInv G p b q S')
    (hInvSub : ∀ S'' : Finset V, S'' ⊂ S' → DiscInv G p b q S'')
    {r : ℕ} (hr : r < b.d - 1)
    {i k : V} (hi : DiscEligible G b.d S' i) (hk : DiscEligible G b.d (S'.erase i) k)
    {T : Finset V} (hT : DiscEligibleSet G b.d ((S'.erase i).erase k) T) (hTcard : T.card ≤ r)
    {A : V → ℝ} (hA01 : ∀ x ∈ T, 0 ≤ A x ∧ A x ≤ 1)
    (hA_supp : ∀ x ∈ (S'.erase i).erase k, x ∉ T → A x = 0) :
    ((evalGain b r : ℤ) : ℝ) / (scaleS : ℝ) ≤
      projDir (binAngle b.p) (pairCurv G p q (b.d : ℝ) S' i k A) := by
  have hd_pos : 0 < b.d := by omega
  have hdR : (0 : ℝ) < (b.d : ℝ) := by exact_mod_cast hd_pos
  have hS := scaleS_pos
  have hscale : (b.d : ℝ) / ‖q‖ = binXReal b := by
    have hne : (b.d == 0) = false := by simp [show b.d ≠ 0 by omega]
    unfold binXReal binXNum binXDen; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hq_norm]
    have hrnumR : (b.rnum : ℝ) ≠ 0 := by exact_mod_cast B.hrnum.ne'
    have hrdenR : (b.rden : ℝ) ≠ 0 := by exact_mod_cast B.hrden.ne'
    simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hrnumR, hrdenR]
  have hSi_ss : S'.erase i ⊂ S' := Finset.erase_ssubset hi.1
  have hSik_ss : (S'.erase i).erase k ⊂ S' := (Finset.erase_ssubset hk.1).trans hSi_ss
  have hInvSi := hInvSub (S'.erase i) hSi_ss
  have hInvSik := hInvSub ((S'.erase i).erase k) hSik_ss
  set R1 := delRatio G p q S' i
  set R2 := delRatio G p q (S'.erase i) k
  set τ1 := (b.d : ℝ)⁻¹ * ∑ x ∈ S'.erase i, p i x
  set τ2 := (b.d : ℝ)⁻¹ * ∑ x ∈ (S'.erase i).erase k, p k x
  obtain ⟨harg1_lo, harg1_hi, hR1_lo, hR1_U, _⟩ := hInvS'.2.1 i hi
  obtain ⟨harg2_lo, harg2_hi, hR2_lo, hR2_U, _⟩ := hInvSi.2.1 k hk
  have hR1_pos : 0 < ‖R1‖ := lt_of_lt_of_le B.haReal_pos hR1_lo
  have hR2_pos : 0 < ‖R2‖ := lt_of_lt_of_le B.haReal_pos hR2_lo
  have hR1_ne : R1 ≠ 0 := norm_pos_iff.mp hR1_pos
  have hR2_ne : R2 ≠ 0 := norm_pos_iff.mp hR2_pos
  set Mr : ℝ := -(((evalGain b r : ℤ) : ℝ) / (scaleS : ℝ))
  suffices hneg : projDir (binAngle b.p + Real.pi) (pairCurv G p q (b.d : ℝ) S' i k A) ≤ Mr by
    rw [projDir_add_pi] at hneg; dsimp [Mr] at hneg; linarith
  rw [projDir_pairCurv_eq hq hz hscale S' i k A hR1_ne hR2_ne (binAngle b.p + Real.pi)]
  set φ' := binAngle b.p + Real.pi + Complex.arg R1 + Complex.arg R2 - 2 * θ
  set S₃ := (S'.erase i).erase k
  set N₁ := (S'.erase i).filter (G.Adj i)
  set N₂ := S₃.filter (G.Adj k)
  have hN₁_card : N₁.card ≤ b.d :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset i S'))).trans hi.2
  have hN₂_card : N₂.card ≤ b.d :=
    (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset k _))).trans hk.2
  -- Expand numerator `Q_{S₃}(A ∨ N_i ∨ N_k)` by 3-way independent Bernoulli (`fieldQ_bernoulli_triple`)!
  rw [fieldQ_bernoulli_triple hp q T hT.1 A hA_supp, projDir_sum]
  -- Helper: for any `(BA, B₁, B₂)`, bound `projDir φ' (Q_{S₃}(indField (BA ∪ B₁.erase k ∪ B₂)))`
  -- by `evalSupports[r + B₁.card + B₂.card] / S`!
  have hφ1 : (((b.p + halfTurnP + 2 * (b.lower - b.right) + 0 * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ φ' := by
    dsimp [φ']; unfold binAngle at harg1_lo harg2_lo hθ2 ⊢
    have heq : ((b.p + halfTurnP + 2 * (b.lower - b.right) + 0 * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
        (b.p : ℝ) * Real.pi / (halfTurnP : ℝ) + Real.pi +
        2 * ((b.lower : ℝ) * Real.pi / (halfTurnP : ℝ)) - 2 * ((b.right : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
      push_cast; field_simp [halfTurnP_pos.ne']; ring
    rw [heq]; linarith
  have hφ2 : φ' ≤ (((b.p + halfTurnP + 2 * (b.upper - b.left) + 0 * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
    dsimp [φ']; unfold binAngle at harg1_hi harg2_hi hθ1 ⊢
    have heq : ((b.p + halfTurnP + 2 * (b.upper - b.left) + 0 * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) =
        (b.p : ℝ) * Real.pi / (halfTurnP : ℝ) + Real.pi +
        2 * ((b.upper : ℝ) * Real.pi / (halfTurnP : ℝ)) - 2 * ((b.left : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
      push_cast; field_simp [halfTurnP_pos.ne']; ring
    rw [heq]; linarith
  have hlr_g : b.p + halfTurnP + 2 * (b.lower - b.right) ≤ b.p + halfTurnP + 2 * (b.upper - b.left) := by
    have := B.hlower0; have := B.hupper0; have := B.hlr; omega
  have hknot_Q : ∀ BA ∈ T.powerset, ∀ B₁ ∈ N₁.powerset, ∀ B₂ ∈ N₂.powerset,
      projDir φ' (fieldQ G p q S₃ (indField (BA ∪ (B₁.erase k) ∪ B₂))) ≤
        (((evalSupports b).getD (r + (B₁.card + B₂.card)) 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
    intro BA hBA B₁ hB₁ B₂ hB₂
    set W := BA ∪ (B₁.erase k) ∪ B₂
    have hW_elig : DiscEligibleSet G b.d S₃ W := by
      refine ⟨?_, fun x hx => ?_⟩
      · intro x hx
        simp only [W, Finset.mem_union] at hx
        rcases hx with (hxA | hx1) | hx2
        · exact hT.1 (Finset.mem_powerset.mp hBA hxA)
        · have hxN1 := Finset.mem_powerset.mp hB₁ (Finset.mem_of_mem_erase hx1)
          exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx1, (Finset.mem_filter.mp hxN1).1⟩
        · exact (Finset.mem_filter.mp (Finset.mem_powerset.mp hB₂ hx2)).1
      · simp only [W, Finset.mem_union] at hx
        rcases hx with (hxA | hx1) | hx2
        · exact hT.2 x (Finset.mem_powerset.mp hBA hxA)
        · have hxN1 := Finset.mem_powerset.mp hB₁ (Finset.mem_of_mem_erase hx1)
          have hf := Finset.mem_filter.mp hxN1
          exact discEligible_erase (discEligible_of_adj_erase hdeg hf.1 hf.2) (Finset.ne_of_mem_erase hx1)
        · have hf := Finset.mem_filter.mp (Finset.mem_powerset.mp hB₂ hx2)
          exact discEligible_of_adj_erase hdeg hf.1 hf.2
    set idx := r + (B₁.card + B₂.card)
    have hidx_le : idx ≤ b.endIdx := by
      have hc1 : B₁.card ≤ b.d := (Finset.card_le_card (Finset.mem_powerset.mp hB₁)).trans hN₁_card
      have hc2 : B₂.card ≤ b.d := (Finset.card_le_card (Finset.mem_powerset.mp hB₂)).trans hN₂_card
      have := B.hend3n; omega
    have hW_card : W.card ≤ idx := by
      have h1 : BA.card ≤ r := (Finset.card_le_card (Finset.mem_powerset.mp hBA)).trans hTcard
      have h2 : (B₁.erase k).card ≤ B₁.card := Finset.card_erase_le
      have hu1 := Finset.card_union_le BA (B₁.erase k)
      have hu2 := Finset.card_union_le (BA ∪ B₁.erase k) B₂
      have hW_eq : W.card = (BA ∪ B₁.erase k ∪ B₂).card := rfl
      omega
    -- Express `Ytilde b W.card m ≤ (1 - lam) * row0[m]/S + lam * table[idx][m]/S` via `Ytilde_le_chord`!
    set lam : ℝ := if idx = 0 then 0 else (W.card : ℝ) / (idx : ℝ)
    have hlam0 : 0 ≤ lam := by dsimp [lam]; split_ifs <;> positivity
    have hlam1 : lam ≤ 1 := by
      dsimp [lam]; split_ifs with h0
      · exact zero_le_one
      · exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero h0)).mpr (by exact_mod_cast hW_card)
    let c2 : Fin 2 → ℝ := fun u => if u = 0 then 1 - lam else lam
    let r2 : Fin 2 → List Int := fun u => if u = 0 then b.table.getD 0 [] else b.table.getD idx []
    have hz_grid : ∀ m < b.m, projDir (gridDir b m) (fieldQ G p q S₃ (indField W)) ≤
        ∑ u ∈ (Finset.univ : Finset (Fin 2)), c2 u * (((r2 u).getD m 0 : ℝ) / (scaleS : ℝ)) := by
      intro m hm
      rw [Fin.sum_univ_two]; simp only [c2, r2, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      have hpoly := hInvSik.2.2.1 W hW_elig (hW_card.trans hidx_le) m hm
      have h0_le : Ytilde b 0 m ≤ ((b.table.getD 0 []).getD m 0 : ℝ) / (scaleS : ℝ) := Ytilde_le_table B 0 hm
      have hi_le : Ytilde b idx m ≤ ((b.table.getD idx []).getD m 0 : ℝ) / (scaleS : ℝ) := Ytilde_le_table B idx hm
      have hch : Ytilde b W.card m ≤ (1 - lam) * Ytilde b 0 m + lam * Ytilde b idx m := by
        dsimp [lam]
        by_cases h0 : idx = 0
        · simp only [h0, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
          have hW0 : W.card = 0 := by omega
          rw [hW0]
        · simp only [h0, ↓reduceIte]
          have hpos : (0 : ℝ) < (idx : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
          have hc := Ytilde_le_chord B hm (Nat.zero_le W.card) hW_card hidx_le
          simp only [Nat.sub_zero] at hc
          have h1 : (idx : ℝ) * ((1 - (W.card : ℝ) / (idx : ℝ)) * Ytilde b 0 m +
              ((W.card : ℝ) / (idx : ℝ)) * Ytilde b idx m) =
              ((idx - W.card : ℕ) : ℝ) * Ytilde b 0 m + (W.card : ℝ) * Ytilde b idx m := by
            rw [Nat.cast_sub hW_card]; field_simp [hpos.ne']
          exact le_of_mul_le_mul_left (by linarith) hpos
      exact hpoly.trans (hch.trans (add_le_add (mul_le_mul_of_nonneg_left h0_le (by linarith))
        (mul_le_mul_of_nonneg_left hi_le hlam0)))
    have hab := projDir_le_arcBound_combo B Finset.univ c2
      (fun u _ => by fin_cases u <;> simp [c2] <;> linarith)
      r2 (fun u _ => by fin_cases u <;> simp [r2] <;> exact B.hrow_len _ (by omega))
      (b.p + halfTurnP + 2 * (b.lower - b.right)) (b.p + halfTurnP + 2 * (b.upper - b.left)) 0
      hlr_g hz_grid φ' hφ1 hφ2
    rw [Fin.sum_univ_two] at hab
    simp only [c2, r2, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at hab
    have hsup_get : (evalSupports b).getD idx 0 = max (evalG0 b) (arcBound (binGArc b) (b.table.getD idx []) 0) := by
      unfold evalSupports
      rw [map_getD_eq (fun row => maxInt (evalG0 b) (arcBound (binGArc b) row 0)) b.table [] 0
        (by rw [B.htable_len]; omega), maxInt_eq]
    have hs1 : ((arcBound (binGArc b) (b.table.getD 0 []) 0 : ℤ) : ℝ) / (scaleS : ℝ) ≤
        (((evalSupports b).getD idx 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by rw [hsup_get]; exact_mod_cast le_max_left _ _) hS.le
    have hs2 : ((arcBound (binGArc b) (b.table.getD idx []) 0 : ℤ) : ℝ) / (scaleS : ℝ) ≤
        (((evalSupports b).getD idx 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
      div_le_div_of_nonneg_right (by rw [hsup_get]; exact_mod_cast le_max_right _ _) hS.le
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hs1 (by linarith : 0 ≤ 1 - lam))
      (mul_le_mul_of_nonneg_left hs2 hlam0)
    change projDir φ' (fieldQ G p q S₃ (indField W)) ≤
      (1 - lam) * (((arcBound (binGArc b) (b.table.getD 0 []) 0 : ℤ) : ℝ) / (scaleS : ℝ)) +
      lam * (((arcBound (binGArc b) (b.table.getD idx []) 0 : ℤ) : ℝ) / (scaleS : ℝ)) at hab
    exact hab.trans (by linarith)
  -- Pull out real Bernoulli weights from `projDir` and apply `hknot_Q`!
  have hwtA_nn : ∀ BA ∈ T.powerset, 0 ≤ ∏ x ∈ T, if x ∈ BA then A x else 1 - A x :=
    fun _ _ => bernoulli_weights_nonneg hA01
  have hwt1_nn : ∀ B₁ ∈ N₁.powerset, 0 ≤ ∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x :=
    fun _ _ => bernoulli_weights_nonneg (fun x _ => ⟨hp.nonneg i x, hp.le_one i x⟩)
  have hwt2_nn : ∀ B₂ ∈ N₂.powerset, 0 ≤ ∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x :=
    fun _ _ => bernoulli_weights_nonneg (fun x _ => ⟨hp.nonneg k x, hp.le_one k x⟩)
  have hQ_exp : ∑ BA ∈ T.powerset, projDir φ' (∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
        (((∏ x ∈ T, if x ∈ BA then A x else 1 - A x) *
          (∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
          (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x) : ℝ) : ℂ) *
        fieldQ G p q S₃ (indField (BA ∪ (B₁.erase k) ∪ B₂))) ≤
      ∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
        ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
         (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
        (((evalSupports b).getD (r + (B₁.card + B₂.card)) 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
    have hstep1 : ∀ BA ∈ T.powerset,
        projDir φ' (∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
          (((∏ x ∈ T, if x ∈ BA then A x else 1 - A x) *
            (∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
            (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x) : ℝ) : ℂ) *
          fieldQ G p q S₃ (indField (BA ∪ (B₁.erase k) ∪ B₂))) ≤
        (∏ x ∈ T, if x ∈ BA then A x else 1 - A x) *
          ∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
            ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
             (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
            (((evalSupports b).getD (r + (B₁.card + B₂.card)) 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
      intro BA hBA
      rw [projDir_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun B₁ hB₁ => ?_
      rw [projDir_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun B₂ hB₂ => ?_
      rw [projDir_ofReal_mul]
      have hnn := mul_nonneg (mul_nonneg (hwtA_nn BA hBA) (hwt1_nn B₁ hB₁)) (hwt2_nn B₂ hB₂)
      have h1 := mul_le_mul_of_nonneg_left (hknot_Q BA hBA B₁ hB₁ B₂ hB₂) hnn
      exact h1.trans (le_of_eq (by ring))
    calc _ ≤ ∑ BA ∈ T.powerset, (∏ x ∈ T, if x ∈ BA then A x else 1 - A x) *
            ∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
              ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
               (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
              (((evalSupports b).getD (r + (B₁.card + B₂.card)) 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
          Finset.sum_le_sum hstep1
      _ = _ := by rw [← Finset.sum_mul, bernoulli_weights_sum T A, one_mul]
  have hfac_nn : 0 ≤ (binXReal b) ^ 2 / (‖R1‖ * ‖R2‖) := by positivity
  have hR12_pos : 0 < ‖R1‖ * ‖R2‖ := mul_pos hR1_pos hR2_pos
  have hR12_lo : (binAReal b) ^ 2 ≤ ‖R1‖ * ‖R2‖ := by
    rw [sq]; exact mul_le_mul hR1_lo hR2_lo B.haReal_pos.le hR1_pos.le
  refine (mul_le_mul_of_nonneg_left hQ_exp hfac_nn).trans ?_
  -- Split on `0 ≤ Mr` vs `Mr < 0`!
  by_cases hMr : 0 ≤ Mr
  · rw [Finset.mul_sum]
    calc ∑ B₁ ∈ N₁.powerset, ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) *
          ∑ B₂ ∈ N₂.powerset, ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
            (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
            (((evalSupports b).getD (r + (B₁.card + B₂.card)) 0 : ℤ) : ℝ) / (scaleS : ℝ)
        ≤ ∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
            ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
             (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) * Mr := by
          refine Finset.sum_le_sum fun B₁ hB₁ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun B₂ hB₂ => ?_
          have hm_le : B₁.card + B₂.card ≤ 2 * b.n := by
            have h1 := (Finset.card_le_card (Finset.mem_powerset.mp hB₁)).trans hN₁_card
            have h2 := (Finset.card_le_card (Finset.mem_powerset.mp hB₂)).trans hN₂_card
            omega
          have hg := (evalGain_bound B ES (by omega : r ≤ b.n) hm_le).2
          set w := (evalSupports b).getD (r + (B₁.card + B₂.card)) 0
          have hterm : ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((w : ℝ) / (scaleS : ℝ)) ≤ Mr := by
            by_cases hw : w ≥ 0
            · simp only [hw, ↓reduceIte] at hg
              have hnn : 0 ≤ (binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ)) :=
                mul_nonneg (sq_nonneg _) (div_nonneg (by exact_mod_cast hw) hS.le)
              calc ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((w : ℝ) / (scaleS : ℝ))
                  = ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) / (‖R1‖ * ‖R2‖) := by ring
                _ ≤ ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) / (binAReal b) ^ 2 :=
                    div_le_div_of_nonneg_left hnn (sq_pos_of_pos B.haReal_pos) hR12_lo
                _ ≤ Mr := hg
            · exact (mul_nonpos_of_nonneg_of_nonpos hfac_nn
                (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hw))) hS.le)).trans hMr
          have hmul_t := mul_le_mul_of_nonneg_left hterm (mul_nonneg (hwt1_nn B₁ hB₁) (hwt2_nn B₂ hB₂))
          linarith [show ((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) *
              (((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
                (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) * (w : ℝ) / (scaleS : ℝ)) =
              ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
               (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
              (((binXReal b) ^ 2 / (‖R1‖ * ‖R2‖)) * ((w : ℝ) / (scaleS : ℝ))) by ring]
      _ = Mr := by
          have h1 : ∀ B₁ ∈ N₁.powerset,
              ∑ B₂ ∈ N₂.powerset, ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
                (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) * Mr =
              (∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) * Mr := by
            intro B₁ _
            have hre : ∑ B₂ ∈ N₂.powerset, ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
                  (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) * Mr =
                (∑ B₂ ∈ N₂.powerset, (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
                ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) * Mr) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun B₂ _ => by ring
            rw [hre, bernoulli_weights_sum N₂ (p k), one_mul]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, bernoulli_weights_sum N₁ (p i), one_mul]
  · -- Case `Mr < 0`: AM-GM + independence of `B₁` and `B₂`!
    have hMr_neg : Mr < 0 := not_le.mp hMr
    -- Bound inner double sum times `(binXReal b)^2` by `Mr * binU b τ1 * binU b τ2`!
    rw [div_mul_eq_mul_div, div_le_iff₀ hR12_pos]
    have hU_exp : ∀ (X : Finset V) (f : V → ℝ),
        ∑ W ∈ X.powerset, (∏ x ∈ X, if x ∈ W then f x else 1 - f x) * binU b ((W.card : ℝ) / (b.d : ℝ)) =
        binU b ((b.d : ℝ)⁻¹ * ∑ x ∈ X, f x) := by
      intro X f
      unfold binU
      set c := (listMax (b.table.getD b.n []) : ℝ) / (scaleS : ℝ)
      have hre : ∑ W ∈ X.powerset, (∏ x ∈ X, if x ∈ W then f x else 1 - f x) *
            (binSecantReal b * (1 - (W.card : ℝ) / (b.d : ℝ) + (W.card : ℝ) / (b.d : ℝ) * c)) =
          binSecantReal b * (∑ W ∈ X.powerset, (∏ x ∈ X, if x ∈ W then f x else 1 - f x)) +
          binSecantReal b * (c - 1) * (b.d : ℝ)⁻¹ *
            ∑ W ∈ X.powerset, (∏ x ∈ X, if x ∈ W then f x else 1 - f x) * (W.card : ℝ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun W _ => by ring
      rw [hre, bernoulli_weights_sum X f, bernoulli_card_expectation X f]; ring
    have hsum1 : ∑ x ∈ N₁, p i x = ∑ x ∈ S'.erase i, p i x := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hxN
      have hnot : ¬ G.Adj i x := fun h => hxN (Finset.mem_filter.mpr ⟨hx, h⟩)
      exact hp.zero_of_not_adj i x hnot
    have hsum2 : ∑ x ∈ N₂, p k x = ∑ x ∈ S₃, p k x := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x hx hxN
      have hnot : ¬ G.Adj k x := fun h => hxN (Finset.mem_filter.mpr ⟨hx, h⟩)
      exact hp.zero_of_not_adj k x hnot
    have hprod_U : ∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
          ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
           (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
          (binU b ((B₁.card : ℝ) / (b.d : ℝ)) * binU b ((B₂.card : ℝ) / (b.d : ℝ))) =
        binU b τ1 * binU b τ2 := by
      have hfac : ∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
            ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
             (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
            (binU b ((B₁.card : ℝ) / (b.d : ℝ)) * binU b ((B₂.card : ℝ) / (b.d : ℝ))) =
          (∑ B₁ ∈ N₁.powerset, (∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) * binU b ((B₁.card : ℝ) / (b.d : ℝ))) *
          (∑ B₂ ∈ N₂.powerset, (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x) * binU b ((B₂.card : ℝ) / (b.d : ℝ))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun B₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B₂ _ => by ring
      rw [hfac, hU_exp N₁ (p i), hU_exp N₂ (p k), hsum1, hsum2]
    have hterm_neg : ∀ B₁ ∈ N₁.powerset, ∀ B₂ ∈ N₂.powerset,
        (binXReal b) ^ 2 * (((evalSupports b).getD (r + (B₁.card + B₂.card)) 0 : ℤ) : ℝ) / (scaleS : ℝ) ≤
        Mr * (binU b ((B₁.card : ℝ) / (b.d : ℝ)) * binU b ((B₂.card : ℝ) / (b.d : ℝ))) := by
      intro B₁ hB₁ B₂ hB₂
      have hc1 : B₁.card ≤ b.d := (Finset.card_le_card (Finset.mem_powerset.mp hB₁)).trans hN₁_card
      have hc2 : B₂.card ≤ b.d := (Finset.card_le_card (Finset.mem_powerset.mp hB₂)).trans hN₂_card
      have hm_le : B₁.card + B₂.card ≤ 2 * b.n := by omega
      have ⟨hu_pos, hg⟩ := evalGain_bound B ES (by omega : r ≤ b.n) hm_le
      set w := (evalSupports b).getD (r + (B₁.card + B₂.card)) 0
      set u := (evalMaxR b).getD (B₁.card + B₂.card) 0
      have hw_neg : ¬ w ≥ 0 := by
        intro hw_nn
        simp only [hw_nn, ↓reduceIte] at hg
        have hnn : 0 ≤ ((binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))) / (((b.a : ℝ) / (scaleS : ℝ)) ^ 2) := by
          have : (0 : ℝ) ≤ (w : ℝ) / (scaleS : ℝ) := div_nonneg (by exact_mod_cast hw_nn) hS.le
          positivity
        linarith
      simp only [hw_neg, ↓reduceIte] at hg
      have hu_sq_pos : 0 < ((u : ℝ) / (scaleS : ℝ)) ^ 2 := sq_pos_of_pos (div_pos (by exact_mod_cast hu_pos) hS)
      have hb1 : (binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ)) ≤ Mr * (((u : ℝ) / (scaleS : ℝ)) ^ 2) :=
        (div_le_iff₀ hu_sq_pos).mp hg
      have hUm_pos : 0 < binU b (((B₁.card + B₂.card : ℕ) : ℝ) / (2 * (b.n : ℝ))) := by
        have hnR : (0 : ℝ) < (b.n : ℝ) := Nat.cast_pos.mpr B.hn_pos
        have hmR : (((B₁.card + B₂.card : ℕ) : ℝ)) ≤ 2 * (b.n : ℝ) := by
          have h1 : (((B₁.card + B₂.card : ℕ) : ℝ)) ≤ ((2 * b.n : ℕ) : ℝ) := Nat.cast_le.mpr hm_le
          simpa using h1
        exact binU_pos B ES (by positivity) ((div_le_one (by linarith)).mpr hmR)
      have hUm_le : binU b (((B₁.card + B₂.card : ℕ) : ℝ) / (2 * (b.n : ℝ))) ≤ (u : ℝ) / (scaleS : ℝ) :=
        binU_le_evalMaxR B hm_le
      have hUm_mid : binU b (((B₁.card + B₂.card : ℕ) : ℝ) / (2 * (b.n : ℝ))) =
          (binU b ((B₁.card : ℝ) / (b.d : ℝ)) + binU b ((B₂.card : ℝ) / (b.d : ℝ))) / 2 := by
        unfold binU; rw [← hdn]; push_cast; field_simp [hdR.ne']; ring
      have hamgm : binU b ((B₁.card : ℝ) / (b.d : ℝ)) * binU b ((B₂.card : ℝ) / (b.d : ℝ)) ≤
          ((u : ℝ) / (scaleS : ℝ)) ^ 2 := by
        calc binU b ((B₁.card : ℝ) / (b.d : ℝ)) * binU b ((B₂.card : ℝ) / (b.d : ℝ))
            ≤ ((binU b ((B₁.card : ℝ) / (b.d : ℝ)) + binU b ((B₂.card : ℝ) / (b.d : ℝ))) / 2) ^ 2 := by
              nlinarith [sq_nonneg (binU b ((B₁.card : ℝ) / (b.d : ℝ)) - binU b ((B₂.card : ℝ) / (b.d : ℝ)))]
          _ = (binU b (((B₁.card + B₂.card : ℕ) : ℝ) / (2 * (b.n : ℝ)))) ^ 2 := by rw [hUm_mid]
          _ ≤ ((u : ℝ) / (scaleS : ℝ)) ^ 2 := pow_le_pow_left₀ hUm_pos.le hUm_le 2
      rw [mul_div_assoc]
      calc (binXReal b) ^ 2 * ((w : ℝ) / (scaleS : ℝ))
          ≤ Mr * (((u : ℝ) / (scaleS : ℝ)) ^ 2) := hb1
        _ ≤ Mr * (binU b ((B₁.card : ℝ) / (b.d : ℝ)) * binU b ((B₂.card : ℝ) / (b.d : ℝ))) :=
            mul_le_mul_of_nonpos_left hamgm hMr_neg.le
    have hR12_U : ‖R1‖ * ‖R2‖ ≤ binU b τ1 * binU b τ2 := by
      have hU1_pos : 0 < binU b τ1 := binU_pos B ES
        (mul_nonneg (inv_nonneg.mpr hdR.le) (Finset.sum_nonneg fun x _ => hp.nonneg i x))
        (by dsimp [τ1]; rw [inv_mul_le_iff₀ hdR, mul_one]
            calc ∑ x ∈ S'.erase i, p i x = ∑ x ∈ N₁, p i x := hsum1.symm
              _ ≤ ∑ _x ∈ N₁, (1 : ℝ) := Finset.sum_le_sum fun x _ => hp.le_one i x
              _ = (N₁.card : ℝ) := by simp
              _ ≤ (b.d : ℝ) := by exact_mod_cast hN₁_card)
      exact mul_le_mul hR1_U hR2_U hR2_pos.le hU1_pos.le
    calc (binXReal b) ^ 2 * ∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
            ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
             (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
            (((evalSupports b).getD (r + (B₁.card + B₂.card)) 0 : ℤ) : ℝ) / (scaleS : ℝ)
        ≤ Mr * ∑ B₁ ∈ N₁.powerset, ∑ B₂ ∈ N₂.powerset,
            ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
             (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
            (binU b ((B₁.card : ℝ) / (b.d : ℝ)) * binU b ((B₂.card : ℝ) / (b.d : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun B₁ hB₁ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun B₂ hB₂ => ?_
          have h1 := mul_le_mul_of_nonneg_left (hterm_neg B₁ hB₁ B₂ hB₂) (mul_nonneg (hwt1_nn B₁ hB₁) (hwt2_nn B₂ hB₂))
          linarith [show (binXReal b) ^ 2 *
              (((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
                (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
               (((evalSupports b).getD (r + (B₁.card + B₂.card)) 0 : ℤ) : ℝ) / (scaleS : ℝ)) =
              ((∏ x ∈ N₁, if x ∈ B₁ then p i x else 1 - p i x) *
               (∏ x ∈ N₂, if x ∈ B₂ then p k x else 1 - p k x)) *
              ((binXReal b) ^ 2 * (((evalSupports b).getD (r + (B₁.card + B₂.card)) 0 : ℤ) : ℝ) / (scaleS : ℝ)) by ring]
      _ = Mr * (binU b τ1 * binU b τ2) := by rw [hprod_U]
      _ ≤ Mr * (‖R1‖ * ‖R2‖) := mul_le_mul_of_nonpos_left hR12_U hMr_neg.le

omit [DecidableEq V] in
/-- **Lemma 6.1 (Discrete simultaneous induction)**:
    For any certified discrete bin `b` (`checkBin b = true`, `2 ≤ b.d`, `b.d = b.n`), if `G` has
    maximum degree `≤ b.d + 1`, `q ≠ 0`, `‖q‖ = b.rnum / b.rden`, and `‖q‖ / q = exp(I * θ)` with
    `θ ∈ [binAngle b.left, binAngle b.right]`, then `pottsZ G p q ≠ 0`. -/
theorem bin_zero_free_discrete {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : IsAFWeight G p) {b : BinSpec} (hcheck : checkBin b = true)
    (hd2 : 2 ≤ b.d) (hdn : b.d = b.n) (hdeg : HasMaxDegLe G (b.d + 1))
    {q : ℂ} (hq : q ≠ 0) {θ : ℝ}
    (hz : ((‖q‖ : ℂ) / q) = Complex.exp (Complex.I * (θ : ℂ)))
    (hq_norm : ‖q‖ = (b.rnum : ℝ) / (b.rden : ℝ))
    (hθ1 : binAngle b.left ≤ θ) (hθ2 : θ ≤ binAngle b.right) :
    pottsZ G p q ≠ 0 := by
  let B := unpack_checkBin hcheck
  have ES := unpack_evalSlacks B
  have hS := scaleS_pos
  have hd_pos : 0 < b.d := by omega
  have hdR : (0 : ℝ) < (b.d : ℝ) := by exact_mod_cast hd_pos
  have htri_f : b.triangle = false := by
    rcases B.hd_mode with h0 | ⟨_, _, ht⟩
    · omega
    · exact ht
  have hscale : (b.d : ℝ) / ‖q‖ = binXReal b := by
    have hne : (b.d == 0) = false := by simp [show b.d ≠ 0 by omega]
    unfold binXReal binXNum binXDen; rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hq_norm]
    have hrnumR : (b.rnum : ℝ) ≠ 0 := by exact_mod_cast B.hrnum.ne'
    have hrdenR : (b.rden : ℝ) ≠ 0 := by exact_mod_cast B.hrden.ne'
    simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]; field_simp [hrnumR, hrdenR]
  have hInd : ∀ k : ℕ, ∀ S : Finset V, S.card = k → DiscInv G p b q S := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hScard
      have hSub : ∀ S' : Finset V, S' ⊂ S → DiscInv G p b q S' := fun S' hS' =>
        ih S'.card (hScard ▸ Finset.card_lt_card hS') S' rfl
      by_cases hSe : S = ∅
      · subst hSe
        refine ⟨by rw [fieldZ_empty]; exact one_ne_zero,
          fun v hv => absurd hv.1 (Finset.notMem_empty v),
          fun U hU _ m hm => ?_, fun U hU => ?_,
          fun v hv => absurd hv.1 (Finset.notMem_empty v)⟩
        · have hUe : U = ∅ := Finset.subset_empty.mp hU.1
          subst hUe
          have hQ1 : fieldQ G p q ∅ (indField ∅) = 1 := by simp [fieldQ, fieldZ_empty]
          rw [hQ1, projDir_one, Finset.card_empty, Ytilde_zero B hm]
        · have hUe : U = ∅ := Finset.subset_empty.mp hU.1
          subst hUe
          have hQ1 : fieldQ G p q ∅ (indField ∅) = 1 := by simp [fieldQ, fieldZ_empty]
          rw [hQ1, norm_one, Finset.card_empty, discM_eq_L_of_le (Nat.zero_le _)]
          exact B.hLReal_ge_one
      · -- Nonempty `S`:
        -- (1) Unrestricted `root` test via Bernoulli expansion over `nbrs` (`card ≤ d + 1`)!
        obtain ⟨v0, hv0⟩ := Finset.ne_empty_iff_nonempty.mp hSe
        have hInv_v0 := hSub (S.erase v0) (Finset.erase_ssubset hv0)
        have hZ : fieldZ G p q S 0 ≠ 0 := by
          set N0 := (S.erase v0).filter (G.Adj v0)
          have hN0_sub : N0 ⊆ S.erase v0 := Finset.filter_subset _ _
          have hN0_card : N0.card ≤ b.d + 1 :=
            (Finset.card_le_card (fun x hx => (G.mem_neighborFinset v0 x).mpr (Finset.mem_filter.mp hx).2)).trans (hdeg v0)
          have hN0_elig : DiscEligibleSet G b.d (S.erase v0) N0 :=
            ⟨hN0_sub, fun x hx => discEligible_of_adj_erase hdeg (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
          have hbern : fieldQ G p q (S.erase v0) (nbhdField p v0) =
              ∑ W ∈ N0.powerset, ((∏ x ∈ N0, if x ∈ W then p v0 x else 1 - p v0 x : ℝ) : ℂ) *
                fieldQ G p q (S.erase v0) (indField W) := by
            rw [fieldQ_bernoulli_subset hp q (S.erase v0) N0 hN0_sub (nbhdField p v0)]
            refine Finset.sum_congr rfl fun W hW => ?_
            congr 1; unfold fieldQ
            refine congrArg (· / fieldZ G p q (S.erase v0) 0) ?_
            apply fieldZ_depends_on_S; intro x hx
            have hWN := Finset.mem_powerset.mp hW
            by_cases hxN : x ∈ N0
            · simp [indField, hxN]
            · have hxW : x ∉ W := fun h => hxN (hWN h)
              have hnot : ¬ G.Adj v0 x := fun h => hxN (Finset.mem_filter.mpr ⟨hx, h⟩)
              simp [indField, hxN, hxW, nbhdField, hp.zero_of_not_adj v0 x hnot]
          have hroot_negR : (((b.table.getD (b.n + 1) []).getD (b.m / 2) 0 : ℤ) : ℝ) / (scaleS : ℝ) < 0 := by
            have hr := ES.hroot_neg; simp only [hd_pos, ↓reduceIte] at hr
            exact div_neg_of_neg_of_pos (by exact_mod_cast hr) hS
          have hm2 : b.m / 2 < b.m := by have := B.hm_pos; omega
          have hW_lt0 : ∀ W ∈ N0.powerset,
              projDir (gridDir b ((b.m / 2 : ℕ) : ℤ)) (fieldQ G p q (S.erase v0) (indField W)) < 0 := by
            intro W hW
            have hWN := Finset.mem_powerset.mp hW
            have hW_elig : DiscEligibleSet G b.d (S.erase v0) W :=
              ⟨hWN.trans hN0_elig.1, fun x hx => hN0_elig.2 x (hWN hx)⟩
            have hWc : W.card ≤ b.n + 1 := by have := (Finset.card_le_card hWN).trans hN0_card; omega
            have hpoly := hInv_v0.2.2.1 W hW_elig (by have := B.hend3n; omega) (b.m / 2) hm2
            have hch := Ytilde_le_chord B hm2 (Nat.zero_le W.card) hWc (by have := B.hend3n; omega)
            simp only [Nat.sub_zero] at hch
            rw [Ytilde_zero B hm2, B.hgrid_half, Real.cos_pi] at hch
            have hyt := Ytilde_le_table B (b.n + 1) hm2
            have hn1_pos : (0 : ℝ) < ((b.n + 1 : ℕ) : ℝ) := by positivity
            have hneg_rhs : ((b.n + 1 - W.card : ℕ) : ℝ) * (-1) + (W.card : ℝ) * Ytilde b (b.n + 1) (b.m / 2) < 0 := by
              have hlt1 : Ytilde b (b.n + 1) (b.m / 2) < 0 := lt_of_le_of_lt hyt hroot_negR
              by_cases hW0 : W.card = 0
              · rw [hW0]; simp; linarith
              · have hWp : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hW0
                nlinarith [Nat.cast_nonneg (α := ℝ) (b.n + 1 - W.card)]
            have hlt_yt : Ytilde b W.card (b.m / 2) < 0 := by
              nlinarith
            exact lt_of_le_of_lt hpoly hlt_yt
          have hproj_neg : projDir (gridDir b ((b.m / 2 : ℕ) : ℤ))
              (fieldQ G p q (S.erase v0) (nbhdField p v0)) < 0 := by
            rw [hbern, projDir_sum]
            have hsum_w := bernoulli_weights_sum N0 (p v0)
            have hwt_nn : ∀ W ∈ N0.powerset, 0 ≤ ∏ x ∈ N0, if x ∈ W then p v0 x else 1 - p v0 x :=
              fun _ _ => bernoulli_weights_nonneg (fun x _ => ⟨hp.nonneg v0 x, hp.le_one v0 x⟩)
            -- Pick `M = max_{W ∈ N0.powerset} projDir ... < 0`!
            have hne : N0.powerset.Nonempty := ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
            obtain ⟨Wmax, hWmax, hmax⟩ := Finset.exists_max_image N0.powerset
              (fun W => projDir (gridDir b ((b.m / 2 : ℕ) : ℤ)) (fieldQ G p q (S.erase v0) (indField W))) hne
            calc ∑ W ∈ N0.powerset, projDir (gridDir b ((b.m / 2 : ℕ) : ℤ))
                  (((∏ x ∈ N0, if x ∈ W then p v0 x else 1 - p v0 x : ℝ) : ℂ) * fieldQ G p q (S.erase v0) (indField W))
                = ∑ W ∈ N0.powerset, (∏ x ∈ N0, if x ∈ W then p v0 x else 1 - p v0 x) *
                    projDir (gridDir b ((b.m / 2 : ℕ) : ℤ)) (fieldQ G p q (S.erase v0) (indField W)) :=
                  Finset.sum_congr rfl fun W _ => projDir_ofReal_mul _ _ _
              _ ≤ ∑ W ∈ N0.powerset, (∏ x ∈ N0, if x ∈ W then p v0 x else 1 - p v0 x) *
                    projDir (gridDir b ((b.m / 2 : ℕ) : ℤ)) (fieldQ G p q (S.erase v0) (indField Wmax)) :=
                  Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left (hmax W hW) (hwt_nn W hW)
              _ = projDir (gridDir b ((b.m / 2 : ℕ) : ℤ)) (fieldQ G p q (S.erase v0) (indField Wmax)) := by
                  rw [← Finset.sum_mul, hsum_w, one_mul]
              _ < 0 := hW_lt0 Wmax hWmax
          rw [B.hgrid_half, projDir_pi] at hproj_neg
          have hQne : fieldQ G p q (S.erase v0) (nbhdField p v0) ≠ 0 := fun h => by
            rw [h, Complex.zero_re] at hproj_neg; linarith
          rw [← delRatio_eq_fieldQ_nbhd hp hq hv0] at hQne
          rw [fieldZ_eq_mul_delRatio hq hInv_v0.1]
          exact mul_ne_zero (mul_ne_zero hq hQne) hInv_v0.1
        -- (2) Ratio invariants on `S`!
        have hRatios : ∀ v, DiscEligible G b.d S v →
            let R := delRatio G p q S v
            let τ := (b.d : ℝ)⁻¹ * ∑ u ∈ S.erase v, p v u
            let r := 1 / ‖q‖
            let bStep := 1 / ((b.d : ℝ) - 1)
            let b1 := (r / bStep) * (1 + bStep) ^ b.d
            let δ := min (bStep / (1 + bStep)) (1 - b1 / (binAReal b * (1 + bStep)))
            let b0 := b1 - δ * r * ∑ j ∈ Finset.Ico 1 b.d, (1 + bStep) ^ j
            binAngle b.lower ≤ Complex.arg R ∧ Complex.arg R ≤ binAngle b.upper ∧
            binAReal b ≤ ‖R‖ ∧ ‖R‖ ≤ binU b τ ∧
            b0 + (b1 - b0) * discLambda p b.d S v ≤ ‖R‖ := by
          intro v hv R τ r bStep b1 δ b0
          have hInv_v := hSub (S.erase v) (Finset.erase_ssubset hv.1)
          set Nv := (S.erase v).filter (G.Adj v)
          have hNv_sub : Nv ⊆ S.erase v := Finset.filter_subset _ _
          have hNv_card : Nv.card ≤ b.d :=
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))).trans hv.2
          have hNv_elig : DiscEligibleSet G b.d (S.erase v) Nv :=
            ⟨hNv_sub, fun x hx => discEligible_of_adj_erase hdeg (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2⟩
          have hsum_Nv : ∑ x ∈ Nv, p v x = ∑ x ∈ S.erase v, p v x := by
            rw [← Finset.sum_subset hNv_sub]
            intro x hx hxN
            exact hp.zero_of_not_adj v x (fun h => hxN (Finset.mem_filter.mpr ⟨hx, h⟩))
          have hτ0 : 0 ≤ τ := mul_nonneg (inv_nonneg.mpr hdR.le) (Finset.sum_nonneg fun x _ => hp.nonneg v x)
          have hτ1 : τ ≤ 1 := by
            dsimp [τ]; rw [inv_mul_le_iff₀ hdR, mul_one, ← hsum_Nv]
            calc ∑ x ∈ Nv, p v x ≤ ∑ _x ∈ Nv, (1 : ℝ) := Finset.sum_le_sum fun x _ => hp.le_one v x
              _ = (Nv.card : ℝ) := by simp
              _ ≤ (b.d : ℝ) := by exact_mod_cast hNv_card
          have hbern : R = ∑ W ∈ Nv.powerset, ((∏ x ∈ Nv, if x ∈ W then p v x else 1 - p v x : ℝ) : ℂ) *
              fieldQ G p q (S.erase v) (indField W) := by
            dsimp [R]
            rw [delRatio_eq_fieldQ_nbhd hp hq hv.1,
              fieldQ_bernoulli_subset hp q (S.erase v) Nv hNv_sub (nbhdField p v)]
            refine Finset.sum_congr rfl fun W hW => ?_
            congr 1; unfold fieldQ
            refine congrArg (· / fieldZ G p q (S.erase v) 0) ?_
            apply fieldZ_depends_on_S; intro x hx
            have hWN := Finset.mem_powerset.mp hW
            by_cases hxN : x ∈ Nv
            · simp [indField, hxN]
            · have hxW : x ∉ W := fun h => hxN (hWN h)
              simp [indField, hxN, hxW, nbhdField, hp.zero_of_not_adj v x (fun h => hxN (Finset.mem_filter.mpr ⟨hx, h⟩))]
          -- Exact-intercept chord at knot `n = d` (`t = 1`) for `R` by averaging over `W ∈ Nv.powerset`!
          have hchord_R : ∀ m < b.m,
              projDir (gridDir b m) R ≤ (1 - τ) * Real.cos (gridDir b m) +
                τ * (((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
            intro m hm
            rw [hbern, projDir_sum]
            have hwt_nn : ∀ W ∈ Nv.powerset, 0 ≤ ∏ x ∈ Nv, if x ∈ W then p v x else 1 - p v x :=
              fun _ _ => bernoulli_weights_nonneg (fun x _ => ⟨hp.nonneg v x, hp.le_one v x⟩)
            have hW_ch : ∀ W ∈ Nv.powerset,
                projDir (gridDir b m) (fieldQ G p q (S.erase v) (indField W)) ≤
                  (1 - (W.card : ℝ) / (b.d : ℝ)) * Real.cos (gridDir b m) +
                  ((W.card : ℝ) / (b.d : ℝ)) * ((((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
              intro W hW
              have hWN := Finset.mem_powerset.mp hW
              have hW_elig : DiscEligibleSet G b.d (S.erase v) W :=
                ⟨hWN.trans hNv_elig.1, fun x hx => hNv_elig.2 x (hWN hx)⟩
              have hWc : W.card ≤ b.n := by have := (Finset.card_le_card hWN).trans hNv_card; omega
              have hpoly := hInv_v.2.2.1 W hW_elig (by have := B.hend3n; omega) m hm
              have hc := Ytilde_le_chord B hm (Nat.zero_le W.card) hWc (by have := B.hend3n; omega)
              simp only [Nat.sub_zero] at hc
              rw [Ytilde_zero B hm] at hc
              have hyt := Ytilde_le_table B b.n hm
              have h1 : (b.d : ℝ) * ((1 - (W.card : ℝ) / (b.d : ℝ)) * Real.cos (gridDir b m) +
                  ((W.card : ℝ) / (b.d : ℝ)) * Ytilde b b.n m) =
                  ((b.n - W.card : ℕ) : ℝ) * Real.cos (gridDir b m) + (W.card : ℝ) * Ytilde b b.n m := by
                rw [Nat.cast_sub hWc, ← hdn]; field_simp [hdR.ne']
              have hch : Ytilde b W.card m ≤
                  (1 - (W.card : ℝ) / (b.d : ℝ)) * Real.cos (gridDir b m) +
                  ((W.card : ℝ) / (b.d : ℝ)) * Ytilde b b.n m := by
                have hd_eq : (b.d : ℝ) = (b.n : ℝ) := congrArg Nat.cast hdn
                rw [← hd_eq] at hc
                exact le_of_mul_le_mul_left (by linarith) hdR
              exact hpoly.trans (hch.trans (add_le_add (le_refl _)
                (mul_le_mul_of_nonneg_left hyt (div_nonneg (Nat.cast_nonneg _) hdR.le))))
            calc ∑ W ∈ Nv.powerset, projDir (gridDir b m)
                  (((∏ x ∈ Nv, if x ∈ W then p v x else 1 - p v x : ℝ) : ℂ) * fieldQ G p q (S.erase v) (indField W))
                = ∑ W ∈ Nv.powerset, (∏ x ∈ Nv, if x ∈ W then p v x else 1 - p v x) *
                    projDir (gridDir b m) (fieldQ G p q (S.erase v) (indField W)) :=
                  Finset.sum_congr rfl fun W _ => projDir_ofReal_mul _ _ _
              _ ≤ ∑ W ∈ Nv.powerset, (∏ x ∈ Nv, if x ∈ W then p v x else 1 - p v x) *
                    ((1 - (W.card : ℝ) / (b.d : ℝ)) * Real.cos (gridDir b m) +
                     ((W.card : ℝ) / (b.d : ℝ)) * ((((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ))) :=
                  Finset.sum_le_sum fun W hW => mul_le_mul_of_nonneg_left (hW_ch W hW) (hwt_nn W hW)
              _ = (1 - τ) * Real.cos (gridDir b m) + τ * (((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
                  have hre : ∑ W ∈ Nv.powerset, (∏ x ∈ Nv, if x ∈ W then p v x else 1 - p v x) *
                        ((1 - (W.card : ℝ) / (b.d : ℝ)) * Real.cos (gridDir b m) +
                         ((W.card : ℝ) / (b.d : ℝ)) * ((((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ))) =
                      Real.cos (gridDir b m) * (∑ W ∈ Nv.powerset, (∏ x ∈ Nv, if x ∈ W then p v x else 1 - p v x)) +
                      ((((b.table.getD b.n []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) - Real.cos (gridDir b m)) *
                        (b.d : ℝ)⁻¹ * (∑ W ∈ Nv.powerset, (∏ x ∈ Nv, if x ∈ W then p v x else 1 - p v x) * (W.card : ℝ)) := by
                    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun W _ => by ring
                  rw [hre, bernoulli_weights_sum Nv (p v), bernoulli_card_expectation Nv (p v), hsum_Nv]
                  dsimp [τ]; ring
          -- (2a)-(2c) `pos`, `low`, `high`, `U(τ)` (identical to continuous!)
          have hRe_pos : 0 < R.re := by
            have hc := hchord_R (b.m / 2) (by have := B.hm_pos; omega)
            rw [B.hgrid_half, projDir_pi, Real.cos_pi, mul_div_assoc] at hc
            have hneg : (((b.table.getD b.n []).getD (b.m / 2) 0 : ℤ) : ℝ) / (scaleS : ℝ) < 0 :=
              div_neg_of_neg_of_pos (by exact_mod_cast ES.hpos_neg) hS
            by_cases hτz : τ = 0
            · rw [hτz] at hc; linarith
            · have hτp : 0 < τ := lt_of_le_of_ne hτ0 (Ne.symm hτz)
              have hprod_neg := mul_neg_of_pos_of_neg hτp hneg
              linarith
          have hrowN_len : (b.table.getD b.n []).length = b.m := B.hrow_len b.n (by have := B.hend3n; omega)
          have hlow : projDir (binAngle b.lower - Real.pi / 2) R ≤ 0 := by
            have hp_l := projDir_le_exact_intercept_projectRow B (b.table.getD b.n []) hrowN_len hτ0 hτ1
              (fun m hm => by simpa [mul_div_assoc] using hchord_R m hm) (b.lower - halfTurnP / 2)
            rw [binAngle_sub_half] at hp_l
            have hcos_np : Real.cos (binAngle b.lower - Real.pi / 2) ≤ 0 := by
              rw [Real.cos_sub_pi_div_two]
              have hl := B.hlower_bounds
              have := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -binAngle b.lower by linarith)
                (show -binAngle b.lower ≤ Real.pi by linarith [Real.pi_pos])
              rw [Real.sin_neg] at this; linarith
            have hpr_neg : (((projectRow (b.table.getD b.n []) (b.lower - halfTurnP / 2) : ℤ) : ℝ) / (scaleS : ℝ)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ES.hlow_neg.le) hS.le
            nlinarith
          have hhigh : projDir (binAngle b.upper + Real.pi / 2) R ≤ 0 := by
            have hp_h := projDir_le_exact_intercept_projectRow B (b.table.getD b.n []) hrowN_len hτ0 hτ1
              (fun m hm => by simpa [mul_div_assoc] using hchord_R m hm) (b.upper + halfTurnP / 2)
            rw [binAngle_add_half] at hp_h
            have hcos_np : Real.cos (binAngle b.upper + Real.pi / 2) ≤ 0 := by
              rw [Real.cos_add_pi_div_two]
              have hu := B.hupper_bounds
              have := Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [Real.pi_pos])
              linarith
            have hpr_neg : (((projectRow (b.table.getD b.n []) (b.upper + halfTurnP / 2) : ℤ) : ℝ) / (scaleS : ℝ)) ≤ 0 :=
              div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ES.hhigh_neg.le) hS.le
            nlinarith
          have harg := arg_mem_Icc_of_sector_rays B.hlower_bounds.1 B.hlower_bounds.2
            B.hupper_bounds.1 B.hupper_bounds.2 hRe_pos hlow hhigh
          have hRU : ‖R‖ ≤ binU b τ := by
            have ht := norm_le_exact_chord_tight B (b.table.getD b.n []) hrowN_len ES.hu1_pos.le hτ0 hτ1
              (fun m hm => by simpa [mul_div_assoc] using hchord_R m hm)
            have hsec1 := B.hsecant_ge_one
            unfold binU binSecantReal at ht ⊢; nlinarith
          -- (2d) Reverse discrete second-order lower bound!
          set gR : ℕ → ℝ := fun idx => ((evalGain b idx : ℤ) : ℝ) / (scaleS : ℝ)
          set l_p : ℝ := ((binSlope b : ℤ) : ℝ) / (scaleS : ℝ)
          have hlp : -projDir (binAngle b.p) (-(b.d : ℂ) / q) ≤ l_p := by
            have h := neg_projDir_neg_scale_div_q_le_slope B hq hz hscale hθ1 hθ2
            simpa only [Complex.ofReal_natCast] using h
          have hrev := discrete_reverse_ratio_lower hp hq hd2 hdeg S hv (binAngle b.p) l_p hlp gR
            hInv_v.1 (fun i hi => (hSub ((S.erase v).erase i)
              ((Finset.erase_ssubset hi.1).trans (Finset.erase_ssubset hv.1))).1)
            (fun i hi i2 hi2 => (hSub (((S.erase v).erase i).erase i2)
              (((Finset.erase_ssubset hi2.1).trans (Finset.erase_ssubset hi.1)).trans (Finset.erase_ssubset hv.1))).1)
            (fun idx hidx i hi i2 hi2 T hT hTcard A hA01 hAsupp =>
              lower_curv_discrete hp B ES hd2 hdn hdeg hq hz hq_norm hθ1 hθ2 (S.erase v) hInv_v
                (fun S'' hS'' => hSub S'' (hS''.trans (Finset.erase_ssubset hv.1))) hidx hi hi2 hT hTcard hA01 hAsupp)
          set γ_real : ℝ := ((b.d : ℝ) ^ 2)⁻¹ * ∑ idx ∈ Finset.range (b.d - 1), ((b.d - 1 - idx : ℕ) : ℝ) * gR idx
          have hgam_le : ((evalGam b : ℤ) : ℝ) / (scaleS : ℝ) ≤ γ_real := by
            set num : ℤ := ∑ idx ∈ Finset.range (b.n - 1),
              (Int.ofNat b.n - Int.ofNat idx - 1) * (evalGs b).getD idx 0
            have hgam_eq : evalGam b = fdiv num (Int.ofNat b.n * Int.ofNat b.n) := by
              unfold evalGam; simp only [hd_pos, ↓reduceIte]
              congr 1
              have hf := foldl_add_range (fun idx => (Int.ofNat b.n - Int.ofNat idx - 1) * (evalGs b).getD idx 0)
                (b.n - 1) 0
              simpa [num] using hf
            rw [hgam_eq]
            have hn2_pos : (0 : ℤ) < Int.ofNat b.n * Int.ofNat b.n := by
              change (0 : ℤ) < (b.n : ℤ) * (b.n : ℤ); have := B.hn_pos; nlinarith
            have hfd := fdiv_le_real num (Int.ofNat b.n * Int.ofNat b.n) hn2_pos
            have hgs_get : ∀ idx < b.n - 1, (evalGs b).getD idx 0 = evalGain b idx := fun idx hidx => by
              unfold evalGs; simp [List.getD_eq_getElem?_getD, show idx < b.n + 1 by omega]
            have hsum_cast : (num : ℝ) / (scaleS : ℝ) =
                ∑ idx ∈ Finset.range (b.d - 1), ((b.d - 1 - idx : ℕ) : ℝ) * gR idx := by
              dsimp only [num]
              rw [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul, hdn]
              refine Finset.sum_congr rfl fun idx hidx => ?_
              have hlt : idx < b.n - 1 := Finset.mem_range.mp hidx
              rw [hgs_get idx hlt, Nat.cast_sub (by omega : idx ≤ b.n - 1), Nat.cast_sub (by have := B.hn_pos; omega : 1 ≤ b.n)]
              dsimp [gR]; push_cast; ring
            calc ((fdiv num (Int.ofNat b.n * Int.ofNat b.n) : ℤ) : ℝ) / (scaleS : ℝ)
                ≤ ((num : ℝ) / ((Int.ofNat b.n * Int.ofNat b.n : ℤ) : ℝ)) / (scaleS : ℝ) :=
                  div_le_div_of_nonneg_right hfd hS.le
              _ = ((b.d : ℝ) ^ 2)⁻¹ * ((num : ℝ) / (scaleS : ℝ)) := by
                  rw [hdn]
                  simp only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast]
                  field_simp [show (b.n : ℝ) ≠ 0 by exact_mod_cast B.hn_pos.ne', hS.ne']
              _ = γ_real := by rw [hsum_cast]
          have hbase_le : ((evalBase b : ℤ) : ℝ) / (scaleS : ℝ) ≤ Real.cos (binAngle b.p) - l_p :=
            evalBase_le_cos_sub_slope
          have hlp_nn : 0 ≤ l_p := by
            dsimp [l_p]; unfold binSlope
            have h1 : (0 : ℝ) ≤ ((hiRat (binXNum b) (binXDen b) : ℤ) : ℝ) / (scaleS : ℝ) :=
              le_trans B.hxReal_pos.le (hiRat_ge_real _ _ B.hxden_pos)
            have h2 : (0 : ℝ) ≤ ((maxInt 0 (cosMax (b.left - b.p) (b.right - b.p)) : ℤ) : ℝ) / (scaleS : ℝ) := by
              rw [maxInt_eq]; exact div_nonneg (by exact_mod_cast le_max_left 0 _) hS.le
            exact (mul_nonneg h1 h2).trans (mul_le_mulUp_real _ _)
          have hlam_nn := discLambda_nonneg hp b.d S v
          have hlam_le1 := discLambda_le_one hp hd2 hv
          have hR_ge_proj : Real.cos (binAngle b.p) - l_p * τ + γ_real * discLambda p b.d S v ≤ ‖R‖ :=
            hrev.trans (projDir_le_norm _ _)
          -- (2e) Uniform modulus `binAReal b ≤ ‖R‖` (`b.triangle = false`)!
          have hR_a : binAReal b ≤ ‖R‖ := by
            have hmod : binAReal b ≤ ((evalBase b : ℤ) : ℝ) / (scaleS : ℝ) + ((min 0 (evalGam b) : ℤ) : ℝ) / (scaleS : ℝ) := by
              have hb : evalBonus b = min 0 (evalGam b) := by unfold evalBonus; simp [htri_f]
              have h1 : (b.a : ℝ) / (scaleS : ℝ) ≤ ((evalBase b + evalBonus b : ℤ) : ℝ) / (scaleS : ℝ) :=
                div_le_div_of_nonneg_right (by exact_mod_cast ES.hmod_gt.le) hS.le
              rw [hb] at h1; unfold binAReal; rw [Int.cast_add, add_div] at h1; exact h1
            have hmin_le : ((min 0 (evalGam b) : ℤ) : ℝ) / (scaleS : ℝ) ≤ γ_real * discLambda p b.d S v := by
              have hmin_le0 : ((min 0 (evalGam b) : ℤ) : ℝ) / (scaleS : ℝ) ≤ 0 :=
                div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast min_le_left 0 (evalGam b)) hS.le
              have hmin_leg : ((min 0 (evalGam b) : ℤ) : ℝ) / (scaleS : ℝ) ≤ γ_real :=
                (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right 0 (evalGam b)) hS.le).trans hgam_le
              by_cases hγ : 0 ≤ γ_real
              · exact hmin_le0.trans (mul_nonneg hγ hlam_nn)
              · calc ((min 0 (evalGam b) : ℤ) : ℝ) / (scaleS : ℝ) ≤ γ_real := hmin_leg
                  _ = γ_real * 1 := (mul_one _).symm
                  _ ≤ γ_real * discLambda p b.d S v := mul_le_mul_of_nonpos_left hlam_le1 (le_of_not_ge hγ)
            nlinarith
          -- (2f) Tail lower bound `b0 + (b1 - b0) * discLambda ≤ ‖R‖`!
          have hR_tail : b0 + (b1 - b0) * discLambda p b.d S v ≤ ‖R‖ := by
            obtain ⟨_, _, hn0, hn1⟩ := tail_discrete_spec B hd2 hdn hq_norm
            have hb0 : b0 ≤ ((evalBase b : ℤ) : ℝ) / (scaleS : ℝ) :=
              hn0.trans (div_le_div_of_nonneg_right (by exact_mod_cast ES.hneed0_gt.le) hS.le)
            have hb1 : b1 ≤ ((evalBase b : ℤ) : ℝ) / (scaleS : ℝ) + ((evalGam b : ℤ) : ℝ) / (scaleS : ℝ) := by
              have h1 : b1 ≤ ((evalBase b + evalGam b : ℤ) : ℝ) / (scaleS : ℝ) :=
                hn1.trans (div_le_div_of_nonneg_right (by exact_mod_cast ES.hneed1_gt.le) hS.le)
              push_cast at h1; rwa [add_div] at h1
            have hconv : b0 + (b1 - b0) * discLambda p b.d S v =
                (1 - discLambda p b.d S v) * b0 + discLambda p b.d S v * b1 := by ring
            rw [hconv]
            have hcomb := add_le_add
              (mul_le_mul_of_nonneg_left hb0 (show 0 ≤ 1 - discLambda p b.d S v by linarith))
              (mul_le_mul_of_nonneg_left hb1 hlam_nn)
            have hgam_mul := mul_le_mul_of_nonneg_right hgam_le hlam_nn
            nlinarith
          exact ⟨harg.1, harg.2, hR_a, hRU, hR_tail⟩
        -- (3) Polygon update step on `S` (Lemma 5.2)!
        have hPoly_S : ∀ U : Finset V, DiscEligibleSet G b.d S U → U.card ≤ b.endIdx →
            ∀ m < b.m, projDir (gridDir b m) (fieldQ G p q S (indField U)) ≤ Ytilde b U.card m := by
          refine polygon_step_discrete hp B hd2 hdn hdeg hq hz hq_norm hθ1 hθ2 S hZ
            (fun i hi => (hSub (S.erase i) (Finset.erase_ssubset hi.1)).1)
            (fun i hi i2 hi2 => (hSub ((S.erase i).erase i2)
              ((Finset.erase_ssubset hi2.1).trans (Finset.erase_ssubset hi.1))).1)
            (fun i hi => by
              obtain ⟨h1, h2, h3, h4, _⟩ := hRatios i hi
              have ht0 : 0 ≤ (b.d : ℝ)⁻¹ * ∑ u ∈ S.erase i, p i u :=
                mul_nonneg (inv_nonneg.mpr hdR.le) (Finset.sum_nonneg fun x _ => hp.nonneg i x)
              have ht1 : (b.d : ℝ)⁻¹ * ∑ u ∈ S.erase i, p i u ≤ 1 := by
                rw [inv_mul_le_iff₀ hdR, mul_one]
                have hsub : ∑ u ∈ S.erase i, p i u = ∑ u ∈ (S.erase i).filter (G.Adj i), p i u := by
                  rw [Finset.sum_subset (Finset.filter_subset _ _)]
                  intro x hx hxF; exact hp.zero_of_not_adj i x (fun h => hxF (Finset.mem_filter.mpr ⟨hx, h⟩))
                rw [hsub]
                calc ∑ u ∈ (S.erase i).filter (G.Adj i), p i u ≤ ∑ _u ∈ (S.erase i).filter (G.Adj i), (1 : ℝ) :=
                      Finset.sum_le_sum fun x _ => hp.le_one i x
                  _ = (((S.erase i).filter (G.Adj i)).card : ℝ) := by simp
                  _ ≤ (b.d : ℝ) := by
                      exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset i S))).trans hi.2
              exact ⟨h1, h2, h3, h4.trans (binU_le_umax B ES ht0 ht1)⟩)
            (fun i hi i2 hi2 => by
              obtain ⟨h1, h2, h3, h4, _⟩ := (hSub (S.erase i) (Finset.erase_ssubset hi.1)).2.1 i2 hi2
              have ht0 : 0 ≤ (b.d : ℝ)⁻¹ * ∑ u ∈ (S.erase i).erase i2, p i2 u :=
                mul_nonneg (inv_nonneg.mpr hdR.le) (Finset.sum_nonneg fun x _ => hp.nonneg i2 x)
              have ht1 : (b.d : ℝ)⁻¹ * ∑ u ∈ (S.erase i).erase i2, p i2 u ≤ 1 := by
                rw [inv_mul_le_iff₀ hdR, mul_one]
                have hsub : ∑ u ∈ (S.erase i).erase i2, p i2 u = ∑ u ∈ ((S.erase i).erase i2).filter (G.Adj i2), p i2 u := by
                  rw [Finset.sum_subset (Finset.filter_subset _ _)]
                  intro x hx hxF; exact hp.zero_of_not_adj i2 x (fun h => hxF (Finset.mem_filter.mpr ⟨hx, h⟩))
                rw [hsub]
                calc ∑ u ∈ ((S.erase i).erase i2).filter (G.Adj i2), p i2 u ≤ ∑ _u ∈ ((S.erase i).erase i2).filter (G.Adj i2), (1 : ℝ) :=
                      Finset.sum_le_sum fun x _ => hp.le_one i2 x
                  _ = ((((S.erase i).erase i2).filter (G.Adj i2)).card : ℝ) := by simp
                  _ ≤ (b.d : ℝ) := by
                      exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset i2 _))).trans hi2.2
              exact ⟨h1, h2, h3, h4.trans (binU_le_umax B ES ht0 ht1)⟩)
            (fun i hi i2 hi2 => (hSub ((S.erase i).erase i2)
              ((Finset.erase_ssubset hi2.1).trans (Finset.erase_ssubset hi.1))).2.2.1)
            (fun i hi i2 hi2 => (hSub ((S.erase i).erase i2)
              ((Finset.erase_ssubset hi2.1).trans (Finset.erase_ssubset hi.1))).2.2.2.1)
        -- (4) Tail cap `‖Q_S(1_U)‖ ≤ L` for `U.card ≤ endIdx` (`tail`), then `large_field_discrete`!
        have hMsmall : ∀ U : Finset V, DiscEligibleSet G b.d S U → U.card ≤ b.endIdx →
            ‖fieldQ G p q S (indField U)‖ ≤ binLReal b := by
          intro U hU hUc
          have hend_pos : (0 : ℝ) < (b.endIdx : ℝ) := by
            exact_mod_cast (by have := B.hend3n; have := B.hn_pos; omega : 0 < b.endIdx)
          set lam : ℝ := (U.card : ℝ) / (b.endIdx : ℝ)
          have hlam0 : 0 ≤ lam := div_nonneg (Nat.cast_nonneg _) hend_pos.le
          have hlam1 : lam ≤ 1 := (div_le_one hend_pos).mpr (by exact_mod_cast hUc)
          have hchord_E : ∀ m < b.m,
              projDir (gridDir b m) (fieldQ G p q S (indField U)) ≤
                (1 - lam) * Real.cos (gridDir b m) + lam * (((b.table.getD b.endIdx []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) := by
            intro m hm
            have hpoly := hPoly_S U hU hUc m hm
            have hc := Ytilde_le_chord B hm (Nat.zero_le U.card) hUc (le_refl _)
            simp only [Nat.sub_zero] at hc
            rw [Ytilde_zero B hm] at hc
            have hyt := Ytilde_le_table B b.endIdx hm
            have h1 : (b.endIdx : ℝ) * ((1 - lam) * Real.cos (gridDir b m) + lam * Ytilde b b.endIdx m) =
                ((b.endIdx - U.card : ℕ) : ℝ) * Real.cos (gridDir b m) + (U.card : ℝ) * Ytilde b b.endIdx m := by
              rw [Nat.cast_sub hUc]; dsimp [lam]; field_simp [hend_pos.ne']
            have hch : Ytilde b U.card m ≤ (1 - lam) * Real.cos (gridDir b m) + lam * Ytilde b b.endIdx m :=
              le_of_mul_le_mul_left (by linarith) hend_pos
            have hmul := mul_le_mul_of_nonneg_left hyt hlam0
            linarith [show lam * (((b.table.getD b.endIdx []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ) =
                lam * ((((b.table.getD b.endIdx []).getD m 0 : ℤ) : ℝ) / (scaleS : ℝ)) by ring]
          have hnorm := norm_le_of_exact_intercept_chord B (b.table.getD b.endIdx [])
            (B.hrow_len b.endIdx (le_refl _)) hlam0 hlam1
            (fun m hm => by simpa [mul_div_assoc] using hchord_E m hm)
          have hma_le : max 0 (((mulUp (listMax (b.table.getD b.endIdx [])) (binSecant b) : ℤ) : ℝ) / (scaleS : ℝ)) ≤
              binLReal b := by
            apply max_le (le_trans zero_le_one B.hLReal_ge_one)
            exact div_le_div_of_nonneg_right (by exact_mod_cast ES.hlim_gt.le) hS.le
          have hL1 := B.hLReal_ge_one
          nlinarith
        have hδ_pos := (tail_discrete_spec B hd2 hdn hq_norm).2.1
        obtain ⟨hKS, hMS⟩ := large_field_discrete hp hq hd2 hdeg B.haReal_pos B.hLReal_ge_one S hZ
          (fun v hv => (hSub (S.erase v) (Finset.erase_ssubset hv)).1)
          (fun v hv i hi => (hSub ((S.erase v).erase i) ((Finset.erase_ssubset hi).trans (Finset.erase_ssubset hv))).1)
          hδ_pos
          (fun v hv i hi => ((hSub (S.erase v) (Finset.erase_ssubset hv)).2.1 i hi).2.2.1)
          (fun v hv => (hRatios v hv).2.2.2.2)
          (fun v hv => (hSub (S.erase v) (Finset.erase_ssubset hv)).2.2.2.1)
          (fun v hv i hi => (hSub ((S.erase v).erase i) ((Finset.erase_ssubset hi).trans (Finset.erase_ssubset hv))).2.2.2.1)
          (fun v hv => (hSub (S.erase v) (Finset.erase_ssubset hv)).2.2.2.2)
          hMsmall
        exact ⟨hZ, hRatios, hPoly_S, hMS, hKS⟩
  rw [← fieldZ_univ_zero]
  exact (hInd (Finset.univ : Finset V).card Finset.univ rfl).1

end DiscreteInduction

end ChromaticZeros
