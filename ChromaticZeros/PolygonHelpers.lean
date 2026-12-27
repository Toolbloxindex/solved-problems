module

public import ChromaticZeros.TrigBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros

open Finset BigOperators
open scoped Classical

/-! ## Unpacking `checkBin b = true` and `checkBinCover` -/

/-- Convenience real angle `k * π / halfTurnP`. -/
noncomputable def binAngle (j : ℤ) : ℝ :=
  (j : ℝ) * Real.pi / (halfTurnP : ℝ)

/-- Convenience grid step angle `h * π / halfTurnP = 2π / m`. -/
def gridStep (b : BinSpec) : ℤ :=
  fdiv (2 * halfTurnP) (Int.ofNat b.m)

/-- Convenience grid direction `α_k = k * h * π / halfTurnP`. -/
noncomputable def gridDir (b : BinSpec) (k : ℤ) : ℝ :=
  (k : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)

/-- Convenience `xnum` and `xden` from `checkBin`. -/
def binXNum (b : BinSpec) : ℤ :=
  (if b.d == 0 then 1 else Int.ofNat b.d) * b.rden

def binXDen (b : BinSpec) : ℤ := b.rnum

def binCo (b : BinSpec) : List Int :=
  (List.range b.m).map (fun k => cosUp (Int.ofNat k * gridStep b))

def binLinStep (b : BinSpec) : List Int :=
  let h := gridStep b
  let xnum := binXNum b
  let xden := binXDen b
  let nI : Int := Int.ofNat b.n
  (List.range b.m).map (fun k =>
    let kh := Int.ofNat k * h
    let cm := cosMax (b.left - kh + halfTurnP) (b.right - kh + halfTurnP)
    cdiv (cdiv (xnum * cm) xden) nI)

def binC2 (b : BinSpec) : Int :=
  let xnum := binXNum b
  let xden := binXDen b
  cdiv (xnum * xnum * scaleS * scaleS * scaleS) (xden * xden * b.a * b.a)

def binSecant (b : BinSpec) : Int :=
  cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - gridStep b / 2)))

def binSlope (b : BinSpec) : Int :=
  mulUp (hiRat (binXNum b) (binXDen b)) (maxInt 0 (cosMax (b.left - b.p) (b.right - b.p)))

def binArc2 (b : BinSpec) : ArcData :=
  mkArc b.m (2 * (b.lower - b.right)) (2 * (b.upper - b.left))

def binGArc (b : BinSpec) : ArcData :=
  mkArc b.m (b.p + halfTurnP + 2 * (b.lower - b.right))
            (b.p + halfTurnP + 2 * (b.upper - b.left))

def binUmax (b : BinSpec) : Int :=
  mulUp (maxInt scaleS (listMax (b.table.getD b.n []))) (binSecant b)

def binSmall (b : BinSpec) : Int :=
  let xnum := binXNum b
  let xden := binXDen b
  let umax := binUmax b
  fdiv (xnum * xnum * scaleS * scaleS * scaleS) (xden * xden * umax * umax)

/-- Exact-intercept knot value `\widetilde{Y}_k(j) = Y[j][k]/S - ε_k` where `ε_k = co[k]/S - cos(α_k)`. -/
noncomputable def Ytilde (b : BinSpec) (j k : ℕ) : ℝ :=
  ((b.table.getD j []).getD k 0 : ℝ) / (scaleS : ℝ) -
    (((binCo b).getD k 0 : ℝ) / (scaleS : ℝ) - Real.cos (gridDir b k))

/-- Piecewise-linear exact-intercept support function `Ypwl b k t` on `[0, endIdx / n]`. -/
noncomputable def Ypwl (b : BinSpec) (k : ℕ) (t : ℝ) : ℝ :=
  let j := min (b.endIdx - 1) ⌊t * (b.n : ℝ)⌋₊
  let θ := t * (b.n : ℝ) - (j : ℝ)
  (1 - θ) * Ytilde b j k + θ * Ytilde b (j + 1) k

/-! ## Unpacking `checkBin` boolean checks into propositions -/

lemma bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

lemma rowLe_spec : ∀ (xs ys : List Int), rowLe xs ys = true →
    xs.length = ys.length ∧ ∀ k < xs.length, xs.getD k 0 ≤ ys.getD k 0
  | [], [], _ => ⟨rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | [], _ :: _, h => by simp [rowLe] at h
  | _ :: _, [], h => by simp [rowLe] at h
  | x :: xs, y :: ys, h => by
    simp only [rowLe, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hlen, hrest⟩ := rowLe_spec xs ys h.2
    refine ⟨by simp [hlen], fun k hk => ?_⟩
    cases k with
    | zero => simpa using h.1
    | succ k' =>
      have hk' : k' < xs.length := by simpa using hk
      simpa using hrest k' hk'

lemma rowsConvexAux_spec : ∀ (r0 r1 : List Int) (rest : List (List Int)),
    rowsConvexAux r0 r1 rest = true →
    ∀ j, j + 2 < (r0 :: r1 :: rest).length →
      ∀ k < ((r0 :: r1 :: rest).getD j []).length,
        k < ((r0 :: r1 :: rest).getD (j + 1) []).length →
        2 * ((r0 :: r1 :: rest).getD (j + 1) []).getD k 0 -
          ((r0 :: r1 :: rest).getD j []).getD k 0 ≤
        ((r0 :: r1 :: rest).getD (j + 2) []).getD k 0
  | r0, r1, [], _, j, hj => by simp at hj
  | r0, r1, r2 :: tail, h, j, hj => by
    simp only [rowsConvexAux, Bool.and_eq_true] at h
    obtain ⟨hzip_len, hzip_le⟩ := rowLe_spec _ r2 h.1
    cases j with
    | zero =>
      intro k hk0 hk1
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some] at hk0 hk1 ⊢
      have hkl : k < (List.zipWith (fun u v => 2 * v - u) r0 r1).length := by
        simp only [List.length_zipWith]; exact Nat.lt_min.mpr ⟨hk0, hk1⟩
      have hle := hzip_le k hkl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem hk1, Option.getD_some] at hle ⊢
      exact hle
    | succ j' =>
      intro k hk0 hk1
      have hj' : j' + 2 < (r1 :: r2 :: tail).length := by simpa using hj
      exact rowsConvexAux_spec r1 r2 tail h.2 j' hj' k (by simpa using hk0) (by simpa using hk1)

lemma tableConvex_spec (y : List (List Int)) (h : tableConvex y = true) :
    ∀ j, j + 2 < y.length →
      ∀ k < (y.getD j []).length, k < (y.getD (j + 1) []).length →
        2 * (y.getD (j + 1) []).getD k 0 - (y.getD j []).getD k 0 ≤ (y.getD (j + 2) []).getD k 0 := by
  cases y with
  | nil => intro j hj; simp at hj
  | cons r0 rest =>
    cases rest with
    | nil => intro j hj; simp at hj
    | cons r1 tail => exact rowsConvexAux_spec r0 r1 tail h

lemma tableShapeOk_spec (y : List (List Int)) (rows cols : Nat) (h : tableShapeOk y rows cols = true) :
    y.length = rows ∧ ∀ j < rows, (y.getD j []).length = cols := by
  simp only [tableShapeOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have hj' : j < y.length := h.1.symm ▸ hj
  have hmem : y[j]'hj' ∈ y := List.getElem_mem hj'
  have hlen := h.2 _ hmem
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj'] using hlen

/-- All unpacked structural, parameter, step, and slack facts of a certified `BinSpec`. -/
structure BinData (b : BinSpec) where
  hrnum : 0 < b.rnum
  hrden : 0 < b.rden
  hleft0 : 0 ≤ b.left
  hlr : b.left < b.right
  hrightP : b.right ≤ halfTurnP
  hlowerLo : -(halfTurnP / 2) < b.lower
  hlower0 : b.lower ≤ 0
  hupper0 : 0 ≤ b.upper
  hupperHi : b.upper < halfTurnP / 2
  ha0 : 0 < b.a
  haS : b.a < scaleS
  hlimit : scaleS ≤ b.limit
  hm16 : 16 ≤ b.m
  hm4 : b.m % 4 = 0
  hn2 : 2 ≤ b.n
  hend3n : 3 * b.n ≤ b.endIdx
  hpLo : -(halfTurnP / 2) < b.p
  hp0 : b.p ≤ 0
  hd_mode : b.d = 0 ∨ (b.d = b.n ∧ 2 ≤ b.d ∧ b.triangle = false)
  hdiv : Int.emod (2 * halfTurnP) (Int.ofNat b.m) = 0
  hheven : Int.emod (gridStep b) 2 = 0
  hdenSec : 0 < -(cosUp (halfTurnP - gridStep b / 2))
  hdenHi : 0 < -(cosUp (halfTurnP / 2 + gridStep b))
  htable_len : b.table.length = b.endIdx + 1
  hrow_len : ∀ j ≤ b.endIdx, (b.table.getD j []).length = b.m
  hrow0 : b.table.getD 0 [] = binCo b
  hconvex : tableConvex b.table = true
  tail : List Int
  need0 : Int
  need1 : Int
  htail_eq : computeTailParams b (binXNum b) (binXDen b) = some (tail, need0, need1)
  hsteps : checkStepsLoop b (binCo b) (binLinStep b) tail (binArc2 b) (binC2 b) (binSmall b)
      0 (List.replicate b.m 0) (List.replicate b.m 0) none none (b.table.drop 1) = true
  hslacks : checkEvalSlacks b (binXNum b) (binXDen b) (binSecant b) (binSlope b)
      need0 need1 (binGArc b) = true

def unpack_checkBin {b : BinSpec} (h : checkBin b = true) : BinData b := by
  unfold checkBin at h
  simp only [seqInt_eq, seqListInt_eq, seqArc_eq] at h
  cases hbasic : checkBasicParams b with
  | false => rw [hbasic] at h; simp at h
  | true =>
    rw [hbasic] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hstep : (decide (Int.emod (gridStep b) 2 == 0) &&
        decide (-(cosUp (halfTurnP - gridStep b / 2)) > 0) &&
        decide (-(cosUp (halfTurnP / 2 + gridStep b)) > 0)) with
    | false =>
      change (if !(decide (Int.emod (gridStep b) 2 == 0) &&
          decide (-(cosUp (halfTurnP - gridStep b / 2)) > 0) &&
          decide (-(cosUp (halfTurnP / 2 + gridStep b)) > 0)) then false else _) = true at h
      rw [hstep] at h; simp at h
    | true =>
      change (if !(decide (Int.emod (gridStep b) 2 == 0) &&
          decide (-(cosUp (halfTurnP - gridStep b / 2)) > 0) &&
          decide (-(cosUp (halfTurnP / 2 + gridStep b)) > 0)) then false else _) = true at h
      rw [hstep] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hshape : tableShapeOk b.table (b.endIdx + 1) b.m with
      | false => rw [hshape] at h; simp at h
      | true =>
        rw [hshape] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases hrow0c : (decide (b.table.getD 0 [] == binCo b) && tableConvex b.table) with
        | false =>
          change (if !(decide (b.table.getD 0 [] == binCo b) && tableConvex b.table) then false else _) = true at h
          rw [hrow0c] at h; simp at h
        | true =>
          change (if !(decide (b.table.getD 0 [] == binCo b) && tableConvex b.table) then false else _) = true at h
          rw [hrow0c] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          -- Unpack `hbasic`
          simp only [checkBasicParams, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hbasic
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrnum, hrden⟩, hleft0⟩, hlr⟩, hrightP⟩, hlowerLo⟩, hlower0⟩,
            hupper0⟩, hupperHi⟩, ha0⟩, haS⟩, hlimit⟩, hm16⟩, hm4⟩, hn2⟩, hend3n⟩, hpLo⟩, hp0⟩, hdmode⟩, hdiv⟩ := hbasic
          have hd_mode : b.d = 0 ∨ (b.d = b.n ∧ 2 ≤ b.d ∧ b.triangle = false) := by
            by_cases hd0 : b.d = 0
            · exact Or.inl hd0
            · simp only [hd0, ↓reduceIte, decide_eq_true_eq, Bool.not_eq_true'] at hdmode
              exact Or.inr ⟨hdmode.1.1, hdmode.1.2, hdmode.2⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstep
          obtain ⟨⟨hheven, hdenSec⟩, hdenHi⟩ := hstep
          obtain ⟨htlen, hrlen⟩ := tableShapeOk_spec b.table (b.endIdx + 1) b.m hshape
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrow0c
          change (match computeTailParams b (binXNum b) (binXDen b) with
            | none => false
            | some (tail, need0, need1) =>
              if !checkStepsLoop b (binCo b) (binLinStep b) tail (binArc2 b) (binC2 b) (binSmall b)
                  0 (List.replicate b.m 0) (List.replicate b.m 0) none none (b.table.drop 1) then false
              else checkEvalSlacks b (binXNum b) (binXDen b) (binSecant b) (binSlope b)
                need0 need1 (binGArc b)) = true at h
          cases htp : computeTailParams b (binXNum b) (binXDen b) with
          | none => rw [htp] at h; simp at h
          | some val =>
            rcases val with ⟨tail, need0, need1⟩
            rw [htp] at h
            dsimp only at h
            cases hst : checkStepsLoop b (binCo b) (binLinStep b) tail (binArc2 b) (binC2 b) (binSmall b)
                0 (List.replicate b.m 0) (List.replicate b.m 0) none none (b.table.drop 1) with
            | false => rw [hst] at h; simp at h
            | true =>
              rw [hst] at h; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              exact {
                hrnum, hrden, hleft0, hlr, hrightP, hlowerLo, hlower0, hupper0, hupperHi,
                ha0, haS, hlimit, hm16, hm4, hn2, hend3n, hpLo, hp0, hd_mode, hdiv,
                hheven := hheven, hdenSec := hdenSec, hdenHi := hdenHi,
                htable_len := htlen,
                hrow_len := fun j hj => hrlen j (Nat.lt_succ_of_le hj),
                hrow0 := hrow0c.1, hconvex := hrow0c.2,
                tail := tail, need0 := need0, need1 := need1,
                htail_eq := htp, hsteps := hst, hslacks := h
              }

lemma BinData.hm_pos {b : BinSpec} (B : BinData b) : 0 < b.m := by have := B.hm16; omega
lemma BinData.hn_pos {b : BinSpec} (B : BinData b) : 0 < b.n := by have := B.hn2; omega

lemma BinData.hmh {b : BinSpec} (B : BinData b) :
    (b.m : ℤ) * gridStep b = 2 * halfTurnP := by
  have h1 : (2 * halfTurnP) / (b.m : ℤ) * (b.m : ℤ) + (2 * halfTurnP) % (b.m : ℤ) = 2 * halfTurnP :=
    Int.ediv_mul_add_emod (2 * halfTurnP) (b.m : ℤ)
  have hdiv' : (2 * halfTurnP) % (b.m : ℤ) = 0 := B.hdiv
  rw [hdiv', add_zero] at h1
  unfold gridStep
  change (b.m : ℤ) * ((2 * halfTurnP) / (b.m : ℤ)) = 2 * halfTurnP
  linarith

lemma BinData.hh_pos {b : BinSpec} (B : BinData b) : 0 < gridStep b := by
  have hmh := B.hmh
  have hm : (0 : ℤ) < (b.m : ℤ) := by exact_mod_cast B.hm_pos
  have hP : (0 : ℤ) < 2 * halfTurnP := by decide
  nlinarith

lemma BinData.hh_lt_quarter {b : BinSpec} (B : BinData b) : gridStep b < halfTurnP / 2 := by
  have hmh := B.hmh
  have hm : (16 : ℤ) ≤ (b.m : ℤ) := by exact_mod_cast B.hm16
  have hP : halfTurnP = 240000 := rfl
  have hP2 : halfTurnP / 2 = 120000 := rfl
  nlinarith

lemma BinData.hxnum_pos {b : BinSpec} (B : BinData b) : 0 < binXNum b := by
  unfold binXNum
  rcases B.hd_mode with hd0 | ⟨_, hd2, _⟩
  · simp [hd0, B.hrden]
  · have hne : (b.d == 0) = false := by simp [show b.d ≠ 0 by omega]
    rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hd_pos : (0 : ℤ) < Int.ofNat b.d := Int.natCast_pos.mpr (by omega)
    exact mul_pos hd_pos B.hrden

lemma BinData.hxden_pos {b : BinSpec} (B : BinData b) : 0 < binXDen b := B.hrnum

lemma BinData.hH0_pos {b : BinSpec} (B : BinData b) :
    0 < (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) := by
  have hh0 : (0 : ℝ) < (gridStep b : ℝ) := by exact_mod_cast B.hh_pos
  exact div_pos (mul_pos hh0 Real.pi_pos) halfTurnP_pos

lemma BinData.hH0_lt_pi {b : BinSpec} (B : BinData b) :
    (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) < Real.pi := by
  have hhP : (gridStep b : ℝ) < ((halfTurnP / 2 : ℤ) : ℝ) := by exact_mod_cast B.hh_lt_quarter
  have hP : (halfTurnP : ℝ) = 240000 := by norm_num [halfTurnP]
  have hhP' : (gridStep b : ℝ) < 120000 := by norm_num [halfTurnP] at hhP; linarith
  rw [div_lt_iff₀ halfTurnP_pos]
  nlinarith [Real.pi_pos]

lemma BinData.hsecant_ge {b : BinSpec} (B : BinData b) :
    1 / Real.cos (((gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)) / 2) ≤
      (binSecant b : ℝ) / (scaleS : ℝ) := by
  have h2 : 2 * (gridStep b / 2) = gridStep b := by
    have h1 := Int.ediv_mul_add_emod (gridStep b) 2
    have hev : gridStep b % 2 = 0 := B.hheven
    rw [hev, add_zero] at h1; omega
  have h2R : (2 : ℝ) * ((gridStep b / 2 : ℤ) : ℝ) = (gridStep b : ℝ) := by exact_mod_cast h2
  have hhalf : ((gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)) / 2 =
      ((gridStep b / 2 : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ) := by
    rw [← h2R]; ring
  rw [hhalf]
  have hcos_ge := cos_le_neg_cosUp (gridStep b / 2)
  have hden_pos : (0 : ℝ) < ((-(cosUp (halfTurnP - gridStep b / 2)) : ℤ) : ℝ) / (scaleS : ℝ) :=
    div_pos (by exact_mod_cast B.hdenSec) scaleS_pos
  have hc := real_le_cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - gridStep b / 2))) B.hdenSec
  unfold binSecant
  calc 1 / Real.cos (((gridStep b / 2 : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ))
      ≤ 1 / (((-(cosUp (halfTurnP - gridStep b / 2)) : ℤ) : ℝ) / (scaleS : ℝ)) :=
        one_div_le_one_div_of_le hden_pos hcos_ge
    _ = ((scaleS * scaleS : ℤ) : ℝ) / ((-(cosUp (halfTurnP - gridStep b / 2)) : ℤ) : ℝ) / (scaleS : ℝ) := by
        push_cast; field_simp [scaleS_pos.ne']
    _ ≤ ((cdiv (scaleS * scaleS) (-(cosUp (halfTurnP - gridStep b / 2))) : ℤ) : ℝ) / (scaleS : ℝ) :=
        div_le_div_of_nonneg_right hc scaleS_pos.le

lemma BinData.hsecant_ge_one {b : BinSpec} (B : BinData b) :
    (1 : ℝ) ≤ (binSecant b : ℝ) / (scaleS : ℝ) := by
  have hH0 := B.hH0_pos
  have hHpi := B.hH0_lt_pi
  have hcos_pos : 0 < Real.cos (((gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)) / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h1 : 1 ≤ 1 / Real.cos (((gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)) / 2) :=
    (one_le_div hcos_pos).mpr (Real.cos_le_one _)
  exact h1.trans B.hsecant_ge

lemma BinData.hgrid_half {b : BinSpec} (B : BinData b) :
    gridDir b ((b.m / 2 : ℕ) : ℤ) = Real.pi := by
  unfold gridDir
  have hm2 : 2 * (b.m / 2) = b.m := by have := B.hm4; omega
  have hmh : (b.m : ℝ) * (gridStep b : ℝ) = 2 * (halfTurnP : ℝ) := by exact_mod_cast B.hmh
  have hm2R : (2 : ℝ) * ((b.m / 2 : ℕ) : ℝ) = (b.m : ℝ) := by exact_mod_cast hm2
  have hP : (halfTurnP : ℝ) ≠ 0 := halfTurnP_pos.ne'
  calc (((b.m / 2 : ℕ) : ℤ) : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)
      = ((2 * ((b.m / 2 : ℕ) : ℝ)) * (gridStep b : ℝ)) * Real.pi / (2 * (halfTurnP : ℝ)) := by
          simp only [Int.cast_natCast]; ring
    _ = ((b.m : ℝ) * (gridStep b : ℝ)) * Real.pi / (2 * (halfTurnP : ℝ)) := by rw [hm2R]
    _ = (2 * (halfTurnP : ℝ)) * Real.pi / (2 * (halfTurnP : ℝ)) := by rw [hmh]
    _ = Real.pi := by field_simp [hP]

lemma BinData.hco_getD {b : BinSpec} (_B : BinData b) {k : ℕ} (hk : k < b.m) :
    (binCo b).getD k 0 = cosUp (Int.ofNat k * gridStep b) := by
  unfold binCo
  simp [List.getD_eq_getElem?_getD, hk]

lemma BinData.hco_ge_cos {b : BinSpec} (B : BinData b) {k : ℕ} (hk : k < b.m) :
    Real.cos (gridDir b k) ≤ ((binCo b).getD k 0 : ℝ) / (scaleS : ℝ) := by
  rw [B.hco_getD hk]
  have h := cos_le_cosUp (Int.ofNat k * gridStep b)
  unfold gridDir
  simpa [Int.cast_mul, Int.cast_natCast] using h

/-! ## Exact-intercept support function `Ytilde` and `Ypwl` convexity properties -/

lemma Ytilde_zero {b : BinSpec} (B : BinData b) {k : ℕ} (_hk : k < b.m) :
    Ytilde b 0 k = Real.cos (gridDir b k) := by
  unfold Ytilde
  rw [B.hrow0]
  ring

lemma Ytilde_le_table {b : BinSpec} (B : BinData b) (j : ℕ) {k : ℕ} (hk : k < b.m) :
    Ytilde b j k ≤ ((b.table.getD j []).getD k 0 : ℝ) / (scaleS : ℝ) := by
  unfold Ytilde
  linarith [B.hco_ge_cos hk]

lemma Ytilde_convex_step {b : BinSpec} (B : BinData b) {j k : ℕ}
    (hj : j + 2 ≤ b.endIdx) (hk : k < b.m) :
    2 * Ytilde b (j + 1) k ≤ Ytilde b j k + Ytilde b (j + 2) k := by
  have hc := tableConvex_spec b.table B.hconvex j (by rw [B.htable_len]; omega)
    k (by rw [B.hrow_len j (by omega)]; exact hk)
    (by rw [B.hrow_len (j + 1) (by omega)]; exact hk)
  have hcR : 2 * (((b.table.getD (j + 1) []).getD k 0 : ℤ) : ℝ) -
      (((b.table.getD j []).getD k 0 : ℤ) : ℝ) ≤
      (((b.table.getD (j + 2) []).getD k 0 : ℤ) : ℝ) := by exact_mod_cast hc
  have hS := scaleS_pos
  unfold Ytilde
  have hdiv : (2 * (((b.table.getD (j + 1) []).getD k 0 : ℤ) : ℝ) -
      (((b.table.getD j []).getD k 0 : ℤ) : ℝ)) / (scaleS : ℝ) ≤
      (((b.table.getD (j + 2) []).getD k 0 : ℤ) : ℝ) / (scaleS : ℝ) :=
    div_le_div_of_nonneg_right hcR hS.le
  rw [sub_div, mul_div_assoc] at hdiv
  linarith

/-- Discrete convexity: nondecreasing slopes `Ytilde (i + 1) - Ytilde i`. -/
lemma Ytilde_slope_mono {b : BinSpec} (B : BinData b) {k : ℕ} (hk : k < b.m) :
    ∀ {i j : ℕ}, i ≤ j → j + 1 ≤ b.endIdx →
      Ytilde b (i + 1) k - Ytilde b i k ≤ Ytilde b (j + 1) k - Ytilde b j k := by
  intro i j hij
  induction hij with
  | refl => intro _; exact le_refl _
  | @step m him ih =>
    intro hm
    have h1 := ih (by omega)
    have h2 := Ytilde_convex_step B (j := m) (k := k) (by omega) hk
    linarith

/-- Discrete chord inequality for `Ytilde` on any `a ≤ j ≤ c ≤ endIdx`. -/
lemma Ytilde_le_chord {b : BinSpec} (B : BinData b) {k : ℕ} (hk : k < b.m)
    {a j c : ℕ} (haj : a ≤ j) (hjc : j ≤ c) (hc : c ≤ b.endIdx) :
    ((c - a : ℕ) : ℝ) * Ytilde b j k ≤
      ((c - j : ℕ) : ℝ) * Ytilde b a k + ((j - a : ℕ) : ℝ) * Ytilde b c k := by
  -- Both differences are telescoping sums of nondecreasing slopes!
  have htel : ∀ u v : ℕ, u ≤ v →
      Ytilde b v k - Ytilde b u k =
        ∑ r ∈ Finset.Ico u v, (Ytilde b (r + 1) k - Ytilde b r k) := by
    intro u v huv
    induction huv with
    | refl => simp
    | @step m hum ih =>
      have hum' : u ≤ m := hum
      have hico : Finset.Ico u (m + 1) = insert m (Finset.Ico u m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hico, Finset.sum_insert (by simp), ← ih]; ring
  have h1 : ((c - j : ℕ) : ℝ) * (Ytilde b j k - Ytilde b a k) ≤
      ((j - a : ℕ) : ℝ) * (Ytilde b c k - Ytilde b j k) := by
    rw [htel a j haj, htel j c hjc]
    have hmulL : ((c - j : ℕ) : ℝ) * ∑ r ∈ Finset.Ico a j, (Ytilde b (r + 1) k - Ytilde b r k) =
        ∑ r ∈ Finset.Ico a j, ∑ _s ∈ Finset.Ico j c, (Ytilde b (r + 1) k - Ytilde b r k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hmulR : ((j - a : ℕ) : ℝ) * ∑ s ∈ Finset.Ico j c, (Ytilde b (s + 1) k - Ytilde b s k) =
        ∑ r ∈ Finset.Ico a j, ∑ s ∈ Finset.Ico j c, (Ytilde b (s + 1) k - Ytilde b s k) := by
      rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hmulL, hmulR]
    refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
    have hrj : r < j := (Finset.mem_Ico.mp hr).2
    have hjs : j ≤ s := (Finset.mem_Ico.mp hs).1
    have hsc : s < c := (Finset.mem_Ico.mp hs).2
    exact Ytilde_slope_mono B hk (by omega) (by omega)
  have hca : ((c - a : ℕ) : ℝ) = ((c - j : ℕ) : ℝ) + ((j - a : ℕ) : ℝ) := by
    have : c - a = (c - j) + (j - a) := by omega
    exact_mod_cast this
  rw [hca]; linarith

lemma Ypwl_eq_cell {b : BinSpec} (B : BinData b) (k j : ℕ) (hj : j < b.endIdx)
    {t : ℝ} (ht1 : (j : ℝ) / (b.n : ℝ) ≤ t) (ht2 : t ≤ ((j + 1 : ℕ) : ℝ) / (b.n : ℝ)) :
    Ypwl b k t = (1 - (t * (b.n : ℝ) - (j : ℝ))) * Ytilde b j k +
      (t * (b.n : ℝ) - (j : ℝ)) * Ytilde b (j + 1) k := by
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have htn1 : (j : ℝ) ≤ t * (b.n : ℝ) := (div_le_iff₀ hnR).mp ht1
  have htn2 : t * (b.n : ℝ) ≤ (j : ℝ) + 1 := by
    have := (le_div_iff₀ hnR).mp ht2; push_cast at this; linarith
  have htn0 : 0 ≤ t * (b.n : ℝ) := le_trans (Nat.cast_nonneg j) htn1
  by_cases hlt : t * (b.n : ℝ) < (j : ℝ) + 1
  · have hfl : ⌊t * (b.n : ℝ)⌋₊ = j :=
      (Nat.floor_eq_iff htn0).mpr ⟨htn1, hlt⟩
    have hmin : min (b.endIdx - 1) ⌊t * (b.n : ℝ)⌋₊ = j := by rw [hfl]; omega
    unfold Ypwl; dsimp only; rw [hmin]
  · have heq : t * (b.n : ℝ) = (j : ℝ) + 1 := le_antisymm htn2 (not_lt.mp hlt)
    have hfl : ⌊t * (b.n : ℝ)⌋₊ = j + 1 := by
      rw [heq]; exact_mod_cast Nat.floor_natCast (j + 1)
    by_cases hj1 : j + 1 ≤ b.endIdx - 1
    · have hmin : min (b.endIdx - 1) ⌊t * (b.n : ℝ)⌋₊ = j + 1 := by rw [hfl]; omega
      unfold Ypwl; dsimp only; rw [hmin, heq]; push_cast; ring
    · have hj_eq : j = b.endIdx - 1 := by omega
      have hmin : min (b.endIdx - 1) ⌊t * (b.n : ℝ)⌋₊ = j := by rw [hfl, hj_eq]; omega
      unfold Ypwl; dsimp only; rw [hmin]

lemma Ypwl_knot {b : BinSpec} (B : BinData b) (k j : ℕ) (hj : j ≤ b.endIdx) :
    Ypwl b k ((j : ℝ) / (b.n : ℝ)) = Ytilde b j k := by
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hend_pos : 0 < b.endIdx := by have := B.hend3n; have := B.hn2; omega
  by_cases hlt : j < b.endIdx
  · rw [Ypwl_eq_cell B k j hlt (le_refl _) (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hnR.le)]
    rw [div_mul_cancel₀ _ hnR.ne']; ring
  · have hjeq : j = b.endIdx := by omega
    subst hjeq
    have hj' : b.endIdx - 1 < b.endIdx := by omega
    have h1 : ((b.endIdx - 1 : ℕ) : ℝ) / (b.n : ℝ) ≤ (b.endIdx : ℝ) / (b.n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le b.endIdx 1) hnR.le
    have h2 : (b.endIdx : ℝ) / (b.n : ℝ) ≤ (((b.endIdx - 1 + 1 : ℕ) : ℝ)) / (b.n : ℝ) := by
      rw [Nat.sub_add_cancel hend_pos]
    rw [Ypwl_eq_cell B k (b.endIdx - 1) hj' h1 h2, div_mul_cancel₀ _ hnR.ne', Nat.sub_add_cancel hend_pos]
    have hcast : (b.endIdx : ℝ) - ((b.endIdx - 1 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub hend_pos, Nat.cast_one]; ring
    rw [hcast]; ring

/-- Chord bound for `Ypwl` between ANY two knots `a < c ≤ endIdx`! -/
lemma Ypwl_le_knot_chord {b : BinSpec} (B : BinData b) {k : ℕ} (hk : k < b.m)
    {a c : ℕ} (hac : a < c) (hc : c ≤ b.endIdx)
    {t : ℝ} (ht1 : (a : ℝ) / (b.n : ℝ) ≤ t) (ht2 : t ≤ (c : ℝ) / (b.n : ℝ)) :
    let lam := (t * (b.n : ℝ) - (a : ℝ)) / ((c - a : ℕ) : ℝ)
    Ypwl b k t ≤ (1 - lam) * Ytilde b a k + lam * Ytilde b c k := by
  intro lam
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hca_pos : (0 : ℝ) < ((c - a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < c - a)
  have htn1 : (a : ℝ) ≤ t * (b.n : ℝ) := (div_le_iff₀ hnR).mp ht1
  have htn2 : t * (b.n : ℝ) ≤ (c : ℝ) := (le_div_iff₀ hnR).mp ht2
  -- Locate the cell `j` containing `t` with `a ≤ j < c`
  set j := min (c - 1) ⌊t * (b.n : ℝ)⌋₊
  have haj : a ≤ j := by
    dsimp [j]; apply le_min (by omega)
    exact (Nat.le_floor_iff (le_trans (Nat.cast_nonneg a) htn1)).mpr htn1
  have hjc : j < c := by dsimp [j]; omega
  have hcell1 : (j : ℝ) / (b.n : ℝ) ≤ t := by
    rw [div_le_iff₀ hnR]
    calc (j : ℝ) ≤ (⌊t * (b.n : ℝ)⌋₊ : ℝ) := by exact_mod_cast min_le_right _ _
      _ ≤ t * (b.n : ℝ) := Nat.floor_le (le_trans (Nat.cast_nonneg a) htn1)
  have hcell2 : t ≤ ((j + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
    rw [le_div_iff₀ hnR]
    by_cases hfl : ⌊t * (b.n : ℝ)⌋₊ ≤ c - 1
    · have hj_eq : j = ⌊t * (b.n : ℝ)⌋₊ := min_eq_right hfl
      rw [hj_eq]; push_cast
      exact le_of_lt (Nat.lt_floor_add_one _)
    · have hj_eq : j = c - 1 := min_eq_left (by omega)
      rw [hj_eq, Nat.sub_add_cancel (by omega : 1 ≤ c)]; exact htn2
  rw [Ypwl_eq_cell B k j (lt_of_lt_of_le hjc hc) hcell1 hcell2]
  set θ := t * (b.n : ℝ) - (j : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith [(div_le_iff₀ hnR).mp hcell1]
  have hθ1 : θ ≤ 1 := by
    have := (le_div_iff₀ hnR).mp hcell2; push_cast at this; dsimp [θ]; linarith
  have hc1 := Ytilde_le_chord B hk haj hjc.le hc
  have hc2 := Ytilde_le_chord B hk (by omega : a ≤ j + 1) hjc hc
  have hlam_id1 : (1 - lam) * ((c - a : ℕ) : ℝ) = (1 - θ) * ((c - j : ℕ) : ℝ) + θ * ((c - (j + 1) : ℕ) : ℝ) := by
    dsimp [lam, θ]
    have hcaR : ((c - a : ℕ) : ℝ) = (c : ℝ) - (a : ℝ) := Nat.cast_sub hac.le
    have hcjR : ((c - j : ℕ) : ℝ) = (c : ℝ) - (j : ℝ) := Nat.cast_sub hjc.le
    have hcj1R : ((c - (j + 1) : ℕ) : ℝ) = (c : ℝ) - ((j : ℝ) + 1) := by
      rw [Nat.cast_sub hjc]; push_cast; ring
    field_simp [hca_pos.ne']
    rw [hcaR, hcjR, hcj1R]; ring
  have hlam_id2 : lam * ((c - a : ℕ) : ℝ) = (1 - θ) * ((j - a : ℕ) : ℝ) + θ * (((j + 1) - a : ℕ) : ℝ) := by
    dsimp [lam, θ]
    have hjaR : ((j - a : ℕ) : ℝ) = (j : ℝ) - (a : ℝ) := Nat.cast_sub haj
    have hj1aR : (((j + 1) - a : ℕ) : ℝ) = ((j : ℝ) + 1) - (a : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    field_simp [hca_pos.ne']
    rw [hjaR, hj1aR]; ring
  have hcomb : ((c - a : ℕ) : ℝ) * ((1 - θ) * Ytilde b j k + θ * Ytilde b (j + 1) k) ≤
      ((c - a : ℕ) : ℝ) * ((1 - lam) * Ytilde b a k + lam * Ytilde b c k) := by
    have hL : ((c - a : ℕ) : ℝ) * ((1 - θ) * Ytilde b j k + θ * Ytilde b (j + 1) k) =
        (1 - θ) * (((c - a : ℕ) : ℝ) * Ytilde b j k) + θ * (((c - a : ℕ) : ℝ) * Ytilde b (j + 1) k) := by ring
    have hR : ((c - a : ℕ) : ℝ) * ((1 - lam) * Ytilde b a k + lam * Ytilde b c k) =
        ((1 - θ) * ((c - j : ℕ) : ℝ) + θ * ((c - (j + 1) : ℕ) : ℝ)) * Ytilde b a k +
        ((1 - θ) * ((j - a : ℕ) : ℝ) + θ * (((j + 1) - a : ℕ) : ℝ)) * Ytilde b c k := by
      rw [← hlam_id1, ← hlam_id2]; ring
    rw [hL, hR]
    have hm1 := mul_le_mul_of_nonneg_left hc1 (by linarith : 0 ≤ 1 - θ)
    have hm2 := mul_le_mul_of_nonneg_left hc2 hθ0
    linarith
  exact le_of_mul_le_mul_left hcomb hca_pos

/-- Exact-intercept monotonicity-from-zero chord: for `0 ≤ s ≤ u ≤ endIdx / n`,
    if `0 < u`, `Ypwl b k s ≤ (1 - s / u) * cos(α_k) + (s / u) * Ypwl b k u`. -/
lemma Ypwl_le_origin_chord {b : BinSpec} (B : BinData b) {k : ℕ} (hk : k < b.m)
    {s u : ℝ} (hs0 : 0 ≤ s) (hsu : s ≤ u) (hu_pos : 0 < u)
    (hu_le : u ≤ (b.endIdx : ℝ) / (b.n : ℝ)) :
    Ypwl b k s ≤ (1 - s / u) * Real.cos (gridDir b k) + (s / u) * Ypwl b k u := by
  -- Use convexity of `Ypwl`: `s ↦ (Ypwl s - Ypwl 0) / s` is nondecreasing because `Ypwl` is convex!
  -- Elementary direct proof: `Ypwl b k t = max_{i < endIdx} (Ytilde i + slope_i * (t*n - i))`?
  -- Even simpler: prove `Ypwl b k` satisfies `Ypwl b k t ≥ Ytilde b j k + (t*n - j) * (Ytilde b (j+1) k - Ytilde b j k)`
  -- for ALL `j < endIdx` and ALL `t ∈ [0, endIdx / n]`!
  have hnR : (0 : ℝ) < (b.n : ℝ) := by exact_mod_cast B.hn_pos
  have hsupport_line : ∀ j < b.endIdx, ∀ t : ℝ, 0 ≤ t → t ≤ (b.endIdx : ℝ) / (b.n : ℝ) →
      Ytilde b j k + (t * (b.n : ℝ) - (j : ℝ)) * (Ytilde b (j + 1) k - Ytilde b j k) ≤ Ypwl b k t := by
    intro j hj t ht0 htE
    have htn0 : 0 ≤ t * (b.n : ℝ) := mul_nonneg ht0 hnR.le
    have htnE : t * (b.n : ℝ) ≤ (b.endIdx : ℝ) := (le_div_iff₀ hnR).mp htE
    set r := min (b.endIdx - 1) ⌊t * (b.n : ℝ)⌋₊
    have hrE : r < b.endIdx := by have := B.hend3n; have := B.hn2; dsimp [r]; omega
    have hcell1 : (r : ℝ) / (b.n : ℝ) ≤ t := by
      rw [div_le_iff₀ hnR]
      exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le htn0)
    have hcell2 : t ≤ ((r + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
      rw [le_div_iff₀ hnR]
      by_cases hfl : ⌊t * (b.n : ℝ)⌋₊ ≤ b.endIdx - 1
      · have : r = ⌊t * (b.n : ℝ)⌋₊ := min_eq_right hfl
        rw [this]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
      · have : r = b.endIdx - 1 := min_eq_left (by omega)
        rw [this, Nat.sub_add_cancel (by omega : 1 ≤ b.endIdx)]; exact htnE
    rw [Ypwl_eq_cell B k r hrE hcell1 hcell2]
    set θ := t * (b.n : ℝ) - (r : ℝ)
    have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith [(div_le_iff₀ hnR).mp hcell1]
    have hθ1 : θ ≤ 1 := by
      have := (le_div_iff₀ hnR).mp hcell2; push_cast at this; dsimp [θ]; linarith
    -- Suffices to show the supporting line at `j` lies below BOTH `Ytilde r` and `Ytilde (r + 1)`!
    have hknot_ge : ∀ m ≤ b.endIdx,
        Ytilde b j k + ((m : ℝ) - (j : ℝ)) * (Ytilde b (j + 1) k - Ytilde b j k) ≤ Ytilde b m k := by
      intro m hm
      have htel : ∀ a c : ℕ, a ≤ c →
          Ytilde b c k - Ytilde b a k = ∑ i ∈ Finset.Ico a c, (Ytilde b (i + 1) k - Ytilde b i k) := by
        intro a c hac
        induction hac with
        | refl => simp
        | @step p hap ih =>
          have hap' : a ≤ p := hap
          have hico : Finset.Ico a (p + 1) = insert p (Finset.Ico a p) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.sum_insert (by simp), ← ih]; ring
      by_cases hjm : j ≤ m
      · have h1 := htel j m hjm
        have hsum : ((m - j : ℕ) : ℝ) * (Ytilde b (j + 1) k - Ytilde b j k) ≤
            ∑ i ∈ Finset.Ico j m, (Ytilde b (i + 1) k - Ytilde b i k) := by
          calc ((m - j : ℕ) : ℝ) * (Ytilde b (j + 1) k - Ytilde b j k)
              = ∑ _i ∈ Finset.Ico j m, (Ytilde b (j + 1) k - Ytilde b j k) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
            _ ≤ ∑ i ∈ Finset.Ico j m, (Ytilde b (i + 1) k - Ytilde b i k) :=
                Finset.sum_le_sum fun i hi => Ytilde_slope_mono B hk (Finset.mem_Ico.mp hi).1
                  (by have := (Finset.mem_Ico.mp hi).2; omega)
        rw [Nat.cast_sub hjm] at hsum; linarith
      · have hmj : m ≤ j := by omega
        have h1 := htel m j hmj
        have hsum : ∑ i ∈ Finset.Ico m j, (Ytilde b (i + 1) k - Ytilde b i k) ≤
            ((j - m : ℕ) : ℝ) * (Ytilde b (j + 1) k - Ytilde b j k) := by
          calc ∑ i ∈ Finset.Ico m j, (Ytilde b (i + 1) k - Ytilde b i k)
              ≤ ∑ _i ∈ Finset.Ico m j, (Ytilde b (j + 1) k - Ytilde b j k) :=
                Finset.sum_le_sum fun i hi => Ytilde_slope_mono B hk (by have := (Finset.mem_Ico.mp hi).2; omega) hj
            _ = ((j - m : ℕ) : ℝ) * (Ytilde b (j + 1) k - Ytilde b j k) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        rw [Nat.cast_sub hmj] at hsum; linarith
    have hm1 := mul_le_mul_of_nonneg_left (hknot_ge r hrE.le) (by linarith : 0 ≤ 1 - θ)
    have hm2 := mul_le_mul_of_nonneg_left (hknot_ge (r + 1) hrE) hθ0
    have hlin : (1 - θ) * (Ytilde b j k + ((r : ℝ) - (j : ℝ)) * (Ytilde b (j + 1) k - Ytilde b j k)) +
        θ * (Ytilde b j k + (((r + 1 : ℕ) : ℝ) - (j : ℝ)) * (Ytilde b (j + 1) k - Ytilde b j k)) =
        Ytilde b j k + (t * (b.n : ℝ) - (j : ℝ)) * (Ytilde b (j + 1) k - Ytilde b j k) := by
      push_cast; dsimp [θ]; ring
    linarith
  -- Now locate the cell `j` containing `s` so `Ypwl b k s` EQUALS its supporting line at `j`!
  have hsn0 : 0 ≤ s * (b.n : ℝ) := mul_nonneg hs0 hnR.le
  set j := min (b.endIdx - 1) ⌊s * (b.n : ℝ)⌋₊
  have hjE : j < b.endIdx := by have := B.hend3n; have := B.hn2; dsimp [j]; omega
  have hcell1 : (j : ℝ) / (b.n : ℝ) ≤ s := by
    rw [div_le_iff₀ hnR]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hsn0)
  have hcell2 : s ≤ ((j + 1 : ℕ) : ℝ) / (b.n : ℝ) := by
    rw [le_div_iff₀ hnR]
    by_cases hfl : ⌊s * (b.n : ℝ)⌋₊ ≤ b.endIdx - 1
    · have : j = ⌊s * (b.n : ℝ)⌋₊ := min_eq_right hfl
      rw [this]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
    · have : j = b.endIdx - 1 := min_eq_left (by omega)
      rw [this, Nat.sub_add_cancel (by omega : 1 ≤ b.endIdx)]
      exact (le_div_iff₀ hnR).mp (hsu.trans hu_le)
  have hs_eq : Ypwl b k s = Ytilde b j k + (s * (b.n : ℝ) - (j : ℝ)) * (Ytilde b (j + 1) k - Ytilde b j k) := by
    rw [Ypwl_eq_cell B k j hjE hcell1 hcell2]; ring
  have h0_ge := hsupport_line j hjE 0 (le_refl 0) (div_nonneg (Nat.cast_nonneg _) hnR.le)
  have h0_val : Ypwl b k 0 = Real.cos (gridDir b k) := by
    have hk0 := Ypwl_knot B k 0 (Nat.zero_le _)
    simp only [Nat.cast_zero, zero_div] at hk0
    rw [hk0, Ytilde_zero B hk]
  rw [h0_val] at h0_ge
  have hu_ge := hsupport_line j hjE u hu_pos.le hu_le
  have hlam0 : 0 ≤ s / u := div_nonneg hs0 hu_pos.le
  have hlam1 : 0 ≤ 1 - s / u := sub_nonneg.mpr ((div_le_one hu_pos).mpr hsu)
  have hm0 := mul_le_mul_of_nonneg_left h0_ge hlam1
  have hmu := mul_le_mul_of_nonneg_left hu_ge hlam0
  have hcomb : (1 - s / u) * (Ytilde b j k + (0 * (b.n : ℝ) - (j : ℝ)) * (Ytilde b (j + 1) k - Ytilde b j k)) +
      (s / u) * (Ytilde b j k + (u * (b.n : ℝ) - (j : ℝ)) * (Ytilde b (j + 1) k - Ytilde b j k)) =
      Ytilde b j k + (s * (b.n : ℝ) - (j : ℝ)) * (Ytilde b (j + 1) k - Ytilde b j k) := by
    field_simp [hu_pos.ne']; ring
  linarith

/-! ## Convex-combination `arcBound`, `arcSweep`, and exact-intercept polygon bounds -/

/-- Exact subarc positive combination: for `φ₁ ≤ φ ≤ φ₂` with `φ₂ - φ₁ ≤ H₀ < π`,
    there exist `c₁, c₂ ≥ 0` with `1 ≤ c₁ + c₂ ≤ scale / S` such that
    `∀ z, projDir φ z = c₁ * projDir φ₁ z + c₂ * projDir φ₂ z`. -/
lemma exists_subarc_coeffs {φ₁ φ₂ φ H₀ : ℝ} {scale : ℤ}
    (hH0 : 0 < H₀) (hHpi : H₀ < Real.pi)
    (h1 : φ₁ ≤ φ) (h2 : φ ≤ φ₂) (hlen : φ₂ - φ₁ ≤ H₀)
    (hscale : 1 / Real.cos (H₀ / 2) ≤ (scale : ℝ) / scaleS) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 1 ≤ c₁ + c₂ ∧ c₁ + c₂ ≤ (scale : ℝ) / scaleS ∧
      ∀ w : ℂ, projDir φ w = c₁ * projDir φ₁ w + c₂ * projDir φ₂ w := by
  have hge1 : (1 : ℝ) ≤ (scale : ℝ) / scaleS := by
    have hcos_pos : 0 < Real.cos (H₀ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    exact ((one_le_div hcos_pos).mpr (Real.cos_le_one _)).trans hscale
  by_cases heq : φ₁ = φ₂
  · refine ⟨1, 0, zero_le_one, le_refl 0, by linarith, by linarith, fun w => ?_⟩
    have hφ : φ = φ₁ := by linarith
    simp [hφ]
  · have hlt : φ₁ < φ₂ := lt_of_le_of_ne (h1.trans h2) heq
    set v := φ₂ - φ₁
    set u := φ - φ₁
    have hv0 : 0 < v := sub_pos.mpr hlt
    have hvpi : v < Real.pi := lt_of_le_of_lt hlen hHpi
    have hsinv : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi hv0 hvpi
    refine ⟨Real.sin (v - u) / Real.sin v, Real.sin u / Real.sin v, ?_, ?_, ?_, ?_, fun w => ?_⟩
    · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [u, v]; linarith) (by dsimp [u, v]; linarith)) hsinv.le
    · exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [u]; linarith) (by dsimp [u, v]; linarith)) hsinv.le
    · exact (interp_weights_sum_bounds hv0 hvpi (by dsimp [u]; linarith) (by dsimp [u, v]; linarith)).1
    · have hsum2 := (interp_weights_sum_bounds (u := u) hv0 hvpi (by dsimp [u]; linarith) (by dsimp [u, v]; linarith)).2
      have hcos_mono : 1 / Real.cos (v / 2) ≤ 1 / Real.cos (H₀ / 2) := by
        have hcosH : 0 < Real.cos (H₀ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        apply one_div_le_one_div_of_le hcosH
        exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      exact (hsum2.trans hcos_mono).trans hscale
    · have hφeq : φ = φ₁ + u := by dsimp [u]; ring
      have hφ2eq : φ₁ + v = φ₂ := by dsimp [v]; ring
      rw [hφeq, projDir_interp φ₁ v u hsinv.ne', hφ2eq]

/-- Periodic wrap helper for a finite convex combination of rows of length `m`. -/
lemma projDir_combo_wrap {b : BinSpec} (B : BinData b) {ι : Type*} (I : Finset ι)
    (c : ι → ℝ) (row : ι → List Int) (hrow : ∀ t ∈ I, (row t).length = b.m)
    {z : ℂ} (hz : ∀ idx : ℕ, idx < b.m →
      projDir (gridDir b idx) z ≤ ∑ t ∈ I, c t * (((row t).getD idx 0 : ℝ) / (scaleS : ℝ))) :
    ∀ idx : ℤ, projDir (gridDir b idx) z ≤
      ∑ t ∈ I, c t * (((getWrap (row t) idx : ℤ) : ℝ) / (scaleS : ℝ)) := by
  intro idx
  have hm0 := B.hm_pos
  have hmZ : (0 : ℤ) < (b.m : ℤ) := by exact_mod_cast hm0
  set r := (idx % (b.m : ℤ)).toNat
  have hmod_nn : 0 ≤ idx % (b.m : ℤ) := Int.emod_nonneg idx hmZ.ne'
  have hmod_lt : idx % (b.m : ℤ) < (b.m : ℤ) := Int.emod_lt_of_pos idx hmZ
  have hr_lt : r < b.m := by omega
  have hr_eq : (r : ℤ) = idx % (b.m : ℤ) := Int.toNat_of_nonneg hmod_nn
  set q := idx / (b.m : ℤ)
  have hidx_eq : idx = (r : ℤ) + q * (b.m : ℤ) := by
    have h1 := Int.ediv_mul_add_emod idx (b.m : ℤ)
    rw [← hr_eq] at h1; dsimp [q]; linarith
  have hmhR : (b.m : ℝ) * (gridStep b : ℝ) = 2 * (halfTurnP : ℝ) := by exact_mod_cast B.hmh
  have hang : gridDir b idx = gridDir b r + (q : ℝ) * (2 * Real.pi) := by
    unfold gridDir
    rw [hidx_eq]; push_cast
    have hP : (halfTurnP : ℝ) ≠ 0 := halfTurnP_pos.ne'
    calc ((r : ℝ) + (q : ℝ) * (b.m : ℝ)) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)
        = (r : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) +
          (q : ℝ) * (((b.m : ℝ) * (gridStep b : ℝ)) * Real.pi / (halfTurnP : ℝ)) := by ring
      _ = (r : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) + (q : ℝ) * (2 * Real.pi) := by
          rw [hmhR]; field_simp [hP]
  rw [hang, projDir_add_int_mul_two_pi]
  refine (hz r hr_lt).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun t ht => ?_
  have hlen : (row t).length = b.m := hrow t ht
  rw [getWrap_eq (row t) (by omega), hlen]
  rfl

/-- Convex-combination `singleBound` soundness. -/
lemma projDir_le_singleBound_combo {b : BinSpec} (B : BinData b) {ι : Type*} (I : Finset ι)
    (c : ι → ℝ) (hc : ∀ t ∈ I, 0 ≤ c t)
    (row : ι → List Int) (hrow : ∀ t ∈ I, (row t).length = b.m)
    {z : ℂ} (hz : ∀ idx : ℕ, idx < b.m →
      projDir (gridDir b idx) z ≤ ∑ t ∈ I, c t * (((row t).getD idx 0 : ℝ) / (scaleS : ℝ)))
    (angle k : ℤ) :
    projDir (((angle + k * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) z ≤
      ∑ t ∈ I, c t * (((singleBound (row t) (mkWeights angle (gridStep b)) k : ℤ) : ℝ) / (scaleS : ℝ)) := by
  set h := gridStep b
  set w := mkWeights angle h
  set i := fdiv angle h
  set j := Int.emod angle h
  obtain ⟨hwidx, hc1_0, hc2_0, _, _⟩ := mkWeights_bounds angle h B.hh_pos B.hh_lt_quarter B.hdenHi
  have hij : angle = i * h + j := by
    have h1 := Int.ediv_mul_add_emod angle h
    change angle = angle / h * h + angle % h; linarith
  have hsinH : Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi B.hH0_pos B.hH0_lt_pi).ne'
  have hang : (((angle + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) =
      gridDir b (w.idx + k) + ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
    have hwidx' : w.idx = i := hwidx
    unfold gridDir; rw [hwidx', hij]; dsimp [i, h]; push_cast; ring
  have hang2 : gridDir b (w.idx + k) + ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) =
      gridDir b (w.idx + k + 1) := by
    unfold gridDir; dsimp [h]; push_cast; ring
  have hdiff : ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) - ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) =
      (((h - j : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := by push_cast; ring
  rw [hang, projDir_interp _ _ _ hsinH, hang2, hdiff]
  have hg1 := projDir_combo_wrap B I c row hrow hz (w.idx + k)
  have hg2 := projDir_combo_wrap B I c row hrow hz (w.idx + k + 1)
  have hadd := add_le_add (mul_le_mul_of_nonneg_left hg1 hc1_0) (mul_le_mul_of_nonneg_left hg2 hc2_0)
  refine hadd.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t ht => ?_
  have hsb := singleBound_ge_real (row t) h B.hh_pos B.hh_lt_quarter B.hdenHi angle k
  have hre' : Real.sin (((h - j : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) /
        Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) *
        (c t * (((getWrap (row t) (w.idx + k) : ℤ) : ℝ) / (scaleS : ℝ))) +
      Real.sin ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) /
        Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) *
        (c t * (((getWrap (row t) (w.idx + k + 1) : ℤ) : ℝ) / (scaleS : ℝ))) =
      c t * (Real.sin (((h - j : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) /
          Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) *
          (((getWrap (row t) (w.idx + k) : ℤ) : ℝ) / (scaleS : ℝ)) +
        Real.sin ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) /
          Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) *
          (((getWrap (row t) (w.idx + k + 1) : ℤ) : ℝ) / (scaleS : ℝ))) := by ring
  rw [hre']
  exact mul_le_mul_of_nonneg_left hsb (hc t ht)

/-- Helper: pre-secant `arcBound` max value `v` for `mkArc m l r` with `l < r`. -/
private def arcBoundPre (arc : ArcData) (row : List Int) (k : Int) : Int :=
  let v0 := singleBound row arc.w0 k
  let v1 := maxInt v0 (singleBound row arc.w1 k)
  arcBoundInside row k arc.insideLo arc.insideLen v1

private lemma arcBoundInside_ge (row : List Int) (k lo : Int) :
    ∀ (len : Nat) (acc : Int),
      acc ≤ arcBoundInside row k lo len acc ∧
      ∀ i < len, getWrap row (k + lo + Int.ofNat i) ≤ arcBoundInside row k lo len acc
  | 0, acc => ⟨le_refl _, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | len + 1, acc => by
    unfold arcBoundInside; simp only [seqInt_eq, maxInt_eq]
    obtain ⟨hacc, hrest⟩ := arcBoundInside_ge row k lo len (max acc (getWrap row (k + lo + Int.ofNat len)))
    refine ⟨le_trans (le_max_left _ _) hacc, fun i hi => ?_⟩
    by_cases heq : i = len
    · subst heq; exact le_trans (le_max_right _ _) hacc
    · exact hrest i (by omega)

/-- Convex-combination `arcBound` soundness for any `φ ∈ [(l + k*h)π/P, (r + k*h)π/P]`. -/
lemma projDir_le_arcBound_combo {b : BinSpec} (B : BinData b) {ι : Type*} (I : Finset ι)
    (c : ι → ℝ) (hc : ∀ t ∈ I, 0 ≤ c t)
    (row : ι → List Int) (hrow : ∀ t ∈ I, (row t).length = b.m)
    (l r k : ℤ) (hlr : l ≤ r)
    {z : ℂ} (hz : ∀ idx : ℕ, idx < b.m →
      projDir (gridDir b idx) z ≤ ∑ t ∈ I, c t * (((row t).getD idx 0 : ℝ) / (scaleS : ℝ)))
    (φ : ℝ)
    (hφ1 : (((l + k * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ φ)
    (hφ2 : φ ≤ (((r + k * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ))) :
    projDir φ z ≤ ∑ t ∈ I, c t * (((arcBound (mkArc b.m l r) (row t) k : ℤ) : ℝ) / (scaleS : ℝ)) := by
  set h := gridStep b
  set arc := mkArc b.m l r
  have harc_fields :
      arc.w0 = mkWeights l h ∧ arc.w1 = mkWeights r h ∧
      arc.insideLo = cdiv l h ∧
      arc.insideLen = (if fdiv r h < cdiv l h then 0 else (fdiv r h - cdiv l h + 1).toNat) ∧
      arc.scale = binSecant b ∧ arc.wide = decide (l < r) := by
    have harc_eq : arc = {
      scale := binSecant b
      w0 := mkWeights l h
      w1 := mkWeights r h
      insideLo := cdiv l h
      insideLen := if fdiv r h < cdiv l h then 0 else (fdiv r h - cdiv l h + 1).toNat
      wide := decide (l < r) } := by
      dsimp only [arc, mkArc, h, gridStep, binSecant]; simp only [seqInt_eq]; rfl
    rw [harc_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hw0, hw1, hlo, hlen, hsc, hwide⟩ := harc_fields
  by_cases heq : l = r
  · subst heq
    have hφ : φ = (((l + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := le_antisymm hφ2 hφ1
    rw [hφ]
    have hnw : arc.wide = false := by rw [hwide]; simp
    have hab : ∀ t, arcBound arc (row t) k = singleBound (row t) (mkWeights l h) k := by
      intro t; unfold arcBound; simp only [seqInt_eq, hnw, Bool.not_false, ↓reduceIte, hw0]
    simp_rw [hab]
    exact projDir_le_singleBound_combo B I c hc row hrow hz l k
  · have hlt : l < r := lt_of_le_of_ne hlr heq
    have hwt : arc.wide = true := by rw [hwide]; simp [hlt]
    set H₀ := (h : ℝ) * Real.pi / (halfTurnP : ℝ)
    set α := φ / H₀ - (k : ℝ)
    set idx := ⌊α⌋
    set φ₁ := max (((l + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) (((idx + k : ℤ) : ℝ) * H₀)
    set φ₂ := min (((r + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) (((idx + 1 + k : ℤ) : ℝ) * H₀)
    have hφ₁_le : φ₁ ≤ φ := by
      apply max_le hφ1
      have hfl : (idx : ℝ) ≤ φ / H₀ - (k : ℝ) := Int.floor_le α
      have h1 : ((idx + k : ℤ) : ℝ) ≤ φ / H₀ := by push_cast; linarith
      exact (le_div_iff₀ B.hH0_pos).mp h1
    have hφ_le₂ : φ ≤ φ₂ := by
      apply le_min hφ2
      have hfl : φ / H₀ - (k : ℝ) < (idx : ℝ) + 1 := Int.lt_floor_add_one α
      have h1 : φ / H₀ < ((idx + 1 + k : ℤ) : ℝ) := by push_cast; linarith
      exact le_of_lt ((div_lt_iff₀ B.hH0_pos).mp h1)
    have hsub_len : φ₂ - φ₁ ≤ H₀ := by
      have h1 : φ₂ ≤ ((idx + 1 + k : ℤ) : ℝ) * H₀ := min_le_right _ _
      have h2 : ((idx + k : ℤ) : ℝ) * H₀ ≤ φ₁ := le_max_right _ _
      push_cast at h1 h2; linarith
    obtain ⟨c₁, c₂, hc₁, hc₂, hsum1, hsum2, hdecomp⟩ :=
      exists_subarc_coeffs B.hH0_pos B.hH0_lt_pi hφ₁_le hφ_le₂ hsub_len (hsc ▸ B.hsecant_ge)
    -- Bound `projDir φ₁ z` and `projDir φ₂ z` by `∑ t ∈ I, c t * (arcBoundPre arc (row t) k / S)`!
    have hpre_w0 : ∀ t, singleBound (row t) (mkWeights l h) k ≤ arcBoundPre arc (row t) k := fun t => by
      unfold arcBoundPre; rw [hw0]
      exact le_trans (by rw [maxInt_eq]; exact le_max_left _ _)
        (arcBoundInside_ge (row t) k arc.insideLo arc.insideLen _).1
    have hpre_w1 : ∀ t, singleBound (row t) (mkWeights r h) k ≤ arcBoundPre arc (row t) k := fun t => by
      unfold arcBoundPre; rw [hw1]
      exact le_trans (by rw [maxInt_eq]; exact le_max_right _ _)
        (arcBoundInside_ge (row t) k arc.insideLo arc.insideLen _).1
    have hpre_grid : ∀ (m : ℤ), cdiv l h ≤ m → m ≤ fdiv r h → ∀ t,
        getWrap (row t) (k + m) ≤ arcBoundPre arc (row t) k := by
      intro m hm1 hm2 t
      have hnhi : ¬ fdiv r h < cdiv l h := not_lt.mpr (hm1.trans hm2)
      set u := (m - cdiv l h).toNat
      have hu_lt : u < arc.insideLen := by rw [hlen]; simp only [hnhi, ↓reduceIte]; omega
      have hge := (arcBoundInside_ge (row t) k arc.insideLo arc.insideLen
        (maxInt (singleBound (row t) arc.w0 k) (singleBound (row t) arc.w1 k))).2 u hu_lt
      have heq' : k + arc.insideLo + Int.ofNat u = k + m := by
        have hu_eq : (u : ℤ) = m - cdiv l h := Int.toNat_of_nonneg (by omega)
        rw [hlo]; change k + cdiv l h + (u : ℤ) = k + m; omega
      rw [heq'] at hge
      exact hge
    have hp1 : projDir φ₁ z ≤ ∑ t ∈ I, c t * (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ)) := by
      rcases max_choice (((l + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) (((idx + k : ℤ) : ℝ) * H₀) with hm | hm
      · change projDir (max _ _) z ≤ _; rw [hm]
        refine (projDir_le_singleBound_combo B I c hc row hrow hz l k).trans ?_
        exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast hpre_w0 t) scaleS_pos.le) (hc t ht)
      · change projDir (max _ _) z ≤ _; rw [hm]
        have hlt_idx : (((l + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ ((idx + k : ℤ) : ℝ) * H₀ :=
          hm ▸ le_max_left _ _
        have hlo_idx : cdiv l h ≤ idx := by
          have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast B.hh_pos
          have hpiP : 0 < Real.pi / (halfTurnP : ℝ) := div_pos Real.pi_pos halfTurnP_pos
          dsimp [H₀] at hlt_idx; push_cast at hlt_idx
          have hfac : ((idx : ℝ) + (k : ℝ)) * ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) -
              ((l : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / (halfTurnP : ℝ) =
              ((idx : ℝ) * (h : ℝ) - (l : ℝ)) * (Real.pi / (halfTurnP : ℝ)) := by ring
          have hnn : 0 ≤ (idx : ℝ) * (h : ℝ) - (l : ℝ) :=
            nonneg_of_mul_nonneg_left (show 0 ≤ ((idx : ℝ) * (h : ℝ) - (l : ℝ)) * (Real.pi / (halfTurnP : ℝ)) by linarith) hpiP
          have h1 : (l : ℝ) / (h : ℝ) ≤ (idx : ℝ) := (div_le_iff₀ hhh).mpr (by linarith)
          have : (cdiv l h : ℝ) < (idx : ℝ) + 1 := by linarith [cdiv_lt_real_add_one l h B.hh_pos]
          have hZ : cdiv l h < idx + 1 := by exact_mod_cast this
          omega
        have hhi_idx : idx ≤ fdiv r h := by
          have h2 : ((idx + k : ℤ) : ℝ) * H₀ ≤ (((r + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) :=
            (show ((idx + k : ℤ) : ℝ) * H₀ ≤ φ by rw [← hm]; exact hφ₁_le).trans hφ2
          have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast B.hh_pos
          have hpiP : 0 < Real.pi / (halfTurnP : ℝ) := div_pos Real.pi_pos halfTurnP_pos
          dsimp [H₀] at h2; push_cast at h2
          have hfac : ((r : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / (halfTurnP : ℝ) -
              ((idx : ℝ) + (k : ℝ)) * ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) =
              ((r : ℝ) - (idx : ℝ) * (h : ℝ)) * (Real.pi / (halfTurnP : ℝ)) := by ring
          have hnn : 0 ≤ (r : ℝ) - (idx : ℝ) * (h : ℝ) :=
            nonneg_of_mul_nonneg_left (show 0 ≤ ((r : ℝ) - (idx : ℝ) * (h : ℝ)) * (Real.pi / (halfTurnP : ℝ)) by linarith) hpiP
          have h1 : (idx : ℝ) ≤ (r : ℝ) / (h : ℝ) := (le_div_iff₀ hhh).mpr (by linarith)
          have : (idx : ℝ) < (fdiv r h : ℝ) + 1 := by linarith [real_lt_fdiv_add_one r h B.hh_pos]
          have hZ : idx < fdiv r h + 1 := by exact_mod_cast this
          omega
        have hcomm : ((idx + k : ℤ) : ℝ) * H₀ = gridDir b (k + idx) := by
          unfold gridDir; dsimp [H₀, h]; push_cast; ring
        rw [hcomm]
        refine (projDir_combo_wrap B I c row hrow hz (k + idx)).trans ?_
        exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast hpre_grid idx hlo_idx hhi_idx t) scaleS_pos.le) (hc t ht)
    have hp2 : projDir φ₂ z ≤ ∑ t ∈ I, c t * (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ)) := by
      rcases min_choice (((r + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) (((idx + 1 + k : ℤ) : ℝ) * H₀) with hm | hm
      · change projDir (min _ _) z ≤ _; rw [hm]
        refine (projDir_le_singleBound_combo B I c hc row hrow hz r k).trans ?_
        exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast hpre_w1 t) scaleS_pos.le) (hc t ht)
      · change projDir (min _ _) z ≤ _; rw [hm]
        have hlo_idx1 : cdiv l h ≤ idx + 1 := by
          have h2 : (((l + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ ((idx + 1 + k : ℤ) : ℝ) * H₀ :=
            hφ1.trans (by rw [← hm]; exact hφ_le₂)
          have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast B.hh_pos
          have hpiP : 0 < Real.pi / (halfTurnP : ℝ) := div_pos Real.pi_pos halfTurnP_pos
          dsimp [H₀] at h2; push_cast at h2
          have hfac : ((idx : ℝ) + 1 + (k : ℝ)) * ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) -
              ((l : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / (halfTurnP : ℝ) =
              (((idx : ℝ) + 1) * (h : ℝ) - (l : ℝ)) * (Real.pi / (halfTurnP : ℝ)) := by ring
          have hnn : 0 ≤ ((idx : ℝ) + 1) * (h : ℝ) - (l : ℝ) :=
            nonneg_of_mul_nonneg_left (show 0 ≤ (((idx : ℝ) + 1) * (h : ℝ) - (l : ℝ)) * (Real.pi / (halfTurnP : ℝ)) by linarith) hpiP
          have h1 : (l : ℝ) / (h : ℝ) ≤ ((idx + 1 : ℤ) : ℝ) := by
            push_cast; exact (div_le_iff₀ hhh).mpr (by linarith)
          have : (cdiv l h : ℝ) < ((idx + 1 : ℤ) : ℝ) + 1 := by linarith [cdiv_lt_real_add_one l h B.hh_pos]
          have hZ : cdiv l h < idx + 1 + 1 := by exact_mod_cast this
          omega
        have hhi_idx1 : idx + 1 ≤ fdiv r h := by
          have h2 : ((idx + 1 + k : ℤ) : ℝ) * H₀ ≤ (((r + k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) :=
            hm ▸ min_le_left _ _
          have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast B.hh_pos
          have hpiP : 0 < Real.pi / (halfTurnP : ℝ) := div_pos Real.pi_pos halfTurnP_pos
          dsimp [H₀] at h2; push_cast at h2
          have hfac : ((r : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / (halfTurnP : ℝ) -
              ((idx : ℝ) + 1 + (k : ℝ)) * ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) =
              ((r : ℝ) - ((idx : ℝ) + 1) * (h : ℝ)) * (Real.pi / (halfTurnP : ℝ)) := by ring
          have hnn : 0 ≤ (r : ℝ) - ((idx : ℝ) + 1) * (h : ℝ) :=
            nonneg_of_mul_nonneg_left (show 0 ≤ ((r : ℝ) - ((idx : ℝ) + 1) * (h : ℝ)) * (Real.pi / (halfTurnP : ℝ)) by linarith) hpiP
          have h1 : ((idx + 1 : ℤ) : ℝ) ≤ (r : ℝ) / (h : ℝ) := by
            push_cast; exact (le_div_iff₀ hhh).mpr (by linarith)
          have : ((idx + 1 : ℤ) : ℝ) < (fdiv r h : ℝ) + 1 := by linarith [real_lt_fdiv_add_one r h B.hh_pos]
          have hZ : idx + 1 < fdiv r h + 1 := by exact_mod_cast this
          omega
        have hcomm : ((idx + 1 + k : ℤ) : ℝ) * H₀ = gridDir b (k + (idx + 1)) := by
          unfold gridDir; dsimp [H₀, h]; push_cast; ring
        rw [hcomm]
        refine (projDir_combo_wrap B I c row hrow hz (k + (idx + 1))).trans ?_
        exact Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by exact_mod_cast hpre_grid (idx + 1) hlo_idx1 hhi_idx1 t) scaleS_pos.le) (hc t ht)
    rw [hdecomp]
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hp1 hc₁) (mul_le_mul_of_nonneg_left hp2 hc₂)
    have hfac : c₁ * (∑ t ∈ I, c t * (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ))) +
        c₂ * (∑ t ∈ I, c t * (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ))) =
        ∑ t ∈ I, c t * ((c₁ + c₂) * (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ))) := by
      rw [← add_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => by ring
    refine hcomb.trans (hfac ▸ Finset.sum_le_sum fun t ht => ?_)
    apply mul_le_mul_of_nonneg_left _ (hc t ht)
    have hab : arcBound arc (row t) k =
        if arcBoundPre arc (row t) k > 0 then mulUp (arcBoundPre arc (row t) k) arc.scale
        else arcBoundPre arc (row t) k := by
      unfold arcBound arcBoundPre; simp only [seqInt_eq, hwt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hab]
    split_ifs with hv
    · have hvR : (0 : ℝ) ≤ ((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ) :=
        div_nonneg (by exact_mod_cast hv.le) scaleS_pos.le
      calc (c₁ + c₂) * (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ))
          ≤ ((arc.scale : ℝ) / (scaleS : ℝ)) * (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum2 hvR
        _ = (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ)) * ((arc.scale : ℝ) / (scaleS : ℝ)) := mul_comm _ _
        _ ≤ ((mulUp (arcBoundPre arc (row t) k) arc.scale : ℤ) : ℝ) / (scaleS : ℝ) :=
            mul_le_mulUp_real _ _
    · have hvR : ((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_lt.mp hv)) scaleS_pos.le
      calc (c₁ + c₂) * (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ))
          ≤ 1 * (((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ)) :=
            mul_le_mul_of_nonpos_right hsum1 hvR
        _ = ((arcBoundPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ) := one_mul _

/-- Helper: `arcSweep` entry is at least `arcBound` entry (every single term in `arcSweep` is
    `≥ scaleS *` the corresponding pre-scale `singleBound` / `getWrap`!). Wait: actually `arcSweep`
    is slightly TIGHTER than `arcBound` because `arcSweep` postpones dividing by `scaleS` until the end!
    So let's prove `projDir_le_arcSweep_combo` directly in the exact same 30-line pattern! -/
private def arcSweepPre (arc : ArcData) (row : List Int) (k : Nat) : Int :=
  let m := row.length
  let mI := Int.ofNat m
  let u0 := rotateList row (Int.emod arc.w0.idx mI).toNat
  let u1 := rotateList u0 1
  let v0 := rotateList row (Int.emod arc.w1.idx mI).toNat
  let v1 := rotateList v0 1
  let wu := combinePair u0 u1 arc.w0.aHi arc.w0.aLo arc.w0.bHi arc.w0.bLo
  let wv := combinePair v0 v1 arc.w1.aHi arc.w1.aLo arc.w1.bHi arc.w1.bLo
  let wInit := List.zipWith maxInt wu wv
  let wAll :=
    if arc.insideLen == 0 then wInit
    else List.zipWith (fun s t => maxInt s (t * scaleS)) wInit (windowMax row arc.insideLo arc.insideLen)
  wAll.getD k 0

private lemma combinePair_getD_eq (row : List Int) (hm : 0 < row.length) (w : InterpWeights)
    (k : ℕ) (hk : k < row.length) :
    let mI := Int.ofNat row.length
    let u0 := rotateList row (Int.emod w.idx mI).toNat
    let u1 := rotateList u0 1
    let x := getWrap row (w.idx + Int.ofNat k)
    let y := getWrap row (w.idx + Int.ofNat k + 1)
    (combinePair u0 u1 w.aHi w.aLo w.bHi w.bLo).getD k 0 =
      (if x ≥ 0 then w.aHi else w.aLo) * x + (if y ≥ 0 then w.bHi else w.bLo) * y := by
  dsimp only [combinePair]
  set s := (Int.emod w.idx (Int.ofNat row.length)).toNat
  set u0 := rotateList row s
  set u1 := rotateList u0 1
  have hu0_len : u0.length = row.length := rotateList_length row s
  have hu1_len : u1.length = row.length := by rw [rotateList_length, hu0_len]
  have hu0_k : u0.getD k 0 = getWrap row (w.idx + Int.ofNat k) := by
    rw [rotateList_getD row hm s k hk, getWrap_eq row hm]
    congr 1
    have hrlZ : (0 : ℤ) < (row.length : ℤ) := by exact_mod_cast hm
    have hs_eq : (s : ℤ) = w.idx % (row.length : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hrlZ.ne')
    have hcast : (((k + s) % row.length : ℕ) : ℤ) = ((w.idx + (k : ℤ)) % (row.length : ℤ)) := by
      rw [Int.natCast_emod, Int.natCast_add, hs_eq, Int.add_emod w.idx (k : ℤ),
        Int.add_emod (k : ℤ) (w.idx % _), Int.emod_emod]
      congr 1; ring
    have hnn : 0 ≤ (w.idx + (k : ℤ)) % (row.length : ℤ) := Int.emod_nonneg _ hrlZ.ne'
    have hcast2 : (((k + s) % row.length : ℕ) : ℤ) =
        (((w.idx + (k : ℤ)) % (row.length : ℤ)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]; exact hcast
    exact_mod_cast hcast2
  have hu1_k : u1.getD k 0 = getWrap row (w.idx + Int.ofNat k + 1) := by
    rw [rotateList_getD u0 (by omega) 1 k (by omega), hu0_len]
    rw [rotateList_getD row hm s ((k + 1) % row.length) (Nat.mod_lt _ hm), getWrap_eq row hm]
    congr 1
    have hrlZ : (0 : ℤ) < (row.length : ℤ) := by exact_mod_cast hm
    have hs_eq : (s : ℤ) = w.idx % (row.length : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hrlZ.ne')
    have hcast : ((((k + 1) % row.length + s) % row.length : ℕ) : ℤ) =
        ((w.idx + (k : ℤ) + 1) % (row.length : ℤ)) := by
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod, Int.natCast_add, hs_eq]
      simp only [Nat.cast_one]
      rw [← Int.add_emod ((k : ℤ) + 1) w.idx]
      congr 1; ring
    have hnn : 0 ≤ (w.idx + (k : ℤ) + 1) % (row.length : ℤ) := Int.emod_nonneg _ hrlZ.ne'
    have hcast2 : ((((k + 1) % row.length + s) % row.length : ℕ) : ℤ) =
        (((w.idx + (k : ℤ) + 1) % (row.length : ℤ)).toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]; exact hcast
    exact_mod_cast hcast2
  have hlt0 : k < u0.length := by omega
  have hlt1 : k < u1.length := by omega
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    List.getElem?_eq_getElem hlt0, List.getElem?_eq_getElem hlt1, Option.getD_some]
  have hx : u0[k]'hlt0 = getWrap row (w.idx + Int.ofNat k) := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt0] using hu0_k
  have hy : u1[k]'hlt1 = getWrap row (w.idx + Int.ofNat k + 1) := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1] using hu1_k
  rw [hx, hy]

/-- Convex-combination `arcSweep` soundness for any `k < m` and `φ ∈ [(l + k*h)π/P, (r + k*h)π/P]`. -/
lemma projDir_le_arcSweep_combo {b : BinSpec} (B : BinData b) {ι : Type*} (I : Finset ι)
    (c : ι → ℝ) (hc : ∀ t ∈ I, 0 ≤ c t)
    (row : ι → List Int) (hrow : ∀ t ∈ I, (row t).length = b.m)
    (l r : ℤ) (_hlr : l ≤ r)
    {z : ℂ} (hz : ∀ idx : ℕ, idx < b.m →
      projDir (gridDir b idx) z ≤ ∑ t ∈ I, c t * (((row t).getD idx 0 : ℝ) / (scaleS : ℝ)))
    (k : ℕ) (hk : k < b.m) (φ : ℝ)
    (hφ1 : (((l + Int.ofNat k * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ φ)
    (hφ2 : φ ≤ (((r + Int.ofNat k * gridStep b : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ))) :
    projDir φ z ≤
      ∑ t ∈ I, c t * ((((arcSweep (mkArc b.m l r) (row t)).getD k 0 : ℤ) : ℝ) / (scaleS : ℝ)) := by
  set h := gridStep b
  set arc := mkArc b.m l r
  have hS := scaleS_pos
  have hS2 : (0 : ℝ) < (scaleS : ℝ) * (scaleS : ℝ) := mul_pos hS hS
  have harc_fields :
      arc.w0 = mkWeights l h ∧ arc.w1 = mkWeights r h ∧
      arc.insideLo = cdiv l h ∧
      arc.insideLen = (if fdiv r h < cdiv l h then 0 else (fdiv r h - cdiv l h + 1).toNat) ∧
      arc.scale = binSecant b := by
    have harc_eq : arc = {
      scale := binSecant b
      w0 := mkWeights l h
      w1 := mkWeights r h
      insideLo := cdiv l h
      insideLen := if fdiv r h < cdiv l h then 0 else (fdiv r h - cdiv l h + 1).toNat
      wide := decide (l < r) } := by
      dsimp only [arc, mkArc, h, gridStep, binSecant]; simp only [seqInt_eq]; rfl
    rw [harc_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hw0, hw1, hlo, hlen, hsc⟩ := harc_fields
  set H₀ := (h : ℝ) * Real.pi / (halfTurnP : ℝ)
  set α := φ / H₀ - (k : ℝ)
  set idx := ⌊α⌋
  set φ₁ := max (((l + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) (((idx + Int.ofNat k : ℤ) : ℝ) * H₀)
  set φ₂ := min (((r + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) (((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀)
  have hφ₁_le : φ₁ ≤ φ := by
    apply max_le hφ1
    have hfl : (idx : ℝ) ≤ φ / H₀ - (k : ℝ) := Int.floor_le α
    have h1 : ((idx + Int.ofNat k : ℤ) : ℝ) ≤ φ / H₀ := by
      simp only [Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]; linarith
    exact (le_div_iff₀ B.hH0_pos).mp h1
  have hφ_le₂ : φ ≤ φ₂ := by
    apply le_min hφ2
    have hfl : φ / H₀ - (k : ℝ) < (idx : ℝ) + 1 := Int.lt_floor_add_one α
    have h1 : φ / H₀ < ((idx + 1 + Int.ofNat k : ℤ) : ℝ) := by
      simp only [Int.cast_add, Int.cast_one, Int.ofNat_eq_natCast, Int.cast_natCast]; linarith
    exact le_of_lt ((div_lt_iff₀ B.hH0_pos).mp h1)
  have hsub_len : φ₂ - φ₁ ≤ H₀ := by
    have h1 : φ₂ ≤ ((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀ := min_le_right _ _
    have h2 : ((idx + Int.ofNat k : ℤ) : ℝ) * H₀ ≤ φ₁ := le_max_right _ _
    simp only [Int.cast_add, Int.cast_one, Int.ofNat_eq_natCast, Int.cast_natCast] at h1 h2; linarith
  obtain ⟨c₁, c₂, hc₁, hc₂, hsum1, hsum2, hdecomp⟩ :=
    exists_subarc_coeffs B.hH0_pos B.hH0_lt_pi hφ₁_le hφ_le₂ hsub_len (hsc ▸ B.hsecant_ge)
  -- Helper: endpoint interpolation bounded by `arcSweepPre / S^2`
  have hend_bound : ∀ (ang : ℤ) (w : InterpWeights), w = mkWeights ang h →
      (∀ t ∈ I, (combinePair (rotateList (row t) (Int.emod w.idx (Int.ofNat (row t).length)).toNat)
        (rotateList (rotateList (row t) (Int.emod w.idx (Int.ofNat (row t).length)).toNat) 1)
        w.aHi w.aLo w.bHi w.bLo).getD k 0 ≤ arcSweepPre arc (row t) k) →
      projDir (((ang + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) z ≤
        ∑ t ∈ I, c t * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ))) := by
    intro ang w hw hdom
    set i := fdiv ang h
    set j := Int.emod ang h
    obtain ⟨hwidx, ha0, hb0, ⟨haLo, haHi⟩, ⟨hbLo, hbHi⟩⟩ := mkWeights_bounds ang h B.hh_pos B.hh_lt_quarter B.hdenHi
    rw [← hw] at hwidx haLo haHi hbLo hbHi
    have hij : ang = i * h + j := by
      have h1 := Int.ediv_mul_add_emod ang h
      change ang = ang / h * h + ang % h; linarith
    have hsinH : Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi B.hH0_pos B.hH0_lt_pi).ne'
    have hang : (((ang + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) =
        gridDir b (w.idx + Int.ofNat k) + ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
      unfold gridDir
      conv_lhs => rw [hij]
      rw [hwidx]; dsimp [i, h]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]; ring
    have hang2 : gridDir b (w.idx + Int.ofNat k) + ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) =
        gridDir b (w.idx + Int.ofNat k + 1) := by
      unfold gridDir; dsimp [h]; push_cast; ring
    have hdiff : ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) - ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) =
        (((h - j : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := by push_cast; ring
    rw [hang, projDir_interp _ _ _ hsinH, hang2, hdiff]
    have hg1 := projDir_combo_wrap B I c row hrow hz (w.idx + Int.ofNat k)
    have hg2 := projDir_combo_wrap B I c row hrow hz (w.idx + Int.ofNat k + 1)
    have hadd := add_le_add (mul_le_mul_of_nonneg_left hg1 ha0) (mul_le_mul_of_nonneg_left hg2 hb0)
    refine hadd.trans ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    have hrt : (row t).length = b.m := hrow t ht
    have hrt0 : 0 < (row t).length := by omega
    have hcp := combinePair_getD_eq (row t) hrt0 w k (by omega)
    have hdom_t := hdom t ht
    rw [hcp] at hdom_t
    set x := getWrap (row t) (w.idx + Int.ofNat k)
    set y := getWrap (row t) (w.idx + Int.ofNat k + 1)
    set cx := if x ≥ 0 then w.aHi else w.aLo
    set cy := if y ≥ 0 then w.bHi else w.bLo
    have hx : (Real.sin (((h - j : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) /
          Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ))) * ((x : ℝ) / (scaleS : ℝ)) ≤
        ((cx : ℝ) / (scaleS : ℝ)) * ((x : ℝ) / (scaleS : ℝ)) := by
      dsimp [cx]; split_ifs with hx0
      · exact mul_le_mul_of_nonneg_right haHi (div_nonneg (by exact_mod_cast hx0) hS.le)
      · exact mul_le_mul_of_nonpos_right haLo
          (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hx0))) hS.le)
    have hy : (Real.sin ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) /
          Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ))) * ((y : ℝ) / (scaleS : ℝ)) ≤
        ((cy : ℝ) / (scaleS : ℝ)) * ((y : ℝ) / (scaleS : ℝ)) := by
      dsimp [cy]; split_ifs with hy0
      · exact mul_le_mul_of_nonneg_right hbHi (div_nonneg (by exact_mod_cast hy0) hS.le)
      · exact mul_le_mul_of_nonpos_right hbLo
          (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hy0))) hS.le)
    have hcomb_t : (Real.sin (((h - j : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) /
          Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ))) * ((x : ℝ) / (scaleS : ℝ)) +
        (Real.sin ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) /
          Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ))) * ((y : ℝ) / (scaleS : ℝ)) ≤
        ((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)) := by
      calc _ ≤ ((cx : ℝ) / (scaleS : ℝ)) * ((x : ℝ) / (scaleS : ℝ)) +
              ((cy : ℝ) / (scaleS : ℝ)) * ((y : ℝ) / (scaleS : ℝ)) := add_le_add hx hy
        _ = (((cx * x + cy * y : ℤ) : ℝ)) / ((scaleS : ℝ) * (scaleS : ℝ)) := by push_cast; ring
        _ ≤ ((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hdom_t) hS2.le
    convert mul_le_mul_of_nonneg_left hcomb_t (hc t ht) using 1
    ring
  -- Domination of `wu`, `wv`, and `windowMax` by `arcSweepPre`
  have hdom_u : ∀ t ∈ I, (combinePair (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat)
      (rotateList (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat) 1)
      arc.w0.aHi arc.w0.aLo arc.w0.bHi arc.w0.bLo).getD k 0 ≤ arcSweepPre arc (row t) k := by
    intro t ht
    have hrt : (row t).length = b.m := hrow t ht
    have hrt0 : 0 < (row t).length := by omega
    unfold arcSweepPre; dsimp only
    set cu := combinePair (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat)
        (rotateList (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat) 1)
        arc.w0.aHi arc.w0.aLo arc.w0.bHi arc.w0.bLo
    set cv := combinePair (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat)
        (rotateList (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat) 1)
        arc.w1.aHi arc.w1.aLo arc.w1.bHi arc.w1.bLo
    have hlen_u : cu.length = (row t).length := by dsimp [cu]; simp [combinePair, rotateList_length]
    have hlen_v : cv.length = (row t).length := by dsimp [cv]; simp [combinePair, rotateList_length]
    have hku : k < cu.length := by omega
    have hkv : k < cv.length := by omega
    have hk_init : k < (List.zipWith maxInt cu cv).length := by
      simp only [List.length_zipWith]; omega
    have hwu_le : cu.getD k 0 ≤ (List.zipWith maxInt cu cv).getD k 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem hku, List.getElem?_eq_getElem hkv, Option.getD_some, maxInt_eq]
      exact le_max_left _ _
    split_ifs with h0
    · exact hwu_le
    · have hlen0 : 0 < arc.insideLen := Nat.pos_of_ne_zero (by simpa using h0)
      have hwm := (windowMax_spec (row t) arc.insideLo arc.insideLen hrt0 hlen0).1
      have hkwm : k < (windowMax (row t) arc.insideLo arc.insideLen).length := by omega
      refine hwu_le.trans ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem hk_init, List.getElem?_eq_getElem hkwm, Option.getD_some, maxInt_eq]
      exact le_max_left _ _
  have hdom_v : ∀ t ∈ I, (combinePair (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat)
      (rotateList (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat) 1)
      arc.w1.aHi arc.w1.aLo arc.w1.bHi arc.w1.bLo).getD k 0 ≤ arcSweepPre arc (row t) k := by
    intro t ht
    have hrt : (row t).length = b.m := hrow t ht
    have hrt0 : 0 < (row t).length := by omega
    unfold arcSweepPre; dsimp only
    set cu := combinePair (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat)
        (rotateList (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat) 1)
        arc.w0.aHi arc.w0.aLo arc.w0.bHi arc.w0.bLo
    set cv := combinePair (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat)
        (rotateList (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat) 1)
        arc.w1.aHi arc.w1.aLo arc.w1.bHi arc.w1.bLo
    have hlen_u : cu.length = (row t).length := by dsimp [cu]; simp [combinePair, rotateList_length]
    have hlen_v : cv.length = (row t).length := by dsimp [cv]; simp [combinePair, rotateList_length]
    have hku : k < cu.length := by omega
    have hkv : k < cv.length := by omega
    have hk_init : k < (List.zipWith maxInt cu cv).length := by
      simp only [List.length_zipWith]; omega
    have hwv_le : cv.getD k 0 ≤ (List.zipWith maxInt cu cv).getD k 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem hku, List.getElem?_eq_getElem hkv, Option.getD_some, maxInt_eq]
      exact le_max_right _ _
    split_ifs with h0
    · exact hwv_le
    · have hlen0 : 0 < arc.insideLen := Nat.pos_of_ne_zero (by simpa using h0)
      have hwm := (windowMax_spec (row t) arc.insideLo arc.insideLen hrt0 hlen0).1
      have hkwm : k < (windowMax (row t) arc.insideLo arc.insideLen).length := by omega
      refine hwv_le.trans ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem hk_init, List.getElem?_eq_getElem hkwm, Option.getD_some, maxInt_eq]
      exact le_max_left _ _
  have hdom_grid : ∀ m : ℤ, cdiv l h ≤ m → m ≤ fdiv r h → ∀ t ∈ I,
      getWrap (row t) (Int.ofNat k + m) * scaleS ≤ arcSweepPre arc (row t) k := by
    intro m hm1 hm2 t ht
    have hrt : (row t).length = b.m := hrow t ht
    have hrt0 : 0 < (row t).length := by omega
    have hnhi : ¬ fdiv r h < cdiv l h := not_lt.mpr (hm1.trans hm2)
    have hlen0 : 0 < arc.insideLen := by rw [hlen]; simp only [hnhi, ↓reduceIte]; omega
    have hne0 : (arc.insideLen == 0) = false := by simp [Nat.ne_of_gt hlen0]
    have hwm := windowMax_spec (row t) arc.insideLo arc.insideLen hrt0 hlen0
    set u := (m - cdiv l h).toNat
    have hu_lt : u < arc.insideLen := by rw [hlen]; simp only [hnhi, ↓reduceIte]; omega
    have hstep := hwm.2 k (by omega) u hu_lt
    have heq' : Int.ofNat k + arc.insideLo + Int.ofNat u = Int.ofNat k + m := by
      have hu_eq : (u : ℤ) = m - cdiv l h := Int.toNat_of_nonneg (by omega)
      rw [hlo]; change (k : ℤ) + cdiv l h + (u : ℤ) = (k : ℤ) + m; omega
    rw [heq'] at hstep
    have hwm_k : k < (windowMax (row t) arc.insideLo arc.insideLen).length := by rw [hwm.1]; omega
    have hstep' : getWrap (row t) (Int.ofNat k + m) * scaleS ≤
        (windowMax (row t) arc.insideLo arc.insideLen)[k]'hwm_k * scaleS := by
      have h1 := mul_le_mul_of_nonneg_right hstep (by decide : (0 : ℤ) ≤ scaleS)
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hwm_k] using h1
    unfold arcSweepPre; dsimp only; rw [hne0]
    set cu := combinePair (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat)
        (rotateList (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat) 1)
        arc.w0.aHi arc.w0.aLo arc.w0.bHi arc.w0.bLo
    set cv := combinePair (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat)
        (rotateList (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat) 1)
        arc.w1.aHi arc.w1.aLo arc.w1.bHi arc.w1.bLo
    have hlen_u : cu.length = (row t).length := by dsimp [cu]; simp [combinePair, rotateList_length]
    have hlen_v : cv.length = (row t).length := by dsimp [cv]; simp [combinePair, rotateList_length]
    have hk_init : k < (List.zipWith maxInt cu cv).length := by
      simp only [List.length_zipWith]; omega
    simp only [Bool.false_eq_true, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_eq_getElem hk_init, List.getElem?_eq_getElem hwm_k, Option.getD_some, maxInt_eq]
    exact hstep'.trans (le_max_right _ _)
  have hp1 : projDir φ₁ z ≤ ∑ t ∈ I, c t * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ))) := by
    rcases max_choice (((l + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) (((idx + Int.ofNat k : ℤ) : ℝ) * H₀) with hm | hm
    · change projDir (max _ _) z ≤ _; rw [hm]
      exact hend_bound l arc.w0 hw0 hdom_u
    · change projDir (max _ _) z ≤ _; rw [hm]
      have hlt_idx : (((l + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ ((idx + Int.ofNat k : ℤ) : ℝ) * H₀ :=
        hm ▸ le_max_left _ _
      have hlo_idx : cdiv l h ≤ idx := by
        have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast B.hh_pos
        have hpiP : 0 < Real.pi / (halfTurnP : ℝ) := div_pos Real.pi_pos halfTurnP_pos
        dsimp [H₀] at hlt_idx
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at hlt_idx
        have hfac : ((idx : ℝ) + (k : ℝ)) * ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) -
            ((l : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / (halfTurnP : ℝ) =
            ((idx : ℝ) * (h : ℝ) - (l : ℝ)) * (Real.pi / (halfTurnP : ℝ)) := by ring
        have hnn : 0 ≤ (idx : ℝ) * (h : ℝ) - (l : ℝ) :=
          nonneg_of_mul_nonneg_left (show 0 ≤ ((idx : ℝ) * (h : ℝ) - (l : ℝ)) * (Real.pi / (halfTurnP : ℝ)) by linarith) hpiP
        have h1 : (l : ℝ) / (h : ℝ) ≤ (idx : ℝ) := (div_le_iff₀ hhh).mpr (by linarith)
        have : (cdiv l h : ℝ) < (idx : ℝ) + 1 := by linarith [cdiv_lt_real_add_one l h B.hh_pos]
        have hZ : cdiv l h < idx + 1 := by exact_mod_cast this
        omega
      have hhi_idx : idx ≤ fdiv r h := by
        have h2 : ((idx + Int.ofNat k : ℤ) : ℝ) * H₀ ≤ (((r + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) :=
          (show ((idx + Int.ofNat k : ℤ) : ℝ) * H₀ ≤ φ by rw [← hm]; exact hφ₁_le).trans hφ2
        have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast B.hh_pos
        have hpiP : 0 < Real.pi / (halfTurnP : ℝ) := div_pos Real.pi_pos halfTurnP_pos
        dsimp [H₀] at h2
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast] at h2
        have hfac : ((r : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / (halfTurnP : ℝ) -
            ((idx : ℝ) + (k : ℝ)) * ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) =
            ((r : ℝ) - (idx : ℝ) * (h : ℝ)) * (Real.pi / (halfTurnP : ℝ)) := by ring
        have hnn : 0 ≤ (r : ℝ) - (idx : ℝ) * (h : ℝ) :=
          nonneg_of_mul_nonneg_left (show 0 ≤ ((r : ℝ) - (idx : ℝ) * (h : ℝ)) * (Real.pi / (halfTurnP : ℝ)) by linarith) hpiP
        have h1 : (idx : ℝ) ≤ (r : ℝ) / (h : ℝ) := (le_div_iff₀ hhh).mpr (by linarith)
        have : (idx : ℝ) < (fdiv r h : ℝ) + 1 := by linarith [real_lt_fdiv_add_one r h B.hh_pos]
        have hZ : idx < fdiv r h + 1 := by exact_mod_cast this
        omega
      have hcomm : ((idx + Int.ofNat k : ℤ) : ℝ) * H₀ = gridDir b (Int.ofNat k + idx) := by
        unfold gridDir; dsimp [H₀, h]; push_cast; ring
      rw [hcomm]
      refine (projDir_combo_wrap B I c row hrow hz (Int.ofNat k + idx)).trans ?_
      refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hc t ht)
      have hst := hdom_grid idx hlo_idx hhi_idx t ht
      rw [div_le_div_iff₀ hS hS2]
      have hstR : ((getWrap (row t) (Int.ofNat k + idx) * scaleS : ℤ) : ℝ) ≤ (arcSweepPre arc (row t) k : ℝ) := by
        exact_mod_cast hst
      push_cast at hstR; nlinarith
  have hp2 : projDir φ₂ z ≤ ∑ t ∈ I, c t * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ))) := by
    rcases min_choice (((r + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) (((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀) with hm | hm
    · change projDir (min _ _) z ≤ _; rw [hm]
      exact hend_bound r arc.w1 hw1 hdom_v
    · change projDir (min _ _) z ≤ _; rw [hm]
      have hlo_idx1 : cdiv l h ≤ idx + 1 := by
        have h2 : (((l + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) ≤ ((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀ :=
          hφ1.trans (by rw [← hm]; exact hφ_le₂)
        have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast B.hh_pos
        have hpiP : 0 < Real.pi / (halfTurnP : ℝ) := div_pos Real.pi_pos halfTurnP_pos
        dsimp [H₀] at h2
        simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast] at h2
        have hfac : ((idx : ℝ) + 1 + (k : ℝ)) * ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) -
            ((l : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / (halfTurnP : ℝ) =
            (((idx : ℝ) + 1) * (h : ℝ) - (l : ℝ)) * (Real.pi / (halfTurnP : ℝ)) := by ring
        have hnn : 0 ≤ ((idx : ℝ) + 1) * (h : ℝ) - (l : ℝ) :=
          nonneg_of_mul_nonneg_left (show 0 ≤ (((idx : ℝ) + 1) * (h : ℝ) - (l : ℝ)) * (Real.pi / (halfTurnP : ℝ)) by linarith) hpiP
        have h1 : (l : ℝ) / (h : ℝ) ≤ ((idx + 1 : ℤ) : ℝ) := by
          push_cast; exact (div_le_iff₀ hhh).mpr (by linarith)
        have : (cdiv l h : ℝ) < ((idx + 1 : ℤ) : ℝ) + 1 := by linarith [cdiv_lt_real_add_one l h B.hh_pos]
        have hZ : cdiv l h < idx + 1 + 1 := by exact_mod_cast this
        omega
      have hhi_idx1 : idx + 1 ≤ fdiv r h := by
        have h2 : ((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀ ≤ (((r + Int.ofNat k * h : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) :=
          hm ▸ min_le_left _ _
        have hhh : (0 : ℝ) < (h : ℝ) := by exact_mod_cast B.hh_pos
        have hpiP : 0 < Real.pi / (halfTurnP : ℝ) := div_pos Real.pi_pos halfTurnP_pos
        dsimp [H₀] at h2
        simp only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast] at h2
        have hfac : ((r : ℝ) + (k : ℝ) * (h : ℝ)) * Real.pi / (halfTurnP : ℝ) -
            ((idx : ℝ) + 1 + (k : ℝ)) * ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) =
            ((r : ℝ) - ((idx : ℝ) + 1) * (h : ℝ)) * (Real.pi / (halfTurnP : ℝ)) := by ring
        have hnn : 0 ≤ (r : ℝ) - ((idx : ℝ) + 1) * (h : ℝ) :=
          nonneg_of_mul_nonneg_left (show 0 ≤ ((r : ℝ) - ((idx : ℝ) + 1) * (h : ℝ)) * (Real.pi / (halfTurnP : ℝ)) by linarith) hpiP
        have h1 : ((idx + 1 : ℤ) : ℝ) ≤ (r : ℝ) / (h : ℝ) := by
          push_cast; exact (le_div_iff₀ hhh).mpr (by linarith)
        have : ((idx + 1 : ℤ) : ℝ) < (fdiv r h : ℝ) + 1 := by linarith [real_lt_fdiv_add_one r h B.hh_pos]
        have hZ : idx + 1 < fdiv r h + 1 := by exact_mod_cast this
        omega
      have hcomm : ((idx + 1 + Int.ofNat k : ℤ) : ℝ) * H₀ = gridDir b (Int.ofNat k + (idx + 1)) := by
        unfold gridDir; dsimp [H₀, h]; push_cast; ring
      rw [hcomm]
      refine (projDir_combo_wrap B I c row hrow hz (Int.ofNat k + (idx + 1))).trans ?_
      refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (hc t ht)
      have hst := hdom_grid (idx + 1) hlo_idx1 hhi_idx1 t ht
      rw [div_le_div_iff₀ hS hS2]
      have hstR : ((getWrap (row t) (Int.ofNat k + (idx + 1)) * scaleS : ℤ) : ℝ) ≤ (arcSweepPre arc (row t) k : ℝ) := by
        exact_mod_cast hst
      push_cast at hstR; nlinarith
  rw [hdecomp]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hp1 hc₁) (mul_le_mul_of_nonneg_left hp2 hc₂)
  have hfac : c₁ * (∑ t ∈ I, c t * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)))) +
      c₂ * (∑ t ∈ I, c t * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)))) =
      ∑ t ∈ I, c t * ((c₁ + c₂) * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)))) := by
    rw [← add_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  refine hcomb.trans (hfac ▸ Finset.sum_le_sum fun t ht => ?_)
  apply mul_le_mul_of_nonneg_left _ (hc t ht)
  have hrt : (row t).length = b.m := hrow t ht
  have hne : ((row t).length == 0) = false := by simp [show (row t).length ≠ 0 by have := B.hm_pos; omega]
  have hget : (arcSweep arc (row t)).getD k 0 =
      let v := arcSweepPre arc (row t) k
      if v > 0 then cdiv (v * arc.scale) (scaleS * scaleS) else cdiv v scaleS := by
    unfold arcSweep arcSweepPre
    simp only [hne, Bool.false_eq_true, ↓reduceIte, seqInt_eq]
    set wAll := if arc.insideLen == 0 then
        List.zipWith maxInt
          (combinePair (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat)
            (rotateList (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat) 1)
            arc.w0.aHi arc.w0.aLo arc.w0.bHi arc.w0.bLo)
          (combinePair (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat)
            (rotateList (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat) 1)
            arc.w1.aHi arc.w1.aLo arc.w1.bHi arc.w1.bLo)
      else List.zipWith (fun s u => maxInt s (u * scaleS))
        (List.zipWith maxInt
          (combinePair (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat)
            (rotateList (rotateList (row t) (Int.emod arc.w0.idx (Int.ofNat (row t).length)).toNat) 1)
            arc.w0.aHi arc.w0.aLo arc.w0.bHi arc.w0.bLo)
          (combinePair (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat)
            (rotateList (rotateList (row t) (Int.emod arc.w1.idx (Int.ofNat (row t).length)).toNat) 1)
            arc.w1.aHi arc.w1.aLo arc.w1.bHi arc.w1.bLo))
        (windowMax (row t) arc.insideLo arc.insideLen)
    have hlen_w : wAll.length = (row t).length := by
      dsimp only [wAll]
      split_ifs with h0
      · simp [List.length_zipWith, combinePair, rotateList_length]
      · have hlen0 : 0 < arc.insideLen := Nat.pos_of_ne_zero (by simpa using h0)
        have hwm := (windowMax_spec (row t) arc.insideLo arc.insideLen (by omega) hlen0).1
        simp [List.length_zipWith, combinePair, rotateList_length, hwm]
    have hki : k < wAll.length := by rw [hlen_w]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hki,
      Option.map_some, Option.getD_some]
  rw [hget]; dsimp only
  split_ifs with hv
  · have hvR : (0 : ℝ) ≤ ((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)) :=
      div_nonneg (by exact_mod_cast hv.le) hS2.le
    have hcd := real_le_cdiv (arcSweepPre arc (row t) k * arc.scale) (scaleS * scaleS) (by decide)
    push_cast at hcd
    calc (c₁ + c₂) * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)))
        ≤ ((arc.scale : ℝ) / (scaleS : ℝ)) * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ))) :=
          mul_le_mul_of_nonneg_right hsum2 hvR
      _ = (((arcSweepPre arc (row t) k : ℤ) : ℝ) * (arc.scale : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ))) / (scaleS : ℝ) := by ring
      _ ≤ ((cdiv (arcSweepPre arc (row t) k * arc.scale) (scaleS * scaleS) : ℤ) : ℝ) / (scaleS : ℝ) :=
          div_le_div_of_nonneg_right hcd hS.le
  · have hvR : ((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_lt.mp hv)) hS2.le
    have hcd := real_le_cdiv (arcSweepPre arc (row t) k) scaleS (by decide)
    calc (c₁ + c₂) * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ)))
        ≤ 1 * (((arcSweepPre arc (row t) k : ℤ) : ℝ) / ((scaleS : ℝ) * (scaleS : ℝ))) :=
          mul_le_mul_of_nonpos_right hsum1 hvR
      _ = (((arcSweepPre arc (row t) k : ℤ) : ℝ) / (scaleS : ℝ)) / (scaleS : ℝ) := by ring
      _ ≤ ((cdiv (arcSweepPre arc (row t) k) scaleS : ℤ) : ℝ) / (scaleS : ℝ) :=
          div_le_div_of_nonneg_right hcd hS.le

/-! ## Exact-intercept modulus and sector-ray bounds (Section 6, `tail`, `pos`, `low`, `high`) -/

/-- Exact-intercept secant modulus bound (paper.tex line 294-296):
    if `∀ k < m, projDir (gridDir b k) w ≤ (1 - λ) * cos(gridDir b k) + λ * ((row[k] : ℝ) / S)`
    with `λ ∈ [0, 1]`, then `‖w‖ ≤ (1 - λ) + λ * max 0 ((mulUp (listMax row) (binSecant b)) / S)`. -/
lemma norm_le_of_exact_intercept_chord {b : BinSpec} (B : BinData b)
    (row : List Int) (hrow : row.length = b.m)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) {w : ℂ}
    (hw : ∀ k : ℕ, k < b.m →
      projDir (gridDir b k) w ≤ (1 - lam) * Real.cos (gridDir b k) + lam * ((row.getD k 0 : ℝ) / (scaleS : ℝ))) :
    ‖w‖ ≤ (1 - lam) + lam * max 0 (((mulUp (listMax row) (binSecant b) : ℤ) : ℝ) / (scaleS : ℝ)) := by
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
  -- Exact identity `c₁ * cos φ₁ + c₂ * cos φ₂ = cos φ` via `hdecomp 1`!
  have hcos_id : c₁ * Real.cos φ₁ + c₂ * Real.cos φ₂ = Real.cos φ := by
    have h1' := hdecomp 1
    simpa [projDir_one] using h1'.symm
  -- Wrap `hw` to all integer indices `t : ℤ`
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
  have hp1 := hgrid idx
  have hp2 := hgrid (idx + 1)
  rw [hdecomp]
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left hp1 hc₁) (mul_le_mul_of_nonneg_left hp2 hc₂)
  have hre : c₁ * ((1 - lam) * Real.cos φ₁ + lam * ((listMax row : ℝ) / (scaleS : ℝ))) +
      c₂ * ((1 - lam) * Real.cos φ₂ + lam * ((listMax row : ℝ) / (scaleS : ℝ))) =
      (1 - lam) * (c₁ * Real.cos φ₁ + c₂ * Real.cos φ₂) +
      lam * ((c₁ + c₂) * ((listMax row : ℝ) / (scaleS : ℝ))) := by ring
  rw [hre, hcos_id] at hcomb
  have hcos_le1 : (1 - lam) * Real.cos φ ≤ 1 - lam := by
    nlinarith [Real.cos_le_one φ, hlam1]
  have htail_le : (c₁ + c₂) * ((listMax row : ℝ) / (scaleS : ℝ)) ≤
      max 0 (((mulUp (listMax row) (binSecant b) : ℤ) : ℝ) / (scaleS : ℝ)) := by
    by_cases hpos : (0 : ℤ) ≤ listMax row
    · have hnn : (0 : ℝ) ≤ (listMax row : ℝ) / (scaleS : ℝ) :=
        div_nonneg (by exact_mod_cast hpos) scaleS_pos.le
      calc (c₁ + c₂) * ((listMax row : ℝ) / (scaleS : ℝ))
          ≤ ((binSecant b : ℝ) / (scaleS : ℝ)) * ((listMax row : ℝ) / (scaleS : ℝ)) :=
            mul_le_mul_of_nonneg_right hsum2 hnn
        _ = ((listMax row : ℝ) / (scaleS : ℝ)) * ((binSecant b : ℝ) / (scaleS : ℝ)) := mul_comm _ _
        _ ≤ ((mulUp (listMax row) (binSecant b) : ℤ) : ℝ) / (scaleS : ℝ) := mul_le_mulUp_real _ _
        _ ≤ max 0 _ := le_max_right _ _
    · have hnp : (listMax row : ℝ) / (scaleS : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (le_of_lt (not_le.mp hpos))) scaleS_pos.le
      calc (c₁ + c₂) * ((listMax row : ℝ) / (scaleS : ℝ))
          ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hnp
        _ ≤ max 0 _ := le_max_left _ _
  linarith [mul_le_mul_of_nonneg_left htail_le hlam0]

/-- Exact-intercept ray projection bound (`low` and `high`):
    if `∀ k < m, projDir (gridDir b k) w ≤ (1 - lam) * cos(gridDir b k) + lam * ((row[k] : ℝ) / S)`,
    then `projDir (ang * π / P) w ≤ (1 - lam) * cos(ang * π / P) + lam * ((projectRow row ang : ℝ) / S)`. -/
lemma projDir_le_exact_intercept_projectRow {b : BinSpec} (B : BinData b)
    (row : List Int) (hrow : row.length = b.m)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (_hlam1 : lam ≤ 1) {w : ℂ}
    (hw : ∀ k : ℕ, k < b.m →
      projDir (gridDir b k) w ≤ (1 - lam) * Real.cos (gridDir b k) + lam * ((row.getD k 0 : ℝ) / (scaleS : ℝ)))
    (ang : ℤ) :
    projDir (binAngle ang) w ≤
      (1 - lam) * Real.cos (binAngle ang) + lam * (((projectRow row ang : ℤ) : ℝ) / (scaleS : ℝ)) := by
  set h := gridStep b
  set wt := mkWeights ang h
  set i := fdiv ang h
  set j := Int.emod ang h
  obtain ⟨hwidx, hc1_0, hc2_0, _, _⟩ := mkWeights_bounds ang h B.hh_pos B.hh_lt_quarter B.hdenHi
  have hij : ang = i * h + j := by
    have h1 := Int.ediv_mul_add_emod ang h
    change ang = ang / h * h + ang % h; linarith
  have hsinH : Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi B.hH0_pos B.hH0_lt_pi).ne'
  have hang : binAngle ang = gridDir b wt.idx + ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) := by
    have hwidx' : wt.idx = i := hwidx
    unfold binAngle gridDir
    conv_lhs => rw [hij]
    rw [hwidx']; dsimp [i, h]; push_cast; ring
  have hang2 : gridDir b wt.idx + ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) = gridDir b (wt.idx + 1) := by
    unfold gridDir; dsimp [h]; push_cast; ring
  have hdiff : ((h : ℝ) * Real.pi / (halfTurnP : ℝ)) - ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) =
      (((h - j : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) := by push_cast; ring
  set c1 := Real.sin (((h - j : ℤ) : ℝ) * Real.pi / (halfTurnP : ℝ)) /
            Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ))
  set c2 := Real.sin ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) /
            Real.sin ((h : ℝ) * Real.pi / (halfTurnP : ℝ))
  have hinterp_w : projDir (binAngle ang) w =
      c1 * projDir (gridDir b wt.idx) w + c2 * projDir (gridDir b (wt.idx + 1)) w := by
    rw [hang, projDir_interp _ _ _ hsinH, hang2, hdiff]
  have hinterp_1 : Real.cos (binAngle ang) =
      c1 * Real.cos (gridDir b wt.idx) + c2 * Real.cos (gridDir b (wt.idx + 1)) := by
    have h1 := projDir_interp (gridDir b wt.idx) ((h : ℝ) * Real.pi / (halfTurnP : ℝ))
      ((j : ℝ) * Real.pi / (halfTurnP : ℝ)) hsinH 1
    rw [← hang, hang2, hdiff, projDir_one, projDir_one, projDir_one] at h1
    exact h1
  have hgrid : ∀ t : ℤ,
      projDir (gridDir b t) w ≤ (1 - lam) * Real.cos (gridDir b t) + lam * (((getWrap row t : ℤ) : ℝ) / (scaleS : ℝ)) := by
    intro t
    have hmZ : (0 : ℤ) < (b.m : ℤ) := by exact_mod_cast B.hm_pos
    set r := (t % (b.m : ℤ)).toNat
    have hmod_nn : 0 ≤ t % (b.m : ℤ) := Int.emod_nonneg t hmZ.ne'
    have hmod_lt : t % (b.m : ℤ) < (b.m : ℤ) := Int.emod_lt_of_pos t hmZ
    have hr_lt : r < b.m := by omega
    have hr_eq : (r : ℤ) = t % (b.m : ℤ) := Int.toNat_of_nonneg hmod_nn
    set q := t / (b.m : ℤ)
    have ht_eq : t = (r : ℤ) + q * (b.m : ℤ) := by
      have h1 := Int.ediv_mul_add_emod t (b.m : ℤ); rw [← hr_eq] at h1; dsimp [q]; linarith
    have hmhR : (b.m : ℝ) * (gridStep b : ℝ) = 2 * (halfTurnP : ℝ) := by exact_mod_cast B.hmh
    have hang_t : gridDir b t = gridDir b r + (q : ℝ) * (2 * Real.pi) := by
      unfold gridDir; rw [ht_eq]; push_cast
      have hP : (halfTurnP : ℝ) ≠ 0 := halfTurnP_pos.ne'
      calc ((r : ℝ) + (q : ℝ) * (b.m : ℝ)) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ)
          = (r : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) +
            (q : ℝ) * (((b.m : ℝ) * (gridStep b : ℝ)) * Real.pi / (halfTurnP : ℝ)) := by ring
        _ = (r : ℝ) * (gridStep b : ℝ) * Real.pi / (halfTurnP : ℝ) + (q : ℝ) * (2 * Real.pi) := by
            rw [hmhR]; field_simp [hP]
    rw [hang_t, projDir_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi,
      getWrap_eq row (by omega), hrow]
    exact hw r hr_lt
  rw [hinterp_w]
  have hcomb := add_le_add
    (mul_le_mul_of_nonneg_left (hgrid wt.idx) hc1_0)
    (mul_le_mul_of_nonneg_left (hgrid (wt.idx + 1)) hc2_0)
  have hre : c1 * ((1 - lam) * Real.cos (gridDir b wt.idx) + lam * (((getWrap row wt.idx : ℤ) : ℝ) / (scaleS : ℝ))) +
      c2 * ((1 - lam) * Real.cos (gridDir b (wt.idx + 1)) + lam * (((getWrap row (wt.idx + 1) : ℤ) : ℝ) / (scaleS : ℝ))) =
      (1 - lam) * (c1 * Real.cos (gridDir b wt.idx) + c2 * Real.cos (gridDir b (wt.idx + 1))) +
      lam * (c1 * (((getWrap row (wt.idx + 0) : ℤ) : ℝ) / (scaleS : ℝ)) +
           c2 * (((getWrap row (wt.idx + 0 + 1) : ℤ) : ℝ) / (scaleS : ℝ))) := by
    simp only [add_zero]; ring
  rw [hre, ← hinterp_1] at hcomb
  have hsb := singleBound_ge_real row h B.hh_pos B.hh_lt_quarter B.hdenHi ang 0
  have hproj_eq : projectRow row ang = singleBound row wt 0 := by
    unfold projectRow; simp only [seqInt_eq, seqWeights_eq, hrow]; rfl
  rw [hproj_eq]
  linarith [mul_le_mul_of_nonneg_left hsb hlam0]

/-- Sector containment from `pos`, `low`, `high`: if `0 < w.re`, `projDir (ℓ - π/2) w ≤ 0`,
    and `projDir (h_ang + π/2) w ≤ 0` with `ℓ ∈ (-π/2, 0]` and `h_ang ∈ [0, π/2)`, then
    `ℓ ≤ Complex.arg w ∧ Complex.arg w ≤ h_ang`. -/
lemma arg_mem_Icc_of_sector_rays {ℓ h_ang : ℝ}
    (_hℓ0 : -(Real.pi / 2) < ℓ) (hℓ1 : ℓ ≤ 0)
    (hh0 : 0 ≤ h_ang) (_hh1 : h_ang < Real.pi / 2)
    {w : ℂ} (hre : 0 < w.re)
    (hlow : projDir (ℓ - Real.pi / 2) w ≤ 0)
    (hhigh : projDir (h_ang + Real.pi / 2) w ≤ 0) :
    ℓ ≤ Complex.arg w ∧ Complex.arg w ≤ h_ang := by
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hre; exact lt_irrefl 0 hre
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set θ := Complex.arg w
  have hθ_range : -(Real.pi / 2) < θ ∧ θ < Real.pi / 2 := by
    have hcos_pos : 0 < Real.cos θ := by
      have := Complex.cos_arg hw0
      rw [this]; exact div_pos hre hwnorm
    have hle := Complex.arg_le_pi w
    have hgt := Complex.neg_pi_lt_arg w
    constructor
    · by_contra hle'
      push Not at hle'
      have h1 : Real.cos (-θ) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
      rw [Real.cos_neg] at h1; linarith
    · by_contra hge'
      push Not at hge'
      have h1 : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge' (by linarith)
      linarith
  -- Express `projDir φ w = ‖w‖ * cos (θ - φ)`!
  have hproj_polar : ∀ φ : ℝ, projDir φ w = ‖w‖ * Real.cos (θ - φ) := by
    intro φ
    rw [projDir_eq]
    have hre_eq : w.re = ‖w‖ * Real.cos θ := by
      rw [Complex.cos_arg hw0]; field_simp [hwnorm.ne']
    have him_eq : w.im = ‖w‖ * Real.sin θ := by
      rw [Complex.sin_arg]; field_simp [hwnorm.ne']
    rw [hre_eq, him_eq, Real.cos_sub]; ring
  constructor
  · -- `ℓ ≤ θ`: from `hlow`, `cos(θ - (ℓ - π/2)) = -sin(θ - ℓ) ≤ 0`, so `sin(θ - ℓ) ≥ 0` on `(-π/2, π)`
    rw [hproj_polar] at hlow
    have hcos_np : Real.cos (θ - (ℓ - Real.pi / 2)) ≤ 0 :=
      nonpos_of_mul_nonpos_right hlow hwnorm
    have hsin_nn : 0 ≤ Real.sin (θ - ℓ) := by
      have : θ - (ℓ - Real.pi / 2) = (θ - ℓ) + Real.pi / 2 := by ring
      rw [this, Real.cos_add_pi_div_two] at hcos_np
      linarith
    by_contra hlt
    push Not at hlt
    have hpos : 0 < Real.sin (ℓ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hneg : Real.sin (θ - ℓ) = -Real.sin (ℓ - θ) := by
      rw [← Real.sin_neg]; congr 1; ring
    linarith
  · -- `θ ≤ h_ang`: from `hhigh`, `cos(θ - (h_ang + π/2)) = sin(θ - h_ang) ≤ 0` on `(-π, π/2)`
    rw [hproj_polar] at hhigh
    have hcos_np : Real.cos (θ - (h_ang + Real.pi / 2)) ≤ 0 :=
      nonpos_of_mul_nonpos_right hhigh hwnorm
    have hsin_np : Real.sin (θ - h_ang) ≤ 0 := by
      have : θ - (h_ang + Real.pi / 2) = (θ - h_ang) - Real.pi / 2 := by ring
      rw [this, Real.cos_sub_pi_div_two] at hcos_np
      exact hcos_np
    by_contra hgt
    push Not at hgt
    have hpos : 0 < Real.sin (θ - h_ang) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    linarith

end ChromaticZeros
