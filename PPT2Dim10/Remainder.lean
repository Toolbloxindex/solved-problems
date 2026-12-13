module

public import PPT2Dim10.PackedCube

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192

noncomputable def approxFast : Four := fun i j a b =>
  inFac i * inFac j * (outFac a * outFac b) * unSuper ap i j a b
noncomputable def resFast : Four := fun i j a b =>
  cubeScale * unSuper cs i j a b - eta^3 * approxFast i j a b

noncomputable def errFast (i j a b : ℕ) :=
  let e := resFast i j a b -
    if i == j && a == b then reserve * budget i a * budget j b else 0
  decide (100 * (↑e.natAbs : ℤ) ≤ reserve * budget i a * budget j b)

noncomputable def errRow (i : ℕ) :=
  every 10 fun j => every 10 fun a => every 10 fun b => errFast i j a b

private theorem everyTenR {f : ℕ → Bool}
    (h0 : f 0 = true) (h1 : f 1 = true) (h2 : f 2 = true) (h3 : f 3 = true)
    (h4 : f 4 = true) (h5 : f 5 = true) (h6 : f 6 = true) (h7 : f 7 = true)
    (h8 : f 8 = true) (h9 : f 9 = true) : every 10 f = true := by
  simp [every, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

private theorem errOne {i : ℕ} (h : errRow i = true) : every 1 (fun k => errRow (i + k)) = true := by
  simp [every, h]

theorem err0 : every 1 (fun k => errRow (0+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
theorem err1 : every 1 (fun k => errRow (1+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
theorem err2 : every 1 (fun k => errRow (2+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
theorem err3 : every 1 (fun k => errRow (3+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
theorem err4 : every 1 (fun k => errRow (4+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
theorem err5 : every 1 (fun k => errRow (5+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
theorem err6 : every 1 (fun k => errRow (6+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
theorem err7 : every 1 (fun k => errRow (7+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
theorem err8 : every 1 (fun k => errRow (8+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
theorem err9 : every 1 (fun k => errRow (9+k)) = true := by
  apply errOne
  unfold errRow
  apply everyTenR
  all_goals as_aux_lemma => decide +kernel
end QCh
