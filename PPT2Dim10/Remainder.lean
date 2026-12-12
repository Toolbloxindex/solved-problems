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

theorem err0 : every 1 (fun i => errRow (0+i)) = true := by decide +kernel
theorem err1 : every 1 (fun i => errRow (1+i)) = true := by decide +kernel
theorem err2 : every 1 (fun i => errRow (2+i)) = true := by decide +kernel
theorem err3 : every 1 (fun i => errRow (3+i)) = true := by decide +kernel
theorem err4 : every 1 (fun i => errRow (4+i)) = true := by decide +kernel
theorem err5 : every 1 (fun i => errRow (5+i)) = true := by decide +kernel
theorem err6 : every 1 (fun i => errRow (6+i)) = true := by decide +kernel
theorem err7 : every 1 (fun i => errRow (7+i)) = true := by decide +kernel
theorem err8 : every 1 (fun i => errRow (8+i)) = true := by decide +kernel
theorem err9 : every 1 (fun i => errRow (9+i)) = true := by decide +kernel
end QCh
