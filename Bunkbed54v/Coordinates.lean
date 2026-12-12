module

public import Bunkbed54v.Rotation

@[expose] public section

/-! Integer drawing. The coordinates are stored in 21-bit fields in vertex order.
The two cyclic sums below compare the positive and negative terms of a determinant. -/
namespace Bunkbed.Planar.Drawing

def xData : ℕ :=
  0x1311048cac8775c0a5ace32d61c96a75cb41da57fbd281ca8cd2348f8464b2532802198054cc7b1664e2532a07996d0cce44e6c6b5400f7b267c5d563ef39877b0cbbdcf4df2913005078d33edeee363173e9aad30662d5ee891e849882592182de015d900aea4305ba412c73d098af74620cc614d56ac62e26f7743badefe848bd09fb638da31231387abbc389d61894705feb77574

def yData : ℕ :=
  0xc155aa5e04cf06b995ce2caf08658a132e6a99b216d4e157817bbddd260723f09be28b2884c1d766eed3395819ced3ce810a7453d3a9579e0efd075e286c7b43db6a217bd141e2902535365ebed626cc167aed11e7999f1149f1e4db346655e1218c43d33f045146e64e156105b40187d8015ec10e111aa1f9aa741585d0f42497df14bf7db5fd0eefeb927f7563fe1120368309dc0

def x (v : Vertex) := (xData >>> (21 * rankV v)) % 2097152
def y (v : Vertex) := (yData >>> (21 * rankV v)) % 2097152

def cyc (a b c : Vertex) := x a * y b + x b * y c + x c * y a

def offLine (e : Arc) (v : Vertex) : Bool :=
  decide (v = e.1) || decide (v = e.2) || !(cyc e.1 e.2 v == cyc e.2 e.1 v)

def onSide (e f : Arc) : Bool :=
  let u := cyc e.1 e.2 f.1
  let v := cyc e.2 e.1 f.1
  let s := cyc e.1 e.2 f.2
  let t := cyc e.2 e.1 f.2
  (decide (v ≤ u) && decide (t ≤ s)) && (decide (v < u) || decide (t < s))

def separate (e f : Arc) : Bool :=
  onSide e f || onSide e.swap f || onSide f e || onSide f.swap e || decide (e = f)

def rowOK (e : Arc) := vertices.all (offLine e) && P57.edges.all (separate e)

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option Elab.async false

theorem distinct : vertices.all (fun a => vertices.all (fun b =>
    !(x a == x b && y a == y b) || decide (a = b))) = true := by decide +kernel

def chunk (k : ℕ) := ((P57.edges.drop k).take 10).all rowOK

theorem cover (k : ℕ) (h : chunk k = true) (t : (P57.edges.drop (k+10)).all rowOK = true) :
    (P57.edges.drop k).all rowOK = true := by
  rw [← List.take_append_drop 10 (P57.edges.drop k), List.all_append, List.drop_drop]
  rw [Bool.and_eq_true]
  exact ⟨h,t⟩

theorem check0 : chunk 0 = true := by decide +kernel
theorem check10 : chunk 10 = true := by decide +kernel
theorem check20 : chunk 20 = true := by decide +kernel
theorem check30 : chunk 30 = true := by decide +kernel
theorem check40 : chunk 40 = true := by decide +kernel
theorem check50 : chunk 50 = true := by decide +kernel
theorem check60 : chunk 60 = true := by decide +kernel
theorem check70 : chunk 70 = true := by decide +kernel
theorem check80 : chunk 80 = true := by decide +kernel
theorem check90 : chunk 90 = true := by decide +kernel
theorem check100 : chunk 100 = true := by decide +kernel
theorem check110 : chunk 110 = true := by decide +kernel

theorem lastRows : (P57.edges.drop 120).all rowOK = true := by decide +kernel

theorem checked_rows : P57.edges.all rowOK = true := by
  change (P57.edges.drop 0).all rowOK = true
  apply cover 0 check0
  apply cover 10 check10
  apply cover 20 check20
  apply cover 30 check30
  apply cover 40 check40
  apply cover 50 check50
  apply cover 60 check60
  apply cover 70 check70
  apply cover 80 check80
  apply cover 90 check90
  apply cover 100 check100
  apply cover 110 check110
  exact lastRows

end Bunkbed.Planar.Drawing
