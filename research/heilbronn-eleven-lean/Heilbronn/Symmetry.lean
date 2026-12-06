import Heilbronn.Citations

namespace Heilbronn

noncomputable def reflectX (p : Point ℝ) : Point ℝ := (1 - p.1, p.2)

noncomputable def reflectY (p : Point ℝ) : Point ℝ := (p.1, 1 - p.2)

noncomputable def squareSymmetry (swap horiz vert : Bool) (p : Point ℝ) : Point ℝ :=
  (if swap then Prod.swap else id) ((if horiz then reflectX else id)
    ((if vert then reflectY else id) p))

theorem squareSymmetry_in_square (s h v : Bool) {p : Point ℝ} (hp : InSquare p) :
    InSquare (squareSymmetry s h v p) := by
  obtain ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ := hp
  cases s <;> cases h <;> cases v <;>
    simp [squareSymmetry, reflectX, reflectY, InSquare] <;> constructor <;> constructor <;> linarith

private theorem area_reflectX (p q r : Point ℝ) :
    area (reflectX p) (reflectX q) (reflectX r) = area p q r := by
  have hd : det (reflectX p) (reflectX q) (reflectX r) = -det p q r := by
    simp only [det, reflectX]
    ring
  simp only [area, hd, abs_neg]

private theorem area_reflectY (p q r : Point ℝ) :
    area (reflectY p) (reflectY q) (reflectY r) = area p q r := by
  have hd : det (reflectY p) (reflectY q) (reflectY r) = -det p q r := by
    simp only [det, reflectY]
    ring
  simp only [area, hd, abs_neg]

private theorem area_transpose (p q r : Point ℝ) :
    area p.swap q.swap r.swap = area p q r := by
  have hd : det p.swap q.swap r.swap = -det p q r := by
    simp only [det, Prod.swap]
    ring
  simp only [area, hd, abs_neg]

theorem squareSymmetry_area (s h v : Bool) (p q r : Point ℝ) :
    area (squareSymmetry s h v p) (squareSymmetry s h v q) (squareSymmetry s h v r) =
      area p q r := by
  cases s <;> cases h <;> cases v <;>
    simp [squareSymmetry, area_reflectX, area_reflectY, area_transpose]

/-- §6.1 applies the labeled neighborhood after a permutation and any square symmetry. -/
def AlignsWithGoldberg (radius : ℝ) (p : Fin 11 → Point ℝ) : Prop :=
  ∃ (s h v : Bool) (perm : Equiv.Perm (Fin 11)),
    NearGoldberg radius (fun i => squareSymmetry s h v (p (perm i)))

theorem shen_symmetry_excludes (shen : ShenIsolation) {p : Fin 11 → Point ℝ}
    (square : ∀ i, InSquare (p i)) (aligned : AlignsWithGoldberg (1/120) p) : ¬Strict p := by
  obtain ⟨s, h, v, perm, near⟩ := aligned
  intro hs
  apply shen_neighborhood_excludes shen (fun i => squareSymmetry_in_square s h v (square (perm i))) near
  intro i j k hij hjk
  rw [squareSymmetry_area]
  exact hs.distinct (perm.injective.ne hij.ne) (perm.injective.ne hjk.ne)
    (perm.injective.ne (lt_trans hij hjk).ne)

#print axioms shen_symmetry_excludes

end Heilbronn
