import OMAStatements.S_mo_81109

open scoped BigOperators
open OMA.S_mo_81109

namespace OMA.Mo81109

lemma ray_mem {n : ℕ} (A : Fin n → Point) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : ray (A i) ∈ cone A S := by
  classical
  refine ⟨fun j => if j = i then 1 else 0, ?_, ?_⟩
  · intro j
    by_cases hj : j = i <;> simp [hj]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · exact fun h => (h hi).elim

lemma cone_convex {n : ℕ} (A : Fin n → Point) (S : Finset (Fin n)) :
    Convex ℝ (cone A S) := by
  intro x hx y hy a b ha hb _
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨d, hd, rfl⟩ := hy
  refine ⟨fun i => a * c i + b * d i, fun i =>
    add_nonneg (mul_nonneg ha (hc i)) (mul_nonneg hb (hd i)), ?_⟩
  simp only [Finset.smul_sum, ← mul_smul, add_smul, Finset.sum_add_distrib]

lemma support_iff {n : ℕ} (A : Fin n → Point) (T : Finset (Finset (Fin n)))
    (cover : ∀ i, ∃ U ∈ T, i ∈ U) :
    Coherent A T ↔ HasConvexSupport A T := by
  classical
  constructor
  · rintro ⟨h, hh⟩
    by_cases hT : T.Nonempty
    · -- Take the maximum of the finite family of linear supports.
      let L : Finset (Fin n) → HomogeneousPoint →ₗ[ℝ] ℝ := fun S =>
        if hs : S ∈ T then (hh S hs).choose else 0
      have hL (S) (hs : S ∈ T) :
          (∀ i ∈ S, L S (ray (A i)) = h i) ∧
          (∀ i ∉ S, L S (ray (A i)) < h i) := by
        simpa only [L, dif_pos hs] using (hh S hs).choose_spec
      let F : HomogeneousPoint → ℝ := fun v => T.sup' hT (fun S => L S v)
      have hle (S) (hs : S ∈ T) (v) : L S v ≤ F v :=
        Finset.le_sup' (fun U => L U v) hs
      refine ⟨F, ⟨cone_convex A _, ?_⟩, ?_⟩
      · intro x _ y _ a b ha hb _
        apply Finset.sup'_le
        intro S hs
        simp only [map_add, map_smul, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (hle S hs x) ha)
          (mul_le_mul_of_nonneg_left (hle S hs y) hb)
      · intro S hs
        refine ⟨L S, ?_, ?_⟩
        · intro v hv
          apply le_antisymm _ (hle S hs v)
          apply Finset.sup'_le
          intro U hu
          obtain ⟨c, hc, rfl⟩ := hv
          simp only [map_sum, map_smul, smul_eq_mul]
          apply Finset.sum_le_sum
          intro i hi
          apply mul_le_mul_of_nonneg_left _ (hc i)
          rw [(hL S hs).1 i hi]
          by_cases hui : i ∈ U
          · exact ((hL U hu).1 i hui).le
          · exact ((hL U hu).2 i hui).le
        · intro i hi
          obtain ⟨U, hu, hiu⟩ := cover i
          have hv := hle U hu (ray (A i))
          rw [(hL U hu).1 i hiu] at hv
          exact ((hL S hs).2 i hi).trans_le hv
    · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
      subst T
      refine ⟨fun _ => 0, ⟨cone_convex A _, ?_⟩, ?_⟩
      · intros
        simp
      · simp
  · rintro ⟨h, _, H⟩
    refine ⟨fun i => h (ray (A i)), ?_⟩
    intro S hs
    obtain ⟨l, hl, hlt⟩ := H S hs
    exact ⟨l, fun i hi => (hl _ (ray_mem A hi)).symm, hlt⟩

@[simp] lemma point0 : points 0 = (4, 0) := rfl
@[simp] lemma point1 : points 1 = (0, 4) := rfl
@[simp] lemma point2 : points 2 = (0, 0) := rfl
@[simp] lemma point3 : points 3 = (2, 1) := rfl
@[simp] lemma point4 : points 4 = (1, 2) := rfl
@[simp] lemma point5 : points 5 = (1, 1) := rfl

lemma points_injective : Function.Injective points := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

lemma mem_face {S : Finset (Fin 6)} {p : Point} :
    p ∈ face points S ↔
      ∃ w : Fin 6 → ℝ, (∀ i ∈ S, 0 ≤ w i) ∧
        ∑ i ∈ S, w i = 1 ∧ ∑ i ∈ S, w i • points i = p := by
  classical
  constructor
  · intro hp
    rw [face, ← Finset.coe_image, Finset.convexHull_eq] at hp
    rcases hp with ⟨w, hw, hwSum, hp⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwSum] at hp
    rw [Finset.sum_image points_injective.injOn] at hwSum hp
    exact ⟨w ∘ points, fun i hi => hw _ (Finset.mem_image_of_mem points hi), hwSum, hp⟩
  · rintro ⟨w, hw, hsum, rfl⟩
    unfold face
    rw [← Finset.centerMass_eq_of_sum_1 S points hsum]
    exact S.centerMass_mem_convexHull hw (by rw [hsum]; norm_num)
      (fun i hi => ⟨i, hi, rfl⟩)

def evalLine (a b c : ℝ) (p : Point) : ℝ := a * p.1 + b * p.2 + c

lemma sum_evalLine {ι : Type*} (S : Finset ι) (w : ι → ℝ) (P : ι → Point)
    (a b c : ℝ) :
    ∑ i ∈ S, w i * evalLine a b c (P i) =
      a * (∑ i ∈ S, w i • P i).1 + b * (∑ i ∈ S, w i • P i).2 +
      c * ∑ i ∈ S, w i := by
  simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold evalLine
  ring

lemma face_mono {S U : Finset (Fin 6)} (h : S ⊆ U) : face points S ⊆ face points U :=
  convexHull_mono (Set.image_mono h)

lemma face_inter_of_separator (S U : Finset (Fin 6)) (a b c : ℝ)
    (hS : ∀ i ∈ S, 0 ≤ evalLine a b c (points i))
    (hU : ∀ i ∈ U, evalLine a b c (points i) ≤ 0)
    (hStrict : ∀ i ∈ S, i ∉ U → 0 < evalLine a b c (points i)) :
    face points S ∩ face points U = face points (S ∩ U) := by
  ext p
  constructor
  · rintro ⟨hpS, hpU⟩
    obtain ⟨w, hw, hwSum, hwP⟩ := mem_face.mp hpS
    obtain ⟨v, hv, hvSum, hvP⟩ := mem_face.mp hpU
    have hnonpos : evalLine a b c p ≤ 0 := by
      have hh : ∑ i ∈ U, v i * evalLine a b c (points i) ≤ 0 :=
        Finset.sum_nonpos (fun i hi => mul_nonpos_of_nonneg_of_nonpos (hv i hi) (hU i hi))
      rw [sum_evalLine, hvSum, hvP, mul_one] at hh
      exact hh
    -- The separating line forces all positive-weight vertices into both faces.
    have hwZero (i : Fin 6) (hi : i ∈ S) (hiU : i ∉ U) : w i = 0 := by
      have hh := Finset.single_le_sum (f := fun j => w j * evalLine a b c (points j))
        (fun j hj => mul_nonneg (hw j hj) (hS j hj)) hi
      rw [sum_evalLine, hwSum, hwP, mul_one, ← evalLine] at hh
      have hz := le_trans hh hnonpos
      by_contra hn
      exact (not_lt_of_ge hz) (mul_pos (lt_of_le_of_ne (hw i hi) (Ne.symm hn))
        (hStrict i hi hiU))
    refine mem_face.mpr ⟨w, fun i hi => hw i (Finset.mem_inter.mp hi).1, ?_, ?_⟩
    · rw [Finset.sum_subset Finset.inter_subset_left]
      · exact hwSum
      · intro i hi hn
        exact hwZero i hi (fun h => hn (Finset.mem_inter.mpr ⟨hi, h⟩))
    · rw [Finset.sum_subset Finset.inter_subset_left]
      · exact hwP
      · intro i hi hn
        rw [hwZero i hi (fun h => hn (Finset.mem_inter.mpr ⟨hi, h⟩)), zero_smul]
  · intro hp
    exact ⟨face_mono Finset.inter_subset_left hp, face_mono Finset.inter_subset_right hp⟩

lemma independent_of_lines (S : Finset (Fin 6))
    (H : ∀ i ∈ S, ∃ a b c : ℝ, evalLine a b c (points i) ≠ 0 ∧
      ∀ j ∈ S, j ≠ i → evalLine a b c (points j) = 0) :
    AffineIndependent ℝ (fun i : S => points i) := by
  rw [affineIndependent_iff]
  intro s w hw hp i hi
  obtain ⟨a, b, c, hn, hz⟩ := H i i.property
  have he := sum_evalLine s w (fun j : S => points j) a b c
  rw [hw, hp] at he
  simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero] at he
  rw [Finset.sum_eq_single_of_mem i hi] at he
  · exact (mul_eq_zero.mp he).resolve_right hn
  · intro j _ hj
    rw [hz j j.property (fun e => hj (Subtype.ext e)), mul_zero]

lemma independent_triangle (i j k : Fin 6)
    (hdet : evalLine ((points j).2 - (points k).2) ((points k).1 - (points j).1)
      ((points j).1 * (points k).2 - (points k).1 * (points j).2) (points i) ≠ 0) :
    AffineIndependent ℝ (fun u : ({i, j, k} : Finset (Fin 6)) => points u) := by
  apply independent_of_lines
  have line (u v z : Fin 6) : ∃ a b c : ℝ,
      evalLine a b c (points z) =
        evalLine ((points u).2 - (points v).2) ((points v).1 - (points u).1)
          ((points u).1 * (points v).2 - (points v).1 * (points u).2) (points z) ∧
      evalLine a b c (points u) = 0 ∧ evalLine a b c (points v) = 0 := by
    refine ⟨_, _, _, rfl, ?_, ?_⟩ <;> unfold evalLine <;> ring
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · obtain ⟨a, b, c, he, hj, hk⟩ := line j k u
    refine ⟨a, b, c, he ▸ hdet, ?_⟩
    intro v hv hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (hn rfl).elim
    · exact hj
    · exact hk
  · obtain ⟨a, b, c, he, hk, hi⟩ := line k i u
    refine ⟨a, b, c, ?_, ?_⟩
    · rw [he]
      convert hdet using 1; unfold evalLine; ring
    · intro v hv hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hi
      · exact (hn rfl).elim
      · exact hk
  · obtain ⟨a, b, c, he, hi, hj⟩ := line i j u
    refine ⟨a, b, c, ?_, ?_⟩
    · rw [he]
      convert hdet using 1; unfold evalLine; ring
    · intro v hv hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact hi
      · exact hj
      · exact (hn rfl).elim

lemma triangle_mem (i j k : Fin 6) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : Point) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + (b + c) = 1) (hp : a • points i + (b • points j + c • points k) = p) :
    p ∈ face points {i, j, k} := by
  let w : Fin 6 → ℝ := fun u => if u = i then a else if u = j then b else c
  have wi : w i = a := by simp [w]
  have wj : w j = b := by simp [w, Ne.symm hij]
  have wk : w k = c := by simp [w, Ne.symm hik, Ne.symm hjk]
  have hi : i ∉ ({j, k} : Finset (Fin 6)) := by simp [hij, hik]
  refine mem_face.mpr ⟨w, ?_, ?_, ?_⟩
  · intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · rwa [wi]
    · rwa [wj]
    · rwa [wk]
  · simpa only [Finset.sum_insert hi, Finset.sum_pair hjk, wi, wj, wk] using hs
  · simpa only [Finset.sum_insert hi, Finset.sum_pair hjk, wi, wj, wk] using hp

def latticePoints : Fin 6 → ℤ × ℤ :=
  ![(4, 0), (0, 4), (0, 0), (2, 1), (1, 2), (1, 1)]

def evalInt (a b c : ℤ) (i : Fin 6) : ℤ :=
  a * (latticePoints i).1 + b * (latticePoints i).2 + c

lemma cast_evalInt (a b c : ℤ) (i : Fin 6) :
    (evalInt a b c i : ℝ) = evalLine a b c (points i) := by
  have hp : points i = (↑(latticePoints i).1, ↑(latticePoints i).2) := by
    fin_cases i
    · change ((4 : ℝ), (0 : ℝ)) = ((↑(4 : ℤ) : ℝ), (↑(0 : ℤ) : ℝ))
      norm_num
    · change ((0 : ℝ), (4 : ℝ)) = ((↑(0 : ℤ) : ℝ), (↑(4 : ℤ) : ℝ))
      norm_num
    · change ((0 : ℝ), (0 : ℝ)) = ((↑(0 : ℤ) : ℝ), (↑(0 : ℤ) : ℝ))
      norm_num
    · change ((2 : ℝ), (1 : ℝ)) = ((↑(2 : ℤ) : ℝ), (↑(1 : ℤ) : ℝ))
      norm_num
    · change ((1 : ℝ), (2 : ℝ)) = ((↑(1 : ℤ) : ℝ), (↑(2 : ℤ) : ℝ))
      norm_num
    · change ((1 : ℝ), (1 : ℝ)) = ((↑(1 : ℤ) : ℝ), (↑(1 : ℤ) : ℝ))
      norm_num
  rw [hp]
  simp only [evalInt, evalLine, Int.cast_add, Int.cast_mul]

lemma face_inter_of_integral_separator (S U : Finset (Fin 6)) (a b c : ℤ)
    (h : ∀ i, (i ∈ S → 0 ≤ evalInt a b c i) ∧ (i ∈ U → evalInt a b c i ≤ 0) ∧
      (i ∈ S → i ∉ U → 0 < evalInt a b c i)) :
    face points S ∩ face points U = face points (S ∩ U) := by
  apply face_inter_of_separator S U (a : ℝ) (b : ℝ) (c : ℝ)
  · intro i hi
    rw [← cast_evalInt]
    exact_mod_cast (h i).1 hi
  · intro i hi
    rw [← cast_evalInt]
    exact_mod_cast (h i).2.1 hi
  · intro i hi hn
    rw [← cast_evalInt]
    exact_mod_cast (h i).2.2 hi hn

lemma mem_014 (x y : ℝ)
    (h₁ : 0 ≤ (2 * x + y - 4) / 4) (h₂ : 0 ≤ (2 * x + 3 * y - 8) / 4) (h₃ : 0 ≤ 4 - x - y) :
    (x, y) ∈ face points {0, 1, 4} := by
  refine triangle_mem 0 1 4 (by decide) (by decide) (by decide) (x, y)
    _ _ _ h₁ h₂ h₃ (by ring) ?_
  apply Prod.ext <;> simp only [point0, point1, point4,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma mem_023 (x y : ℝ)
    (h₁ : 0 ≤ (x - 2 * y) / 4) (h₂ : 0 ≤ (4 - x - 2 * y) / 4) (h₃ : 0 ≤ y) :
    (x, y) ∈ face points {0, 2, 3} := by
  refine triangle_mem 0 2 3 (by decide) (by decide) (by decide) (x, y)
    _ _ _ h₁ h₂ h₃ (by ring) ?_
  apply Prod.ext <;> simp only [point0, point2, point3,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma mem_034 (x y : ℝ)
    (h₁ : 0 ≤ x + y - 3) (h₂ : 0 ≤ 8 - 2 * x - 3 * y) (h₃ : 0 ≤ x + 2 * y - 4) :
    (x, y) ∈ face points {0, 3, 4} := by
  refine triangle_mem 0 3 4 (by decide) (by decide) (by decide) (x, y)
    _ _ _ h₁ h₂ h₃ (by ring) ?_
  apply Prod.ext <;> simp only [point0, point3, point4,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma mem_125 (x y : ℝ)
    (h₁ : 0 ≤ (y - x) / 4) (h₂ : 0 ≤ (4 - 3 * x - y) / 4) (h₃ : 0 ≤ x) :
    (x, y) ∈ face points {1, 2, 5} := by
  refine triangle_mem 1 2 5 (by decide) (by decide) (by decide) (x, y)
    _ _ _ h₁ h₂ h₃ (by ring) ?_
  apply Prod.ext <;> simp only [point1, point2, point5,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma mem_145 (x y : ℝ)
    (h₁ : 0 ≤ 1 - x) (h₂ : 0 ≤ 3 * x + y - 4) (h₃ : 0 ≤ 4 - 2 * x - y) :
    (x, y) ∈ face points {1, 4, 5} := by
  refine triangle_mem 1 4 5 (by decide) (by decide) (by decide) (x, y)
    _ _ _ h₁ h₂ h₃ (by ring) ?_
  apply Prod.ext <;> simp only [point1, point4, point5,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma mem_235 (x y : ℝ)
    (h₁ : 0 ≤ 1 - y) (h₂ : 0 ≤ x - y) (h₃ : 0 ≤ 2 * y - x) :
    (x, y) ∈ face points {2, 3, 5} := by
  refine triangle_mem 2 3 5 (by decide) (by decide) (by decide) (x, y)
    _ _ _ h₁ h₂ h₃ (by ring) ?_
  apply Prod.ext <;> simp only [point2, point3, point5,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma mem_345 (x y : ℝ)
    (h₁ : 0 ≤ x - 1) (h₂ : 0 ≤ y - 1) (h₃ : 0 ≤ 3 - x - y) :
    (x, y) ∈ face points {3, 4, 5} := by
  refine triangle_mem 3 4 5 (by decide) (by decide) (by decide) (x, y)
    _ _ _ h₁ h₂ h₃ (by ring) ?_
  apply Prod.ext <;> simp only [point3, point4, point5,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

lemma triangles_cases {S : Finset (Fin 6)} (h : S ∈ triangles) :
    S = {0, 1, 4} ∨ S = {0, 2, 3} ∨ S = {0, 3, 4} ∨ S = {1, 2, 5} ∨ S = {1, 4, 5} ∨ S = {2, 3, 5} ∨ S = {3, 4, 5} := by
  simpa only [triangles, Finset.mem_insert, Finset.mem_singleton] using h

lemma faces_intersect (S U : Finset (Fin 6)) (hS : S ∈ triangles) (hU : U ∈ triangles) :
    face points S ∩ face points U = face points (S ∩ U) := by
  rcases triangles_cases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases triangles_cases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Set.inter_self, Finset.inter_self]
  · exact face_inter_of_integral_separator _ _ 1 2 (-4) (by decide)
  · exact face_inter_of_integral_separator _ _ 2 3 (-8) (by decide)
  · exact face_inter_of_integral_separator _ _ 3 1 (-4) (by decide)
  · exact face_inter_of_integral_separator _ _ 2 1 (-4) (by decide)
  · exact face_inter_of_integral_separator _ _ 2 3 (-7) (by decide)
  · exact face_inter_of_integral_separator _ _ 1 1 (-3) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 1 2 (-4) (by decide)
  · rw [Set.inter_self, Finset.inter_self]
  · exact face_inter_of_integral_separator _ _ (-1) (-2) 4 (by decide)
  · exact face_inter_of_integral_separator _ _ 1 (-1) 0 (by decide)
  · exact face_inter_of_integral_separator _ _ 1 (-2) 1 (by decide)
  · exact face_inter_of_integral_separator _ _ 1 (-2) 0 (by decide)
  · exact face_inter_of_integral_separator _ _ 0 (-1) 1 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 2 3 (-8) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ (-1) (-2) 4 (by decide)
  · rw [Set.inter_self, Finset.inter_self]
  · exact face_inter_of_integral_separator _ _ 3 1 (-4) (by decide)
  · exact face_inter_of_integral_separator _ _ 1 0 (-1) (by decide)
  · exact face_inter_of_integral_separator _ _ 2 3 (-7) (by decide)
  · exact face_inter_of_integral_separator _ _ 1 1 (-3) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 3 1 (-4) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 1 (-1) 0 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 3 1 (-4) (by decide)
  · rw [Set.inter_self, Finset.inter_self]
  · exact face_inter_of_integral_separator _ _ (-3) (-1) 4 (by decide)
  · exact face_inter_of_integral_separator _ _ (-1) 1 0 (by decide)
  · exact face_inter_of_integral_separator _ _ (-1) 0 1 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 2 1 (-4) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 1 (-2) 1 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 1 0 (-1) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ (-3) (-1) 4 (by decide)
  · rw [Set.inter_self, Finset.inter_self]
  · exact face_inter_of_integral_separator _ _ (-1) 1 0 (by decide)
  · exact face_inter_of_integral_separator _ _ (-1) 0 1 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 2 3 (-7) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 1 (-2) 0 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 2 3 (-7) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ (-1) 1 0 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ (-1) 1 0 (by decide)
  · rw [Set.inter_self, Finset.inter_self]
  · exact face_inter_of_integral_separator _ _ 0 (-1) 1 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 1 1 (-3) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 0 (-1) 1 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 1 1 (-3) (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ (-1) 0 1 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ (-1) 0 1 (by decide)
  · rw [Set.inter_comm, Finset.inter_comm]; exact face_inter_of_integral_separator _ _ 0 (-1) 1 (by decide)
  · rw [Set.inter_self, Finset.inter_self]

lemma cover_outer (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 4) :
    (x, y) ∈ ⋃ S ∈ triangles, face points S := by
  have bottom (h₁ : y ≤ 1) (h₂ : y ≤ x) (h₃ : x + 2 * y ≤ 4) :
      (x, y) ∈ ⋃ S ∈ triangles, face points S := by
    by_cases h : 2 * y ≤ x
    · exact Set.mem_iUnion₂.mpr ⟨{0, 2, 3}, by decide, mem_023 x y (by linarith)
        (by linarith) hy⟩
    · exact Set.mem_iUnion₂.mpr ⟨{2, 3, 5}, by decide, mem_235 x y (by linarith)
        (by linarith) (by linarith)⟩
  have left (h₁ : x ≤ 1) (h₂ : x ≤ y) (h₃ : 2 * x + y ≤ 4) :
      (x, y) ∈ ⋃ S ∈ triangles, face points S := by
    by_cases h : 3 * x + y ≤ 4
    · exact Set.mem_iUnion₂.mpr ⟨{1, 2, 5}, by decide, mem_125 x y (by linarith)
        (by linarith) hx⟩
    · exact Set.mem_iUnion₂.mpr ⟨{1, 4, 5}, by decide, mem_145 x y (by linarith)
        (by linarith) (by linarith)⟩
  have top (h₁ : 3 ≤ x + y) (h₂ : 4 ≤ 2 * x + y) (h₃ : 4 ≤ x + 2 * y) :
      (x, y) ∈ ⋃ S ∈ triangles, face points S := by
    by_cases h : 8 ≤ 2 * x + 3 * y
    · exact Set.mem_iUnion₂.mpr ⟨{0, 1, 4}, by decide, mem_014 x y (by linarith)
        (by linarith) (by linarith)⟩
    · exact Set.mem_iUnion₂.mpr ⟨{0, 3, 4}, by decide, mem_034 x y (by linarith)
        (by linarith) (by linarith)⟩
  -- The smallest of x, y, and 4 - x - y specifies the outer sector.
  by_cases hc : 1 ≤ x ∧ 1 ≤ y ∧ x + y ≤ 3
  · exact Set.mem_iUnion₂.mpr ⟨{3, 4, 5}, by decide, mem_345 x y (by linarith [hc.1])
      (by linarith [hc.2.1]) (by linarith [hc.2.2])⟩
  by_cases hm : x ≤ y
  · by_cases ht : 2 * x + y ≤ 4
    · apply left _ hm ht
      by_contra hn
      apply hc
      push Not at hn
      exact ⟨by linarith, by linarith, by linarith⟩
    · apply top _ (by linarith) (by linarith)
      by_contra hn
      apply hc
      push Not at hn
      exact ⟨by linarith, by linarith, by linarith⟩
  · by_cases ht : x + 2 * y ≤ 4
    · apply bottom _ (by linarith) ht
      by_contra hn
      apply hc
      push Not at hn
      exact ⟨by linarith, by linarith, by linarith⟩
    · apply top _ (by linarith) (by linarith)
      by_contra hn
      apply hc
      push Not at hn
      exact ⟨by linarith, by linarith, by linarith⟩

lemma hull_bounds : convexHull ℝ (Set.range points) ⊆
    {p : Point | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 4} := by
  apply convexHull_min
  · rintro p ⟨i, rfl⟩
    fin_cases i
    · change 0 ≤ (4 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (4 : ℝ) + 0 ≤ 4
      norm_num
    · change 0 ≤ (0 : ℝ) ∧ 0 ≤ (4 : ℝ) ∧ (0 : ℝ) + 4 ≤ 4
      norm_num
    · change 0 ≤ (0 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) + 0 ≤ 4
      norm_num
    · change 0 ≤ (2 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ (2 : ℝ) + 1 ≤ 4
      norm_num
    · change 0 ≤ (1 : ℝ) ∧ 0 ≤ (2 : ℝ) ∧ (1 : ℝ) + 2 ≤ 4
      norm_num
    · change 0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) + 1 ≤ 4
      norm_num
  · intro x hx y hy a b ha hb hab
    obtain ⟨hx₁, hx₂, hx₃⟩ := hx
    obtain ⟨hy₁, hy₂, hy₃⟩ := hy
    change 0 ≤ a * x.1 + b * y.1 ∧ 0 ≤ a * x.2 + b * y.2 ∧
      (a * x.1 + b * y.1) + (a * x.2 + b * y.2) ≤ 4
    refine ⟨add_nonneg (mul_nonneg ha hx₁) (mul_nonneg hb hy₁),
      add_nonneg (mul_nonneg ha hx₂) (mul_nonneg hb hy₂), ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hx₃ ha, mul_le_mul_of_nonneg_left hy₃ hb]

lemma faces_cover : (⋃ S ∈ triangles, face points S) = convexHull ℝ (Set.range points) := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨S, _, hpS⟩ := Set.mem_iUnion₂.mp hp
    have hsub : points '' (S : Set (Fin 6)) ⊆ Set.range points := by
      rintro _ ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    exact convexHull_mono hsub hpS
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy, hxy⟩ := hull_bounds hp
    exact cover_outer x y hx hy hxy

lemma example_triangulates : Triangulates points triangles := by
  refine ⟨points_injective, ?_, ?_, faces_cover, fun S hS U hU => faces_intersect S U hS hU⟩
  · intro i
    fin_cases i
    · exact ⟨{0, 1, 4}, by decide, by decide⟩
    · exact ⟨{0, 1, 4}, by decide, by decide⟩
    · exact ⟨{0, 2, 3}, by decide, by decide⟩
    · exact ⟨{0, 2, 3}, by decide, by decide⟩
    · exact ⟨{0, 1, 4}, by decide, by decide⟩
    · exact ⟨{1, 2, 5}, by decide, by decide⟩
  · intro S hS
    rcases triangles_cases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by decide, independent_triangle _ _ _ (by norm_num [evalLine])⟩

lemma example_incoherent : ¬ Coherent points triangles := by
  rintro ⟨h, H⟩
  obtain ⟨l₁, he₁, ht₁⟩ := H {0, 1, 4} (by decide)
  obtain ⟨l₂, he₂, ht₂⟩ := H {0, 2, 3} (by decide)
  obtain ⟨l₃, he₃, ht₃⟩ := H {1, 2, 5} (by decide)
  -- These three dependencies yield strict height inequalities that sum to zero.
  have e₁ : ray (points 1) + (4 : ℝ) • ray (points 3) =
      ray (points 0) + (4 : ℝ) • ray (points 4) := by
    funext j
    fin_cases j <;> norm_num [ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e₂ : ray (points 0) + (4 : ℝ) • ray (points 5) =
      ray (points 2) + (4 : ℝ) • ray (points 3) := by
    funext j
    fin_cases j <;> norm_num [ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e₃ : ray (points 2) + (4 : ℝ) • ray (points 4) =
      ray (points 1) + (4 : ℝ) • ray (points 5) := by
    funext j
    fin_cases j <;> norm_num [ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h₁ := congrArg l₁ e₁
  have h₂ := congrArg l₂ e₂
  have h₃ := congrArg l₃ e₃
  simp only [map_add, map_smul, smul_eq_mul] at h₁ h₂ h₃
  rw [he₁ 1 (by decide), he₁ 0 (by decide), he₁ 4 (by decide)] at h₁
  rw [he₂ 0 (by decide), he₂ 2 (by decide), he₂ 3 (by decide)] at h₂
  rw [he₃ 2 (by decide), he₃ 1 (by decide), he₃ 5 (by decide)] at h₃
  linarith [ht₁ 3 (by decide), ht₂ 5 (by decide), ht₃ 4 (by decide)]

end OMA.Mo81109

theorem OMA.solution : type_of% @OMA.S_mo_81109.main := by
  refine ⟨?_, OMA.Mo81109.example_triangulates, OMA.Mo81109.example_incoherent⟩
  intro n A T h
  exact OMA.Mo81109.support_iff A T h.2.1
