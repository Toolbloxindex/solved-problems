import OMAStatements.S_mo_378699

open OMA.S_mo_378699
open Topology
open Set

noncomputable def mo378699_coord (z : Circle) : ℝ :=
  (z : ℂ).im / (1 - (z : ℂ).re)

lemma mo378699_denom {z : Circle} (hz : z ≠ 1) : 1 - (z : ℂ).re ≠ 0 := by
  intro h
  have hr : (z : ℂ).re = 1 := by linarith
  have hn := Circle.normSq_coe z
  rw [Complex.normSq_apply, hr] at hn
  have hi : (z : ℂ).im = 0 := by nlinarith
  apply hz
  apply Circle.ext
  rw [Circle.coe_one]
  exact Complex.ext (by simpa using hr) (by simpa using hi)

noncomputable def mo378699_chart (t : ℝ) : Circle := by
  refine ⟨⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩, ?_⟩
  have h : t ^ 2 + 1 ≠ 0 := by positivity
  change dist (_ : ℂ) 0 = 1
  rw [dist_zero_right]
  have hn : Complex.normSq ⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩ = 1 := by
    rw [Complex.normSq_apply]
    dsimp
    field_simp
    ring
  rw [← Complex.sq_norm] at hn
  nlinarith [norm_nonneg (⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩ : ℂ)]

lemma mo378699_chart_ne (t : ℝ) : mo378699_chart t ≠ 1 := by
  intro h
  have hr := congrArg (fun z : Circle => (z : ℂ).re) h
  change (t ^ 2 - 1) / (t ^ 2 + 1) = 1 at hr
  have hd : t ^ 2 + 1 ≠ 0 := by positivity
  field_simp at hr
  linarith

lemma mo378699_coord_chart (t : ℝ) : mo378699_coord (mo378699_chart t) = t := by
  change (2 * t / (t ^ 2 + 1)) / (1 - (t ^ 2 - 1) / (t ^ 2 + 1)) = t
  have hd : t ^ 2 + 1 ≠ 0 := by positivity
  have he : 1 - (t ^ 2 - 1) / (t ^ 2 + 1) ≠ 0 := mo378699_denom (mo378699_chart_ne t)
  apply (div_eq_iff he).2
  field_simp
  ring

lemma mo378699_chart_coord {z : Circle} (hz : z ≠ 1) :
    mo378699_chart (mo378699_coord z) = z := by
  let a := (z : ℂ).re
  let b := (z : ℂ).im
  have hn : a * a + b * b = 1 := Circle.normSq_coe z
  have hd : 1 - a ≠ 0 := mo378699_denom hz
  have hs : (b / (1 - a)) ^ 2 + 1 = 2 / (1 - a) := by
    field_simp
    linear_combination hn
  apply Circle.ext
  apply Complex.ext
  · change ((b / (1 - a)) ^ 2 - 1) / ((b / (1 - a)) ^ 2 + 1) = a
    have hn' : (b / (1 - a)) ^ 2 - 1 = 2 * a / (1 - a) := by
      field_simp
      linear_combination hn
    rw [hs, hn']
    field_simp
  · change (2 * (b / (1 - a))) / ((b / (1 - a)) ^ 2 + 1) = b
    rw [hs]
    field_simp

lemma mo378699_chart_cont : Continuous mo378699_chart := by
  apply Continuous.subtype_mk
  change Continuous (fun t : ℝ => (⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩ : ℂ))
  have h : (fun t : ℝ => (⟨(t ^ 2 - 1) / (t ^ 2 + 1), 2 * t / (t ^ 2 + 1)⟩ : ℂ)) =
      (fun t : ℝ => Complex.ofReal ((t ^ 2 - 1) / (t ^ 2 + 1)) +
        Complex.ofReal (2 * t / (t ^ 2 + 1)) * Complex.I) := by
    funext t
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, zero_mul, zero_sub, add_zero, zero_add]
  rw [h]
  have hd : Continuous (fun t : ℝ => t ^ 2 + 1) := by fun_prop
  have hn (t : ℝ) : t ^ 2 + 1 ≠ 0 := by positivity
  have h₁ : Continuous (fun t : ℝ => t ^ 2 - 1) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => 2 * t) := by fun_prop
  exact (Complex.continuous_ofReal.comp (h₁.div hd hn)).add
    ((Complex.continuous_ofReal.comp (h₂.div hd hn)).mul continuous_const)

universe u

lemma mo378699_collapse_slice {X : Type u} (x : X) :
    circleCollapse (x, (1 : Circle)) = OnePoint.infty := by
  classical
  simp [circleCollapse]

lemma mo378699_collapse_off {X : Type u} (p : X × Circle) (hp : p.2 ≠ 1) :
    circleCollapse p = OnePoint.some (p.1, mo378699_coord p.2) := by
  classical
  simp [circleCollapse, hp, mo378699_coord]

lemma mo378699_collapse_chart {X : Type u} (p : X × ℝ) :
    circleCollapse (p.1, mo378699_chart p.2) = OnePoint.some p := by
  rw [mo378699_collapse_off _ (mo378699_chart_ne _), mo378699_coord_chart]

lemma mo378699_collapse_cont {X : Type u} [TopologicalSpace X] [T2Space X] :
    Continuous (circleCollapse (X := X)) := by
  classical
  apply continuous_def.2
  intro s hs
  by_cases hi : OnePoint.infty ∈ s
  · -- The complement lifts as a compact set under the inverse chart.
    have hc := (OnePoint.isOpen_iff_of_mem hi).1 hs
    let j : X × ℝ → X × Circle := fun p => (p.1, mo378699_chart p.2)
    have hj : Continuous j := continuous_fst.prodMk (mo378699_chart_cont.comp continuous_snd)
    have he : (circleCollapse (X := X) ⁻¹' s)ᶜ = j '' (OnePoint.some ⁻¹' s)ᶜ := by
      ext p
      change circleCollapse p ∉ s ↔ p ∈ j '' (OnePoint.some ⁻¹' s)ᶜ
      constructor
      · intro hp
        have hne : p.2 ≠ 1 := by
          intro h
          apply hp
          simpa [circleCollapse, h] using hi
        refine ⟨(p.1, mo378699_coord p.2), ?_, ?_⟩
        · rwa [mo378699_collapse_off p hne] at hp
        · exact Prod.ext rfl (mo378699_chart_coord hne)
      · rintro ⟨q, hq, rfl⟩
        change circleCollapse (q.1, mo378699_chart q.2) ∉ s
        rwa [mo378699_collapse_chart]
    have hclosed : IsClosed (circleCollapse (X := X) ⁻¹' s)ᶜ :=
      he.symm ▸ (hc.2.image hj).isClosed
    simpa using hclosed.isOpen_compl
  · let U : Set (X × Circle) := {p | p.2 ≠ 1}
    have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage continuous_snd
    have hcoord : ContinuousOn (fun p : X × Circle => mo378699_coord p.2) U := by
      exact (Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)).continuousOn.div
        (continuous_const.sub (Complex.continuous_re.comp
          (continuous_subtype_val.comp continuous_snd))).continuousOn
        (fun p hp => mo378699_denom hp)
    apply ContinuousOn.isOpen_preimage _ hU _ hs
    · apply (OnePoint.continuous_coe.continuousOn.comp
        (continuous_fst.continuousOn.prodMk hcoord) (Set.mapsTo_univ _ _)).congr
      exact fun p hp => mo378699_collapse_off p hp
    · intro p hp h
      apply hi
      simpa [circleCollapse, h] using hp

lemma mo378699_collapse_quotient {X : Type u} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [Nonempty X] : IsQuotientMap (circleCollapse (X := X)) := by
  apply IsQuotientMap.of_surjective_continuous _ mo378699_collapse_cont
  intro q
  induction q using OnePoint.rec with
  | infty =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨(x, 1), mo378699_collapse_slice x⟩
  | coe p => exact ⟨(p.1, mo378699_chart p.2), mo378699_collapse_chart p⟩


open OMA.S_mo_378699
open Matrix

lemma mo378699_cont_submatrix {B : Type u} [TopologicalSpace B]
    {m n o p : Type} {A : B → Matrix m n ℂ}
    (hA : Continuous A) (i : o → m) (j : p → n) :
    Continuous (fun b => (A b).submatrix i j) :=
  continuous_matrix fun k l => hA.matrix_elem (i k) (j l)

lemma mo378699_cont_blocks {B : Type u} [TopologicalSpace B] {m n o p : Type}
    {A : B → Matrix m n ℂ} {C : B → Matrix m p ℂ}
    {D : B → Matrix o n ℂ} {E : B → Matrix o p ℂ}
    (hA : Continuous A) (hC : Continuous C) (hD : Continuous D) (hE : Continuous E) :
    Continuous (fun b => fromBlocks (A b) (C b) (D b) (E b)) := by
  apply continuous_matrix
  rintro (i | i) (j | j)
  · exact hA.matrix_elem i j
  · exact hC.matrix_elem i j
  · exact hD.matrix_elem i j
  · exact hE.matrix_elem i j

lemma mo378699_cont_rows {B : Type u} [TopologicalSpace B] {m n p : Type}
    {A : B → Matrix m n ℂ} {C : B → Matrix p n ℂ}
    (hA : Continuous A) (hC : Continuous C) :
    Continuous (fun b => fromRows (A b) (C b)) := by
  apply continuous_matrix
  rintro (i | i) j
  · exact hA.matrix_elem i j
  · exact hC.matrix_elem i j

lemma mo378699_cont_cols {B : Type u} [TopologicalSpace B] {m n p : Type}
    {A : B → Matrix m n ℂ} {C : B → Matrix m p ℂ}
    (hA : Continuous A) (hC : Continuous C) :
    Continuous (fun b => fromCols (A b) (C b)) := by
  apply continuous_matrix
  rintro i (j | j)
  · exact hA.matrix_elem i j
  · exact hC.matrix_elem i j

lemma mo378699_rank_mul {m n : ℕ} {a : Matrix (Fin m) (Fin m) ℂ}
    {b : Matrix (Fin n) (Fin n) ℂ} {f : Matrix (Fin n) (Fin m) ℂ}
    {g : Matrix (Fin m) (Fin n) ℂ} (h : f = b * f * a)
    (hgf : g * f = a) (hfg : f * g = b) : a.rank = b.rank := by
  have ha : a.rank ≤ f.rank := hgf ▸ rank_mul_le_right g f
  have hb : b.rank ≤ f.rank := hfg ▸ rank_mul_le_left f g
  have hfa : f.rank ≤ a.rank := by nth_rw 1 [h]; exact rank_mul_le_right _ _
  have hfb : f.rank ≤ b.rank := by
    nth_rw 1 [h]
    rw [Matrix.mul_assoc]
    exact rank_mul_le_left _ _
  exact le_antisymm (ha.trans hfb) (hb.trans hfa)

lemma mo378699_iso_rank {B : Type u} [TopologicalSpace B] {E F : MatrixField B}
    (h : E.Isomorphic F) (b : B) : E.fiberDimension b = F.fiberDimension b := by
  obtain ⟨f, g, _, _, h⟩ := h
  obtain ⟨hf, _, hgf, hfg⟩ := h b
  exact mo378699_rank_mul hf hgf hfg

lemma mo378699_iso_maps {B : Type u} [TopologicalSpace B] {E F : MatrixField B}
    {f : B → Matrix (Fin F.size) (Fin E.size) ℂ}
    {g : B → Matrix (Fin E.size) (Fin F.size) ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ b, f b * E.matrix b = f b ∧ E.matrix b * g b = g b ∧
      g b * f b = E.matrix b ∧ f b * g b = F.matrix b) : E.Isomorphic F := by
  refine ⟨f, g, hf, hg, ?_⟩
  intro b
  obtain ⟨hp, hq, hgf, hfg⟩ := h b
  have h₁ : F.matrix b * f b = f b := by rw [← hfg, Matrix.mul_assoc, hgf, hp]
  have h₂ : g b * F.matrix b = g b := by rw [← hfg, ← Matrix.mul_assoc, hgf, hq]
  exact ⟨by rw [h₁, hp], by rw [hq, h₂], hgf, hfg⟩

lemma mo378699_iso_refl {B : Type u} [TopologicalSpace B] (E : ComplexBundle B) :
    E.val.Isomorphic E.val :=
  mo378699_iso_maps E.property.1 E.property.1 fun b =>
    ⟨E.property.2 b, E.property.2 b, E.property.2 b, E.property.2 b⟩

lemma mo378699_iso_symm {B : Type u} [TopologicalSpace B] {E F : MatrixField B}
    (h : E.Isomorphic F) : F.Isomorphic E := by
  obtain ⟨f, g, hf, hg, h⟩ := h
  exact ⟨g, f, hg, hf, fun b => ⟨(h b).2.1, (h b).1, (h b).2.2.2, (h b).2.2.1⟩⟩

lemma mo378699_iso_trans {B : Type u} [TopologicalSpace B] {E F G : MatrixField B}
    (hE : ∀ b, E.matrix b * E.matrix b = E.matrix b)
    (hF : ∀ b, F.matrix b * F.matrix b = F.matrix b)
    (h₁ : E.Isomorphic F) (h₂ : F.Isomorphic G) : E.Isomorphic G := by
  obtain ⟨f, g, hf, hg, hfg⟩ := h₁
  obtain ⟨j, k, hj, hk, hjk⟩ := h₂
  apply mo378699_iso_maps (hj.matrix_mul hf) (hg.matrix_mul hk)
  intro b
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hfg b
  obtain ⟨h₅, h₆, h₇, h₈⟩ := hjk b
  have hfp : f b * E.matrix b = f b := by
    conv_lhs => rw [h₁]
    rw [Matrix.mul_assoc (F.matrix b * f b), hE, ← h₁]
  have hpg : E.matrix b * g b = g b := by
    conv_lhs => rw [h₂]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hE, ← h₂]
  have hfj : j b * F.matrix b = j b := by
    conv_lhs => rw [h₅]
    rw [Matrix.mul_assoc (G.matrix b * j b), hF, ← h₅]
  have hff : F.matrix b * f b = f b := by rw [← h₄, Matrix.mul_assoc, h₃, hfp]
  refine ⟨by rw [Matrix.mul_assoc, hfp], by rw [← Matrix.mul_assoc, hpg], ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (k b), h₇, hff, h₃]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (f b), h₄, ← Matrix.mul_assoc, hfj, h₈]

noncomputable def mo378699_block {m n o p : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (D : Matrix (Fin o) (Fin p) ℂ) : Matrix (Fin (m + o)) (Fin (n + p)) ℂ :=
  (fromBlocks A 0 0 D).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

lemma mo378699_block_mul {m n o p q r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (D : Matrix (Fin o) (Fin p) ℂ)
    (B : Matrix (Fin n) (Fin q) ℂ) (E : Matrix (Fin p) (Fin r) ℂ) :
    mo378699_block A D * mo378699_block B E = mo378699_block (A * B) (D * E) := by
  unfold mo378699_block
  rw [submatrix_mul_equiv, fromBlocks_multiply]
  simp

lemma mo378699_block_cont {B : Type u} [TopologicalSpace B] {m n o p : ℕ}
    {A : B → Matrix (Fin m) (Fin n) ℂ} {D : B → Matrix (Fin o) (Fin p) ℂ}
    (ha : Continuous A) (hd : Continuous D) :
    Continuous (fun b => mo378699_block (A b) (D b)) :=
  mo378699_cont_submatrix (mo378699_cont_blocks ha continuous_const continuous_const hd)
    finSumFinEquiv.symm finSumFinEquiv.symm

lemma mo378699_sum_idem {B : Type u} {E F : MatrixField B}
    (hE : ∀ b, E.matrix b * E.matrix b = E.matrix b)
    (hF : ∀ b, F.matrix b * F.matrix b = F.matrix b) :
    ∀ b, (E.sum F).matrix b * (E.sum F).matrix b = (E.sum F).matrix b := by
  intro b
  change mo378699_block (E.matrix b) (F.matrix b) * mo378699_block (E.matrix b) (F.matrix b) = _
  rw [mo378699_block_mul, hE, hF]
  rfl

lemma mo378699_iso_sum {B : Type u} [TopologicalSpace B] {E F G H : MatrixField B}
    (h : E.Isomorphic F) (h' : G.Isomorphic H) : (E.sum G).Isomorphic (F.sum H) := by
  obtain ⟨f, g, hf, hg, hfg⟩ := h
  obtain ⟨j, k, hj, hk, hjk⟩ := h'
  refine ⟨(fun b => mo378699_block (f b) (j b)), (fun b => mo378699_block (g b) (k b)),
    mo378699_block_cont hf hj, mo378699_block_cont hg hk, ?_⟩
  intro b
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hfg b
  obtain ⟨h₅, h₆, h₇, h₈⟩ := hjk b
  change mo378699_block (f b) (j b) =
      mo378699_block (F.matrix b) (H.matrix b) * mo378699_block (f b) (j b) *
        mo378699_block (E.matrix b) (G.matrix b) ∧
    mo378699_block (g b) (k b) =
      mo378699_block (E.matrix b) (G.matrix b) * mo378699_block (g b) (k b) *
        mo378699_block (F.matrix b) (H.matrix b) ∧
    mo378699_block (g b) (k b) * mo378699_block (f b) (j b) =
      mo378699_block (E.matrix b) (G.matrix b) ∧
    mo378699_block (f b) (j b) * mo378699_block (g b) (k b) =
      mo378699_block (F.matrix b) (H.matrix b)
  simp only [mo378699_block_mul, h₃, h₄, h₇, h₈, ← h₁, ← h₂, ← h₅, ← h₆, and_self]

lemma mo378699_descend {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [Nonempty X] (E : ComplexBundle (X × Circle))
    (h : (E.val.pullback (fun x : X => (x, (1 : Circle)))).IsTrivial) :
    ∃ V : ComplexBundle (OnePoint (X × ℝ)), E.val.Isomorphic (V.val.pullback circleCollapse) := by
  obtain ⟨k, a, b, ha, hb, hab⟩ := h
  let n := E.val.size
  change X → Matrix (Fin k) (Fin n) ℂ at a
  change X → Matrix (Fin n) (Fin k) ℂ at b
  let P := E.val.matrix
  let S : X → Matrix (Fin n) (Fin n) ℂ := fun x => P (x, 1)
  let C : X → Matrix (Fin n) (Fin n) ℂ := fun x => 1 - S x
  let e : Fin (n + k) ≃ Fin n ⊕ Fin k := finSumFinEquiv.symm
  have hS : Continuous S := E.property.1.comp (continuous_id.prodMk continuous_const)
  have hC : Continuous C := continuous_const.sub hS
  have hS2 (x : X) : S x * S x = S x := E.property.2 (x, 1)
  have hba (x : X) : b x * a x = S x := (hab x).2.2.1
  have hab' (x : X) : a x * b x = 1 := (hab x).2.2.2
  have haS (x : X) : a x * S x = a x := by
    have hh : a x = (1 : Matrix (Fin k) (Fin k) ℂ) * a x * S x := (hab x).1
    simpa using hh.symm
  have hSb (x : X) : S x * b x = b x := by
    have hh : b x = S x * b x * (1 : Matrix (Fin k) (Fin k) ℂ) := (hab x).2.1
    simpa using hh.symm
  -- The complement of the slice projection and the trivialization give split maps.
  let L : X → Matrix (Fin (n + k)) (Fin n) ℂ := fun x => (fromRows (C x) (a x)).submatrix e id
  let R : X → Matrix (Fin n) (Fin (n + k)) ℂ := fun x => (fromCols (C x) (b x)).submatrix id e
  have hL : Continuous L := mo378699_cont_submatrix (mo378699_cont_rows hC ha) e id
  have hR : Continuous R := mo378699_cont_submatrix (mo378699_cont_cols hC hb) id e
  have hRL (x : X) : R x * L x = 1 := by
    change (fromCols (C x) (b x)).submatrix id e * (fromRows (C x) (a x)).submatrix e id = _
    rw [submatrix_mul_equiv, fromCols_mul_fromRows, submatrix_id_id, hba]
    dsimp [C]
    rw [sub_mul, mul_sub, mul_sub, hS2]
    simp
  let f : X × Circle → Matrix (Fin (n + k)) (Fin n) ℂ := fun p => L p.1 * P p
  let g : X × Circle → Matrix (Fin n) (Fin (n + k)) ℂ := fun p => P p * R p.1
  have hf : Continuous f := (hL.comp continuous_fst).matrix_mul E.property.1
  have hg : Continuous g := E.property.1.matrix_mul (hR.comp continuous_fst)
  have hfP (p : X × Circle) : f p * P p = f p := by
    dsimp [f]
    rw [Matrix.mul_assoc, E.property.2 p]
  have hPg (p : X × Circle) : P p * g p = g p := by
    dsimp [g]
    rw [← Matrix.mul_assoc, E.property.2 p]
  have hgf (p : X × Circle) : g p * f p = P p := by
    dsimp [f, g]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R p.1), hRL, one_mul, E.property.2 p]
  -- The split maps present the same image bundle in the larger trivial bundle.
  let Q : X × Circle → Matrix (Fin (n + k)) (Fin (n + k)) ℂ := fun p => f p * g p
  let Q₀ : Matrix (Fin (n + k)) (Fin (n + k)) ℂ :=
    (fromBlocks (0 : Matrix (Fin n) (Fin n) ℂ) 0 0 (1 : Matrix (Fin k) (Fin k) ℂ)).submatrix e e
  have hQ₂ (p : X × Circle) : Q p * Q p = Q p := by
    dsimp [Q]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (g p), hgf, ← Matrix.mul_assoc, hfP]
  have hslice (x : X) : Q (x, 1) = Q₀ := by
    have hc₁ : C x * S x = 0 := by simp [C, sub_mul, hS2]
    have hc₂ : S x * C x = 0 := by simp [C, mul_sub, hS2]
    have h₁ : f (x, 1) = (fromRows 0 (a x)).submatrix e id := by
      change (fromRows (C x) (a x)).submatrix e id * (S x).submatrix id id = _
      rw [show (id : Fin n → Fin n) = ⇑(Equiv.refl (Fin n)) from rfl, submatrix_mul_equiv]
      rw [fromRows_mul, hc₁, haS]
    have h₂ : g (x, 1) = (fromCols 0 (b x)).submatrix id e := by
      change (S x).submatrix id id * (fromCols (C x) (b x)).submatrix id e = _
      rw [show (id : Fin n → Fin n) = ⇑(Equiv.refl (Fin n)) from rfl, submatrix_mul_equiv]
      rw [mul_fromCols, hc₂, hSb]
    dsimp [Q, Q₀]
    rw [h₁, h₂, show (id : Fin n → Fin n) = ⇑(Equiv.refl (Fin n)) from rfl,
      submatrix_mul_equiv, fromRows_mul_fromCols, hab']
    simp
  -- The new projection takes the same value at every point of the collapsed slice.
  let v : OnePoint (X × ℝ) → Matrix (Fin (n + k)) (Fin (n + k)) ℂ :=
    OnePoint.rec Q₀ (fun p => Q (p.1, mo378699_chart p.2))
  have hvQ (p : X × Circle) : v (circleCollapse p) = Q p := by
    rcases p with ⟨x, z⟩
    by_cases hz : z = 1
    · subst z
      rw [mo378699_collapse_slice]
      exact (hslice x).symm
    · rw [mo378699_collapse_off _ hz]
      change Q (x, mo378699_chart (mo378699_coord z)) = Q (x, z)
      rw [mo378699_chart_coord hz]
  have hquot := mo378699_collapse_quotient (X := X)
  have hv : Continuous v :=
    hquot.continuous_iff.2 ((hf.matrix_mul hg).congr (fun p => (hvQ p).symm))
  have hv2 (q : OnePoint (X × ℝ)) : v q * v q = v q := by
    obtain ⟨p, rfl⟩ := hquot.surjective q
    rw [hvQ, hQ₂]
  let V : ComplexBundle (OnePoint (X × ℝ)) := ⟨⟨n + k, v⟩, hv, hv2⟩
  refine ⟨V, mo378699_iso_maps hf hg (fun p => ⟨hfP p, hPg p, hgf p, ?_⟩)⟩
  exact (hvQ p).symm

lemma mo378699_constant_trivial {B : Type u} [TopologicalSpace B] {n : ℕ}
    (P : Matrix (Fin n) (Fin n) ℂ) (hP : P * P = P) :
    (⟨n, fun _ => P⟩ : MatrixField B).IsTrivial := by
  let T := Matrix.toLin' P
  let k := Module.finrank ℂ T.range
  let e : T.range ≃ₗ[ℂ] (Fin k → ℂ) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi, Fintype.card_fin])
  let f : Matrix (Fin k) (Fin n) ℂ := Matrix.toLin'.symm (e.toLinearMap.comp T.rangeRestrict)
  let g : Matrix (Fin n) (Fin k) ℂ := Matrix.toLin'.symm (T.range.subtype.comp e.symm.toLinearMap)
  have hgf : g * f = P := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    simp only [f, g, LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    change ((e.symm (e (T.rangeRestrict x))) : Fin n → ℂ) = T x
    rw [e.symm_apply_apply]
    rfl
  have hfix (x : T.range) : T x.val = x.val := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    exact LinearMap.congr_fun (by simpa only [Matrix.toLin'_mul] using congrArg Matrix.toLin' hP) y
  have hfg : f * g = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    simp only [f, g, LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    change e (T.rangeRestrict (e.symm x).val) = x
    rw [show T.rangeRestrict (e.symm x).val = e.symm x from Subtype.ext (hfix (e.symm x))]
    exact e.apply_symm_apply x
  refine ⟨k, mo378699_iso_maps (f := fun _ => f) (g := fun _ => g)
    continuous_const continuous_const (fun _ => ?_)⟩
  change f * P = f ∧ P * g = g ∧ g * f = P ∧ f * g = 1
  exact ⟨by rw [← hgf, ← Matrix.mul_assoc, hfg, Matrix.one_mul],
    by rw [← hgf, Matrix.mul_assoc, hfg, Matrix.mul_one], hgf, hfg⟩

universe v

def mo378699_bundle_pull {A : Type u} {B : Type v} [TopologicalSpace A] [TopologicalSpace B]
    (E : ComplexBundle B) {f : A → B} (hf : Continuous f) : ComplexBundle A :=
  ⟨E.val.pullback f, E.property.1.comp hf, fun a => E.property.2 (f a)⟩

lemma mo378699_slice_trivial {X : Type u} [TopologicalSpace X]
    (E : ComplexBundle (OnePoint (X × ℝ))) :
    ((E.val.pullback circleCollapse).pullback (fun x : X => (x, (1 : Circle)))).IsTrivial := by
  have h : (E.val.pullback circleCollapse).pullback (fun x : X => (x, (1 : Circle))) =
      ⟨E.val.size, fun _ => E.val.matrix OnePoint.infty⟩ := by
    simp only [MatrixField.pullback, Function.comp_def, mo378699_collapse_slice]
  rw [h]
  exact mo378699_constant_trivial _ (E.property.2 _)

lemma mo378699_represents_congr {B : Type u} [TopologicalSpace B] (D : BundleDifference B)
    {E F E' F' : ComplexBundle B} (hE : E.val.Isomorphic E'.val)
    (hF : F.val.Isomorphic F'.val) (h : D.represents E.val F.val) :
    D.represents E'.val F'.val := by
  obtain ⟨H, h⟩ := h
  refine ⟨H, ?_⟩
  have hleft := mo378699_iso_sum
    (mo378699_iso_sum (mo378699_iso_refl D.positive) (mo378699_iso_symm hF))
    (mo378699_iso_refl H)
  have hright := mo378699_iso_sum (mo378699_iso_sum hE (mo378699_iso_refl D.negative))
    (mo378699_iso_refl H)
  have h₁ := mo378699_sum_idem (mo378699_sum_idem D.positive.property.2 F'.property.2) H.property.2
  have h₂ := mo378699_sum_idem (mo378699_sum_idem D.positive.property.2 F.property.2) H.property.2
  have h₃ := mo378699_sum_idem (mo378699_sum_idem E.property.2 D.negative.property.2) H.property.2
  exact mo378699_iso_trans h₁ h₃ (mo378699_iso_trans h₁ h₂ hleft h) hright

theorem OMA.solution : type_of% @OMA.S_mo_378699.main := by
  classical
  intro X _ _ _ D
  constructor
  · rintro ⟨V, hred, hrep⟩
    refine ⟨mo378699_bundle_pull V.positive mo378699_collapse_cont,
      mo378699_bundle_pull V.negative mo378699_collapse_cont,
      mo378699_slice_trivial V.positive, mo378699_slice_trivial V.negative, ?_, hrep⟩
    intro x
    change V.positive.val.fiberDimension (circleCollapse (x, 1)) =
      V.negative.val.fiberDimension (circleCollapse (x, 1))
    rw [mo378699_collapse_slice]
    exact hred
  · rintro ⟨E, F, hE, hF, hrank, hrep⟩
    by_cases hX : Nonempty X
    · let _ : Nonempty X := hX
      obtain ⟨V, hV⟩ := mo378699_descend E hE
      obtain ⟨W, hW⟩ := mo378699_descend F hF
      refine ⟨⟨V, W⟩, ?_, ?_⟩
      · obtain ⟨x⟩ := hX
        have hp := mo378699_iso_rank hV (x, 1)
        have hn := mo378699_iso_rank hW (x, 1)
        change E.val.fiberDimension (x, 1) =
          V.val.fiberDimension (circleCollapse (x, 1)) at hp
        change F.val.fiberDimension (x, 1) =
          W.val.fiberDimension (circleCollapse (x, 1)) at hn
        rw [mo378699_collapse_slice] at hp hn
        exact hp.symm.trans ((hrank x).trans hn)
      · exact mo378699_represents_congr D
          (E' := mo378699_bundle_pull V mo378699_collapse_cont)
          (F' := mo378699_bundle_pull W mo378699_collapse_cont) hV hW hrep
    · let Z : ComplexBundle (OnePoint (X × ℝ)) :=
        ⟨⟨0, fun _ => 0⟩, continuous_const, fun _ => zero_mul _⟩
      refine ⟨⟨Z, Z⟩, rfl, D.positive, ?_⟩
      refine ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const, ?_⟩
      intro p
      exact ((not_nonempty_iff.mp hX).false p.1).elim
