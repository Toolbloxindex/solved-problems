module

public import SierksmaTv42.Defs
public import SierksmaTv42.SharpWitness
public import SierksmaTv42.F4Field
public import SierksmaTv42.HomologyRank
public import SierksmaTv42.ParityReplacement
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Order.LiminfLimsup

/-!
# Exact Rank Computation and Proof of Theorem 2 (`thm:highdim`)

This module formalizes Section 5 of the paper and proves **Theorem 2 (`thm:highdim`)**:

1. **Simplex-and-barycenter nearby regular array (`exists_regular_simplex_words`)**:
   Every qualifying rooted word of `liftConfig (simplexBarycenterConfig d)` permutes
   `{1, w, w^2}` on each of the `m = d + 1` vertex triples and has affinely independent
   lifted vectors (`affDet ≠ 0`) with strictly positive barycentric weights, so both
   successes and failures persist in a small neighborhood in `(E m)^{3m + 1}`; hence
   there exists a regular array `u*` having the exact same `6^m` qualifying words.
2. **Single-triple subspace `U ⊂ V_3` (Eqs. 5.1 & 5.2)**:
   `p_1 = x + z`, `p_2 = y + z`, `q_1 = y(x + z)`, `q_2 = x(y + z)` satisfy the exact
   translation relations Eq. (5.1) and yield the nondegenerate anti-diagonal Gram
   matrix Eq. (5.2), verified directly in the kernel by `decide`.
3. **Tensor subspace `D = U^{⊗ m} ⊂ V_{3m}` and Eq. (5.3)**:
   `formB u*` is nondegenerate on `D`, `L_op|_{D}` is self-adjoint, `D` decomposes
   into `2^m` translation-invariant copies of `V_m`, and
   `rank(formB u* |_{D ∩ ker L}) = dim D - 2 * rank(L|_D) = 2 ^ (m + (m + 1) / 2)`.
4. **Theorem 2 (`theorem_highdim`, `theorem_highdim_Tv`, `theorem_highdim_liminf`)**:
   For every `d ≥ 1` (`m = d + 1`) and every configuration `a` of `3m + 1` points in `ℝ^d`,
   `2 ^ (m + (m + 1) / 2) ≤ 6 * tverbergCount 4 a`,
   `2 ^ (m + (m + 1) / 2) ≤ 6 * Tv 4 d`, and
   `Real.sqrt 8 ≤ Filter.liminf (fun d : ℕ => (Tv 4 d : ℝ) ^ (1 / (d : ℝ))) Filter.atTop`.
-/

@[expose] public section

namespace SierksmaTv42

open scoped BigOperators Matrix Topology

/-! ### 1. Triple indexing and simplex-and-barycenter qualifying rooted words -/

/-- Equivalence between `Fin m × Fin 3` and `Fin (3 * m)` grouping vertex triples consecutively:
`(v, r) ↦ 3 * v + r`. -/
def tripleIdxEquiv (m : ℕ) : Fin m × Fin 3 ≃ Fin (3 * m) where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun i := (⟨i.val / 3, by omega⟩, ⟨i.val % 3, by omega⟩)
  left_inv p := by
    rcases p with ⟨v, r⟩
    ext
    · simp; omega
    · simp
  right_inv i := by
    ext; simp; omega

theorem tripleIdxEquiv_succ_eq_vertexCopy (d : ℕ) (v : Fin (d + 1)) (r : Fin 3) :
    (tripleIdxEquiv (d + 1) (v, r)).succ = vertexCopy d v r := by
  ext; simp [tripleIdxEquiv, vertexCopy]

/-- Equivalence between `IsTriplePerm` on a single triple `Fin 3 → F4` and bijecting into `{1, w, w^2}`. -/
def IsSinglePerm (x : Fin 3 → F4) : Prop :=
  ({x 0, x 1, x 2} : Finset F4) = F4.nonzeroFinset

instance (x : Fin 3 → F4) : Decidable (IsSinglePerm x) :=
  inferInstanceAs (Decidable (_ = _))

/-- A rooted word `c : Fin (3m) → F_4` is a triple-permutation word if on every triple `v : Fin m`,
the three entries `(c_{v,0}, c_{v,1}, c_{v,2})` form `{1, w, w^2}`. -/
def IsTriplePerm {m : ℕ} (c : Fin (3 * m) → F4) : Prop :=
  ∀ v : Fin m, IsSinglePerm (fun r => c (tripleIdxEquiv m (v, r)))

instance {m : ℕ} (c : Fin (3 * m) → F4) : Decidable (IsTriplePerm c) :=
  Fintype.decidableForallFintype

theorem isTriplePerm_iff_forall_single {m : ℕ} (c : Fin (3 * m) → F4) :
    IsTriplePerm c ↔ ∀ v : Fin m, IsSinglePerm (fun r => c (tripleIdxEquiv m (v, r))) :=
  Iff.rfl

theorem isSinglePerm_props {x : Fin 3 → F4} (hx : IsSinglePerm x) :
    (∀ r : Fin 3, x r ≠ 0) ∧ Function.Injective x ∧
    (∀ y : F4, y ≠ 0 → ∃ r : Fin 3, x r = y) := by
  have hmem : ∀ r : Fin 3, x r ∈ F4.nonzeroFinset := by
    intro r
    rw [← hx]
    fin_cases r <;> simp
  have hne0 : ∀ r : Fin 3, x r ≠ 0 := fun r => F4.mem_nonzeroFinset_iff.mp (hmem r)
  have hsurj : ∀ y : F4, y ≠ 0 → ∃ r : Fin 3, x r = y := by
    intro y hy
    have hy' : y ∈ ({x 0, x 1, x 2} : Finset F4) := hx.symm ▸ F4.mem_nonzeroFinset_iff.mpr hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
    rcases hy' with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hinj : Function.Injective x := by
    have himg : (Finset.univ : Finset (Fin 3)).image x = {x 0, x 1, x 2} := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨r, rfl⟩; fin_cases r <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    have hcard : ((Finset.univ : Finset (Fin 3)).image x).card = (Finset.univ : Finset (Fin 3)).card := by
      rw [himg, hx, F4.card_nonzeroFinset]; simp
    have hinjOn := Finset.injOn_of_card_image_eq hcard
    intro r1 r2 heq
    exact hinjOn (Finset.mem_univ r1) (Finset.mem_univ r2) heq
  exact ⟨hne0, hinj, hsurj⟩

/-- Exact characterization of qualifying rooted words for `simplexBarycenterConfig d` (Remark 1.3). -/
theorem qualifies_simplexBarycenter_iff (d : ℕ) (c : Fin (3 * (d + 1)) → F4) :
    Qualifies (liftConfig (simplexBarycenterConfig d)) c ↔ IsTriplePerm c := by
  rw [qualifies_liftConfig_iff, isTverbergPartition_simplexBarycenter_iff]
  constructor
  · rintro ⟨hne, hsharp⟩ v
    rcases hsharp with ⟨hpart, h0mem, hmeet⟩
    have hcf0 : colorFiber c 0 = {0} := by
      have h0in : colorFiber c 0 ∈ wordPartition c :=
        Finset.mem_image_of_mem _ (Finset.mem_univ 0)
      by_contra hne_s
      exact Finset.disjoint_left.mp (hpart.2.2.1 h0in h0mem hne_s)
        (zero_mem_colorFiber_zero c) (Finset.mem_singleton_self 0)
    have hsub : ({c (tripleIdxEquiv (d + 1) (v, 0)), c (tripleIdxEquiv (d + 1) (v, 1)),
        c (tripleIdxEquiv (d + 1) (v, 2))} : Finset F4) ⊆ F4.nonzeroFinset := by
      intro y hy
      rw [F4.mem_nonzeroFinset_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      intro h0
      have hcontra : ∀ r : Fin 3, c (tripleIdxEquiv (d + 1) (v, r)) ≠ 0 := by
        intro r hr
        have hm : (tripleIdxEquiv (d + 1) (v, r)).succ ∈ colorFiber c 0 := by
          simp [colorFiber, hr]
        rw [hcf0, Finset.mem_singleton] at hm
        exact Fin.succ_ne_zero _ hm
      rcases hy with rfl | rfl | rfl
      · exact hcontra 0 h0
      · exact hcontra 1 h0
      · exact hcontra 2 h0
    apply Finset.Subset.antisymm hsub
    intro y hy
    have hy0 : y ≠ 0 := F4.mem_nonzeroFinset_iff.mp hy
    have hcfy_mem : colorFiber c y ∈ wordPartition c :=
      Finset.mem_image_of_mem _ (Finset.mem_univ y)
    have hcfy_ne : colorFiber c y ≠ {0} := by
      intro heq
      have h0in : (0 : Fin (3 * (d + 1) + 1)) ∈ colorFiber c y := heq ▸ Finset.mem_singleton_self 0
      rw [mem_colorFiber_iff, rootExt_zero] at h0in
      exact hy0 h0in.symm
    have hcard1 := hmeet (colorFiber c y) hcfy_mem hcfy_ne v
    rcases Finset.card_eq_one.mp hcard1 with ⟨j, hj⟩
    have hj_in : j ∈ colorFiber c y ∩ vertexFiber d v := hj ▸ Finset.mem_singleton_self j
    rcases Finset.mem_inter.mp hj_in with ⟨hjy, hjv⟩
    rcases Finset.mem_image.mp hjv with ⟨r, _, rfl⟩
    rw [← tripleIdxEquiv_succ_eq_vertexCopy d v r, mem_colorFiber_iff, rootExt_succ] at hjy
    rw [← hjy]
    fin_cases r <;> simp
  · intro hperm
    have hcf0 : colorFiber c 0 = {0} := by
      ext j
      simp only [mem_colorFiber_iff, Finset.mem_singleton]
      refine Fin.cases ?_ ?_ j
      · simp
      · intro idx
        simp only [rootExt_succ, Fin.succ_ne_zero, iff_false]
        let vr := (tripleIdxEquiv (d + 1)).symm idx
        have hidx : tripleIdxEquiv (d + 1) vr = idx := (tripleIdxEquiv (d + 1)).apply_symm_apply idx
        rw [← hidx]
        exact (isSinglePerm_props (hperm vr.1)).1 vr.2
    have hmeet_y : ∀ (y : F4) (hy : y ≠ 0) (v : Fin (d + 1)),
        (colorFiber c y ∩ vertexFiber d v).card = 1 := by
      intro y hy v
      rcases (isSinglePerm_props (hperm v)).2.2 y hy with ⟨r0, hr0⟩
      have heq : colorFiber c y ∩ vertexFiber d v = {vertexCopy d v r0} := by
        ext j
        simp only [Finset.mem_inter, mem_colorFiber_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hjy, hjv⟩
          rcases Finset.mem_image.mp hjv with ⟨r, _, rfl⟩
          rw [← tripleIdxEquiv_succ_eq_vertexCopy d v r, rootExt_succ] at hjy
          have hrr0 : r = r0 := (isSinglePerm_props (hperm v)).2.1 (hjy.trans hr0.symm)
          rw [hrr0]
        · rintro rfl
          refine ⟨?_, Finset.mem_image.mpr ⟨r0, Finset.mem_univ _, rfl⟩⟩
          rw [← tripleIdxEquiv_succ_eq_vertexCopy d v r0, rootExt_succ]
          exact hr0
      rw [heq, Finset.card_singleton]
    have hne : ∀ y : F4, (colorFiber c y).Nonempty := by
      intro y
      by_cases hy : y = 0
      · subst hy; exact ⟨0, zero_mem_colorFiber_zero c⟩
      · have h1 := hmeet_y y hy 0
        rcases Finset.card_pos.mp (by rw [h1]; exact Nat.one_pos) with ⟨j, hj⟩
        exact ⟨j, (Finset.mem_inter.mp hj).1⟩
    refine ⟨hne, (isPartitionInto_wordPartition_iff c).mpr hne, ?_, ?_⟩
    · rw [← hcf0]; exact Finset.mem_image_of_mem _ (Finset.mem_univ 0)
    · intro S hS hSne v
      rcases Finset.mem_image.mp hS with ⟨y, _, rfl⟩
      have hy0 : y ≠ 0 := by intro h; subst h; exact hSne hcf0
      exact hmeet_y y hy0 v

/-- For every `IsTriplePerm c`, the `3(d+1) + 1` lifted vectors of `simplexBarycenterConfig d`
are affinely independent (`affDet ≠ 0`) with unique strictly positive barycentric weights. -/
theorem affDet_simplexBarycenter_ne_zero (d : ℕ) {c : Fin (3 * (d + 1)) → F4}
    (hc : IsTriplePerm c) :
    let u0 := liftConfig (simplexBarycenterConfig d)
    let v : Fin (3 * (d + 1) + 1) → E (d + 1) := fun j => rho (d + 1) (rootExt c j) (u0 j)
    affDet v ≠ 0 ∧
    ∃ w : Fin (3 * (d + 1) + 1) → ℝ,
      (∀ j, 0 < w j) ∧ (∑ j, w j = 1) ∧ (∑ j, w j • v j = 0) := by
  intro u0 v
  have hcf0 : colorFiber c 0 = {0} := by
    ext j
    simp only [mem_colorFiber_iff, Finset.mem_singleton]
    refine Fin.cases ?_ ?_ j
    · simp
    · intro idx
      simp only [rootExt_succ, Fin.succ_ne_zero, iff_false]
      let vr := (tripleIdxEquiv (d + 1)).symm idx
      have hidx : tripleIdxEquiv (d + 1) vr = idx := (tripleIdxEquiv (d + 1)).apply_symm_apply idx
      rw [← hidx]
      exact (isSinglePerm_props (hc vr.1)).1 vr.2
  have haff : affDet v ≠ 0 := by
    rw [affDet_ne_zero_iff_eq_zero]
    intro w hw_sum hw_vec
    let a := simplexBarycenterConfig d
    let S : Fin (d + 1) → F4 → ℝ := fun i x => ∑ j ∈ colorFiber c x, w j * homPt (a j) i
    have hS_eq : ∀ i : Fin (d + 1), ∀ x : F4, S i x = (1 / 4 : ℝ) * ∑ j, w j * homPt (a j) i := by
      intro i x
      have hcomp : (∑ j : Fin (3 * (d + 1) + 1), w j • v j).1 i x = 0 := by
        rw [hw_vec]; rfl
      have hcoe : ∀ (s : Finset (Fin (3 * (d + 1) + 1))) (f : Fin (3 * (d + 1) + 1) → E (d + 1)),
          (∑ j ∈ s, f j).1 i x = ∑ j ∈ s, (f j).1 i x := by
        intro s f
        induction s using Finset.cons_induction with
        | empty => simp
        | cons _ _ _ _ => simp
      rw [hcoe] at hcomp
      have hrewrite : ∀ j : Fin (3 * (d + 1) + 1),
          (w j • v j).1 i x =
          (if rootExt c j = x then w j * homPt (a j) i else 0) -
            (1 / 4 : ℝ) * (w j * homPt (a j) i) := by
        intro j
        simp only [v, u0, a, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, rho_apply,
          liftConfig, liftPoint, vZero_add]
        by_cases hj : rootExt c j = x
        · simp [hj]; ring
        · have hj' : x ≠ rootExt c j := Ne.symm hj
          simp [hj, hj']; ring
      simp_rw [hrewrite] at hcomp
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hcomp
      have hfilt : (∑ j : Fin (3 * (d + 1) + 1),
          if rootExt c j = x then w j * homPt (a j) i else 0) = S i x := by
        rw [← Finset.sum_filter]; rfl
      rw [hfilt] at hcomp
      linarith
    have hw0 : w 0 = 0 := by
      have h0 := hS_eq 0 0
      have htot0 : ∑ j : Fin (3 * (d + 1) + 1), w j * homPt (a j) 0 = 0 := by
        have : ∀ j, w j * homPt (a j) 0 = w j := fun j => by simp [homPt]
        simp_rw [this]; exact hw_sum
      rw [htot0, mul_zero] at h0
      simp only [S, hcf0, Finset.sum_singleton, homPt, Fin.cons_zero, mul_one] at h0
      exact h0
    have hS_zero : ∀ i x, S i x = 0 := by
      intro i x
      rw [hS_eq i x, ← hS_eq i 0]
      simp [S, hcf0, hw0]
    -- For every `x ≠ 0`, each vertex `v_idx` appears once in `colorFiber c x`.
    have hw_nz : ∀ (v_idx : Fin (d + 1)) (r : Fin 3), w (vertexCopy d v_idx r) = 0 := by
      intro v_idx r
      let x : F4 := c (tripleIdxEquiv (d + 1) (v_idx, r))
      have hx0 : x ≠ 0 := (isSinglePerm_props (hc v_idx)).1 r
      -- Map each vertex `u : Fin (d + 1)` to its unique index `pick u ∈ colorFiber c x`.
      have hpick_ex : ∀ u : Fin (d + 1), ∃ r' : Fin 3, c (tripleIdxEquiv (d + 1) (u, r')) = x :=
        fun u => (isSinglePerm_props (hc u)).2.2 x hx0
      choose pick hpick using hpick_ex
      have hcfx : colorFiber c x = Finset.univ.image (fun u : Fin (d + 1) => vertexCopy d u (pick u)) := by
        ext j
        simp only [mem_colorFiber_iff, Finset.mem_image, Finset.mem_univ, true_and]
        refine Fin.cases ?_ ?_ j
        · simp only [rootExt_zero, hx0.symm, false_iff, not_exists]
          intro u h
          have := congrArg Fin.val h
          simp [vertexCopy] at this
        · intro idx
          let ur := (tripleIdxEquiv (d + 1)).symm idx
          have hur : tripleIdxEquiv (d + 1) ur = idx := (tripleIdxEquiv (d + 1)).apply_symm_apply idx
          rw [← hur, tripleIdxEquiv_succ_eq_vertexCopy]
          simp only [← tripleIdxEquiv_succ_eq_vertexCopy, rootExt_succ]
          constructor
          · intro hcx
            refine ⟨ur.1, ?_⟩
            have hrr : pick ur.1 = ur.2 := (isSinglePerm_props (hc ur.1)).2.1 ((hpick ur.1).trans hcx.symm)
            rw [hrr]
          · rintro ⟨u, hu⟩
            have hv_eq : u = ur.1 ∧ pick u = ur.2 := by
              have hval : 3 * u.val + (pick u).val + 1 = 3 * ur.1.val + ur.2.val + 1 :=
                congrArg Fin.val hu
              exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            rw [← hv_eq.2, ← hv_eq.1, hpick u]
      have hpick_inj : Function.Injective (fun u : Fin (d + 1) => vertexCopy d u (pick u)) := by
        intro u1 u2 heq
        have hval := congrArg Fin.val heq
        simp only [vertexCopy, Fin.val_mk] at hval
        exact Fin.ext (by omega)
      have hsum_v : ∀ i : Fin (d + 1),
          ∑ u : Fin (d + 1), w (vertexCopy d u (pick u)) * homPt (simplexVertex d u) i = 0 := by
        intro i
        have h0 := hS_zero i x
        simp only [S, hcfx, Finset.sum_image (fun u1 _ u2 _ h => hpick_inj h)] at h0
        have ha_eq : ∀ u : Fin (d + 1), a (vertexCopy d u (pick u)) = simplexVertex d u := by
          intro u
          simp only [a, simplexBarycenterConfig, vertexCopy]
          have hne : 3 * u.val + (pick u).val + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          congr 1; apply Fin.ext; simp; omega
        simpa [ha_eq] using h0
      have hw_succ : ∀ k : Fin d, w (vertexCopy d k.succ (pick k.succ)) = 0 := by
        intro k
        have h := hsum_v k.succ
        have hterm : ∀ u : Fin (d + 1),
            w (vertexCopy d u (pick u)) * homPt (simplexVertex d u) k.succ =
            if u = k.succ then w (vertexCopy d u (pick u)) else 0 := by
          intro u
          simp only [homPt, Fin.cons_succ]
          refine Fin.cases ?_ ?_ u
          · simp [simplexVertex, (Fin.succ_ne_zero k).symm]
          · intro u'
            simp only [simplexVertex, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
              Nat.add_sub_cancel, Pi.single_apply, Fin.succ_inj]
            by_cases hku : k = u'
            · subst hku; simp
            · have hku' : u' ≠ k := Ne.symm hku
              simp [hku, hku']
        simp_rw [hterm] at h
        simpa using h
      have hw_zero_v : w (vertexCopy d 0 (pick 0)) = 0 := by
        have h := hsum_v 0
        have h1 : ∀ u : Fin (d + 1),
            w (vertexCopy d u (pick u)) * homPt (simplexVertex d u) 0 =
            w (vertexCopy d u (pick u)) := fun u => by simp [homPt]
        simp_rw [h1, Fin.sum_univ_succ] at h
        have hrest : ∑ k : Fin d, w (vertexCopy d k.succ (pick k.succ)) = 0 :=
          Finset.sum_eq_zero fun k _ => hw_succ k
        linarith
      have hpick_r : pick v_idx = r :=
        (isSinglePerm_props (hc v_idx)).2.1 (hpick v_idx)
      rw [← hpick_r]
      refine Fin.cases hw_zero_v hw_succ v_idx
    funext j
    refine Fin.cases hw0 ?_ j
    intro idx
    let vr := (tripleIdxEquiv (d + 1)).symm idx
    have hidx : tripleIdxEquiv (d + 1) vr = idx := (tripleIdxEquiv (d + 1)).apply_symm_apply idx
    rw [← hidx, tripleIdxEquiv_succ_eq_vertexCopy]
    exact hw_nz vr.1 vr.2
  refine ⟨haff, ?_⟩
  -- Explicit strictly positive convex weights: `w 0 = 1/4`, `w j.succ = 1 / (4 * (d + 1))`.
  let mR : ℝ := ((d + 1 : ℕ) : ℝ)
  have hmR_pos : 0 < mR := by positivity
  let w : Fin (3 * (d + 1) + 1) → ℝ := fun j =>
    if j = 0 then (1 : ℝ) / 4 else (1 : ℝ) / (4 * mR)
  refine ⟨w, fun j => by simp only [w]; split_ifs <;> positivity, ?_, ?_⟩
  · rw [Fin.sum_univ_succ]
    simp only [w, ↓reduceIte, Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    have hmne : mR ≠ 0 := ne_of_gt hmR_pos
    have hmR_eq : (d : ℝ) + 1 = mR := by simp [mR]
    rw [hmR_eq]
    field_simp [hmne]
    ring
  · apply Subtype.ext; funext i x
    have hcoe : ∀ (s : Finset (Fin (3 * (d + 1) + 1))) (f : Fin (3 * (d + 1) + 1) → E (d + 1)),
        (∑ j ∈ s, f j).1 i x = ∑ j ∈ s, (f j).1 i x := by
      intro s f
      induction s using Finset.cons_induction with
      | empty => simp
      | cons _ _ _ _ => simp
    rw [hcoe]
    -- Use the same column-sum identity: `S i y = (1 / 4) * homPt (simplexBarycenter d) i` for ALL `y : F_4`!
    have hpart : ∑ j : Fin (3 * (d + 1) + 1), (w j • v j).1 i x =
        ∑ y : F4, ∑ j ∈ colorFiber c y, (w j • v j).1 i x := by
      rw [← Finset.sum_biUnion]
      · rw [biUnion_colorFiber c]
      · intro y1 _ y2 _ hne; exact pairwiseDisjoint_colorFiber c y1 y2 hne
    rw [hpart]
    have hfiber_val : ∀ y : F4,
        ∑ j ∈ colorFiber c y, (w j • v j).1 i x =
        (1 / 4 : ℝ) * homPt (simplexBarycenter d) i * vZero (x + y) := by
      intro y
      have hterm : ∀ j ∈ colorFiber c y,
          (w j • v j).1 i x = vZero (x + y) * (w j * homPt (simplexBarycenterConfig d j) i) := by
        intro j hj
        have hjy : rootExt c j = y := mem_colorFiber_iff.mp hj
        simp only [v, u0, SetLike.val_smul, Pi.smul_apply, smul_eq_mul, rho_apply, liftConfig,
          liftPoint, hjy]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      suffices hcol : ∑ j ∈ colorFiber c y, w j * homPt (simplexBarycenterConfig d j) i =
          (1 / 4 : ℝ) * homPt (simplexBarycenter d) i by
        rw [hcol]; ring
      by_cases hy : y = 0
      · subst hy
        simp [hcf0, w, simplexBarycenterConfig]
      · have hpick_ex : ∀ u : Fin (d + 1), ∃ r' : Fin 3, c (tripleIdxEquiv (d + 1) (u, r')) = y :=
          fun u => (isSinglePerm_props (hc u)).2.2 y hy
        choose pick hpick using hpick_ex
        have hcfy : colorFiber c y = Finset.univ.image (fun u : Fin (d + 1) => vertexCopy d u (pick u)) := by
          ext j
          simp only [mem_colorFiber_iff, Finset.mem_image, Finset.mem_univ, true_and]
          refine Fin.cases ?_ ?_ j
          · simp only [rootExt_zero, Ne.symm hy, false_iff, not_exists]
            intro u h
            have := congrArg Fin.val h
            simp [vertexCopy] at this
          · intro idx
            let ur := (tripleIdxEquiv (d + 1)).symm idx
            have hur : tripleIdxEquiv (d + 1) ur = idx := (tripleIdxEquiv (d + 1)).apply_symm_apply idx
            rw [← hur, tripleIdxEquiv_succ_eq_vertexCopy]
            simp only [← tripleIdxEquiv_succ_eq_vertexCopy, rootExt_succ]
            constructor
            · intro hcy
              refine ⟨ur.1, ?_⟩
              have hrr : pick ur.1 = ur.2 := (isSinglePerm_props (hc ur.1)).2.1 ((hpick ur.1).trans hcy.symm)
              rw [hrr]
            · rintro ⟨u, hu⟩
              have hv_eq : u = ur.1 ∧ pick u = ur.2 := by
                have hval : 3 * u.val + (pick u).val + 1 = 3 * ur.1.val + ur.2.val + 1 :=
                  congrArg Fin.val hu
                exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
              rw [← hv_eq.2, ← hv_eq.1, hpick u]
        have hpick_inj : Function.Injective (fun u : Fin (d + 1) => vertexCopy d u (pick u)) := by
          intro u1 u2 heq
          have hval := congrArg Fin.val heq
          simp only [vertexCopy, Fin.val_mk] at hval
          exact Fin.ext (by omega)
        rw [hcfy, Finset.sum_image (fun u1 _ u2 _ h => hpick_inj h)]
        have ha_eq : ∀ u : Fin (d + 1),
            simplexBarycenterConfig d (vertexCopy d u (pick u)) = simplexVertex d u := by
          intro u
          simp only [simplexBarycenterConfig, vertexCopy]
          have hne : 3 * u.val + (pick u).val + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceDIte]
          congr 1; apply Fin.ext; simp; omega
        have hw_eq : ∀ u : Fin (d + 1), w (vertexCopy d u (pick u)) = 1 / (4 * mR) := by
          intro u
          have hne : vertexCopy d u (pick u) ≠ 0 := by
            intro h; have := congrArg Fin.val h; simp [vertexCopy] at this
          simp [w, hne]
        simp_rw [ha_eq, hw_eq, ← Finset.mul_sum]
        refine Fin.cases ?_ ?_ i
        · simp only [homPt, Fin.cons_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]
          have hmne : mR ≠ 0 := ne_of_gt hmR_pos
          change 1 / (4 * mR) * mR = 1 / 4
          field_simp [hmne]
        · intro k
          simp only [homPt, Fin.cons_succ, simplexBarycenter]
          have hsum_k : ∑ u : Fin (d + 1), simplexVertex d u k = 1 := by
            rw [Fin.sum_univ_succ]
            have h0 : simplexVertex d 0 k = 0 := by simp [simplexVertex]
            have hterm' : ∀ u' : Fin d, simplexVertex d u'.succ k = if u' = k then 1 else 0 := by
              intro u'
              simp only [simplexVertex, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte,
                Nat.add_sub_cancel, Pi.single_apply]
              by_cases hku : k = u'
              · subst hku; simp
              · simp [hku, Ne.symm hku]
            rw [h0, zero_add]
            simp_rw [hterm']
            simp
          rw [hsum_k, mul_one]
          change 1 / (4 * mR) = 1 / 4 * (1 / mR)
          ring
    simp_rw [hfiber_val, ← Finset.mul_sum]
    have hzero_sum : ∑ y : F4, vZero (x + y) = 0 := by
      have hbij := F4.add_right_bijective x
      have h1 : ∑ y : F4, vZero (x + y) = ∑ y : F4, vZero (y + x) :=
        Finset.sum_congr rfl fun y _ => by rw [add_comm]
      rw [h1, Fintype.sum_bijective (fun y => y + x) hbij _ _ (fun _ => rfl)]
      exact sum_vZero
    rw [hzero_sum, mul_zero]
    rfl

/-- Helper: finite sums of continuous `ℝ`-valued functions are continuous. -/
private theorem continuous_sum_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
  | cons a s ha ih =>
    have hrew : (fun x => ∑ i ∈ Finset.cons a s ha, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_cons ha
    rw [hrew]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- Helper: finite products of continuous `ℝ`-valued functions are continuous. -/
private theorem continuous_prod_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using (continuous_const : Continuous (fun _ : X => (1 : ℝ)))
  | cons a s ha ih =>
    have hrew : (fun x => ∏ i ∈ Finset.cons a s ha, f i x) =
        fun x => f a x * ∏ i ∈ s, f i x := by
      funext x; exact Finset.prod_cons ha
    rw [hrew]
    exact (hf a (Finset.mem_cons_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))

/-- Continuity of `Matrix.det` from entrywise continuity. -/
private theorem continuous_matrix_det {n : ℕ} {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, Continuous (fun x => M x i j)) :
    Continuous (fun x => (M x).det) := by
  have hrew : (fun x => (M x).det) =
      fun x => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M x (σ i) i := by
    funext x; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine continuous_sum_real _ _ fun σ _ => continuous_const.mul ?_
  exact continuous_prod_real _ _ fun i _ => hM (σ i) i

/-- Continuity of an entry `(Matrix.adjugate (M x)) i j` from entrywise continuity. -/
private theorem continuous_matrix_adjugate_entry {n : ℕ} {X : Type*} [TopologicalSpace X]
    {M : X → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, Continuous (fun x => M x i j)) (i j : Fin n) :
    Continuous (fun x => Matrix.adjugate (M x) i j) := by
  have hrew : (fun x => Matrix.adjugate (M x) i j) =
      fun x => ((M x).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext x; exact Matrix.adjugate_apply (M x) i j
  rw [hrew]
  refine continuous_matrix_det fun r c => ?_
  by_cases hr : r = j
  · subst hr
    have hfun : (fun x : X => (M x).updateRow r (Pi.single i (1 : ℝ)) r c) =
        fun _ : X => (Pi.single i (1 : ℝ) : Fin n → ℝ) c := by
      funext x; simp [Matrix.updateRow_self]
    rw [hfun]; exact continuous_const
  · have hfun : (fun x => (M x).updateRow j (Pi.single i (1 : ℝ)) r c) =
        fun x => M x r c := by
      funext x; simp [Matrix.updateRow_ne hr]
    rw [hfun]; exact hM r c

/-- **Nearby regular array with exact `6^m` qualifying words** (Section 5, first paragraph):
For every `d : ℕ`, there exists a regular array `u* : Fin (3(d+1) + 1) → E (d + 1)` such that
`Qualifies u* c ↔ IsTriplePerm c` for all rooted words `c : Fin (3(d+1)) → F_4`. -/
theorem exists_regular_simplex_words (d : ℕ) :
    ∃ uStar : Fin (3 * (d + 1) + 1) → E (d + 1),
      IsRegular uStar ∧
      ∀ c : Fin (3 * (d + 1)) → F4, Qualifies uStar c ↔ IsTriplePerm c := by
  let u0 : Fin (3 * (d + 1) + 1) → E (d + 1) := liftConfig (simplexBarycenterConfig d)
  -- For each `IsTriplePerm c`, `{ u | Qualifies u c }` contains an open neighborhood of `u0`.
  have hopen_succ : ∀ c : Fin (3 * (d + 1)) → F4, IsTriplePerm c →
      ∃ V : Set (Fin (3 * (d + 1) + 1) → E (d + 1)),
        IsOpen V ∧ u0 ∈ V ∧ ∀ u ∈ V, Qualifies u c := by
    intro c hc
    let M (u : Fin (3 * (d + 1) + 1) → E (d + 1)) :
        Matrix (Fin (3 * (d + 1) + 1)) (Fin (3 * (d + 1) + 1)) ℝ :=
      fun j k => Fin.cons (α := fun _ => ℝ) (1 : ℝ)
        (eCoordEquiv (d + 1) (rho (d + 1) (rootExt c j) (u j))) k
    have hM_cont : ∀ j k, Continuous (fun u => M u j k) := by
      intro j k
      refine Fin.cases ?_ ?_ k
      · simp only [M, Fin.cons_zero]; exact continuous_const
      · intro r
        simp only [M, Fin.cons_succ]
        exact (continuous_apply r).comp ((continuous_eCoordEquiv (d + 1)).comp
          ((continuous_rho (d + 1) (rootExt c j)).comp (continuous_apply j)))
    have hdet_cont : Continuous (fun u => (M u).det) := continuous_matrix_det hM_cont
    have hprod_cont : ∀ j : Fin (3 * (d + 1) + 1),
        Continuous (fun u => (M u).det * Matrix.adjugate (M u) 0 j) := fun j =>
      hdet_cont.mul (continuous_matrix_adjugate_entry hM_cont 0 j)
    let V : Set (Fin (3 * (d + 1) + 1) → E (d + 1)) :=
      { u | (M u).det ≠ 0 } ∩
      ⋂ j : Fin (3 * (d + 1) + 1), { u | 0 < (M u).det * Matrix.adjugate (M u) 0 j }
    have hV_open : IsOpen V :=
      (isOpen_ne.preimage hdet_cont).inter
        (isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (hprod_cont j))
    -- Helper: whenever `(M u).det ≠ 0`, `w j := (M u).det⁻¹ * adjugate (M u) 0 j` satisfies
    -- `∑ j, w j = 1` and `∑ j, w j • rho ... (u j) = 0`.
    have hw_sol : ∀ u : Fin (3 * (d + 1) + 1) → E (d + 1), (M u).det ≠ 0 →
        let w : Fin (3 * (d + 1) + 1) → ℝ := fun j => (M u).det⁻¹ * Matrix.adjugate (M u) 0 j
        (∑ j, w j = 1) ∧ (∑ j, w j • rho (d + 1) (rootExt c j) (u j) = 0) := by
      intro u hdet w
      have hmul : Matrix.adjugate (M u) * M u = (M u).det • (1 : Matrix _ _ ℝ) :=
        Matrix.adjugate_mul (M u)
      have hrow : ∀ k : Fin (3 * (d + 1) + 1),
          ∑ j, w j * M u j k = if (0 : Fin (3 * (d + 1) + 1)) = k then 1 else 0 := by
        intro k
        have hent := congrFun (congrFun hmul 0) k
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hent
        have h1 : ∑ j, w j * M u j k = (M u).det⁻¹ * ∑ j, Matrix.adjugate (M u) 0 j * M u j k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [w]; ring
        rw [h1, hent]
        split_ifs
        · rw [mul_one, inv_mul_cancel₀ hdet]
        · rw [mul_zero, mul_zero]
      constructor
      · have h0 := hrow 0
        simp only [↓reduceIte, M, Fin.cons_zero, mul_one] at h0
        exact h0
      · apply (eCoordEquiv (d + 1)).injective
        rw [map_sum, map_zero]
        funext r
        rw [Finset.sum_apply, Pi.zero_apply]
        have hr := hrow r.succ
        simp only [(Fin.succ_ne_zero r).symm, ↓reduceIte, M, Fin.cons_succ] at hr
        simpa [map_smul, Pi.smul_apply, smul_eq_mul] using hr
    -- Verify `u0 ∈ V`.
    have hu0_mem : u0 ∈ V := by
      obtain ⟨haff0, w0, hw0_pos, hw0_sum, hw0_vec⟩ := affDet_simplexBarycenter_ne_zero d hc
      have hdet0 : (M u0).det ≠ 0 := haff0
      obtain ⟨hw1_sum, hw1_vec⟩ := hw_sol u0 hdet0
      let w1 : Fin (3 * (d + 1) + 1) → ℝ := fun j => (M u0).det⁻¹ * Matrix.adjugate (M u0) 0 j
      have hdiff_eq : w1 - w0 = 0 := by
        refine (affDet_ne_zero_iff_eq_zero _).mp haff0 (w1 - w0) ?_ ?_
        · have hrew : (∑ j, (w1 - w0) j) = (∑ j, w1 j) - (∑ j, w0 j) := by
            rw [← Finset.sum_sub_distrib]; rfl
          rw [hrew, hw1_sum, hw0_sum, sub_self]
        · have hrew : (∑ j, (w1 - w0) j • rho (d + 1) (rootExt c j) (u0 j)) =
              (∑ j, w1 j • rho (d + 1) (rootExt c j) (u0 j)) -
              (∑ j, w0 j • rho (d + 1) (rootExt c j) (u0 j)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by
              rw [Pi.sub_apply]
              exact sub_smul (w1 j) (w0 j) (rho (d + 1) (rootExt c j) (u0 j))
          rw [hrew, hw1_vec, hw0_vec, sub_self]
      have hw1_eq_w0 : ∀ j, w1 j = w0 j := fun j => sub_eq_zero.mp (congrFun hdiff_eq j)
      refine ⟨hdet0, Set.mem_iInter.mpr fun j => ?_⟩
      change 0 < (M u0).det * Matrix.adjugate (M u0) 0 j
      have hsq : (M u0).det * Matrix.adjugate (M u0) 0 j = ((M u0).det * (M u0).det) * w0 j := by
        rw [← hw1_eq_w0 j]
        simp only [w1]
        field_simp [hdet0]
      rw [hsq]
      exact mul_pos (mul_self_pos.mpr hdet0) (hw0_pos j)
    -- Verify `∀ u ∈ V, Qualifies u c`.
    have hV_qual : ∀ u ∈ V, Qualifies u c := by
      intro u hu
      rcases hu with ⟨hdet, hpos_all⟩
      obtain ⟨hw_sum, hw_vec⟩ := hw_sol u hdet
      let w : Fin (3 * (d + 1) + 1) → ℝ := fun j => (M u).det⁻¹ * Matrix.adjugate (M u) 0 j
      have hw_nonneg : ∀ j, 0 ≤ w j := by
        intro j
        have hpos : 0 < (M u).det * Matrix.adjugate (M u) 0 j := Set.mem_iInter.mp hpos_all j
        have hrew : w j = ((M u).det * (M u).det)⁻¹ * ((M u).det * Matrix.adjugate (M u) 0 j) := by
          simp only [w]; field_simp [hdet]
        rw [hrew]
        exact le_of_lt (mul_pos (inv_pos.mpr (mul_self_pos.mpr hdet)) hpos)
      rw [Qualifies, mem_convexHull_range_iff_exists_weights]
      exact ⟨w, hw_nonneg, hw_sum, hw_vec⟩
    exact ⟨V, hV_open, hu0_mem, hV_qual⟩
  -- Intersect the open neighborhoods for all `IsTriplePerm c` and complements for `¬ IsTriplePerm c`.
  choose V_of hV_open hV_mem hV_qual using hopen_succ
  let good : Finset (Fin (3 * (d + 1)) → F4) := Finset.univ.filter IsTriplePerm
  let bad : Finset (Fin (3 * (d + 1)) → F4) := Finset.univ.filter (fun c => ¬ IsTriplePerm c)
  let W_open : Set (Fin (3 * (d + 1) + 1) → E (d + 1)) :=
    (⋂ c ∈ good, if h : IsTriplePerm c then V_of c h else Set.univ) ∩
    (⋂ c ∈ bad, { u | ¬ Qualifies u c })
  have hW_open : IsOpen W_open := by
    refine (isOpen_biInter_finset fun c _ => ?_).inter
      (isOpen_biInter_finset fun c _ => (isClosed_qualifies c).isOpen_compl)
    split_ifs with h
    · exact hV_open c h
    · exact isOpen_univ
  have hu0_W : u0 ∈ W_open := by
    refine ⟨Set.mem_iInter₂.mpr fun c hc => ?_, Set.mem_iInter₂.mpr fun c hc => ?_⟩
    · have hperm : IsTriplePerm c := (Finset.mem_filter.mp hc).2
      simp only [hperm, ↓reduceDIte]
      exact hV_mem c hperm
    · have hnot : ¬ IsTriplePerm c := (Finset.mem_filter.mp hc).2
      exact fun hq => hnot ((qualifies_simplexBarycenter_iff d c).mp hq)
  -- Pick a regular array inside `W_open` using density of `IsRegular`.
  obtain ⟨uStar, huStar_W, huStar_reg⟩ :=
    (isOpen_and_dense_isRegular (d + 1)).2.inter_open_nonempty W_open hW_open ⟨u0, hu0_W⟩
  refine ⟨uStar, huStar_reg, fun c => ?_⟩
  by_cases hperm : IsTriplePerm c
  · have hc_good : c ∈ good := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperm⟩
    have hm := Set.mem_iInter₂.mp huStar_W.1 c hc_good
    simp only [hperm, ↓reduceDIte] at hm
    exact ⟨fun _ => hperm, fun _ => hV_qual c hperm uStar hm⟩
  · have hc_bad : c ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hperm⟩
    have hnot : ¬ Qualifies uStar c := Set.mem_iInter₂.mp huStar_W.2 c hc_bad
    exact ⟨fun hq => (hnot hq).elim, fun hp => (hperm hp).elim⟩

/-! ### 2. Single-triple subspace `U ⊂ V_3` (Eqs. 5.1 & 5.2) -/

/-- The four basis elements of `U ⊂ V_3 = MLPoly 3`:
- `tp false false = p_1 = x + z`
- `tp true false  = p_2 = y + z`
- `tp false true  = q_1 = y(x + z) = xy + yz`
- `tp true true   = q_2 = x(y + z) = xy + xz` -/
def tp (α b : Bool) : MLPoly 3 :=
  match α, b with
  | false, false => mlBasis {0} + mlBasis {2}
  | true, false  => mlBasis {1} + mlBasis {2}
  | false, true  => mlBasis {0, 1} + mlBasis {1, 2}
  | true, true   => mlBasis {0, 1} + mlBasis {0, 2}

/-- **Eq. (5.1) (Translation action on `U`)**:
`p_α(x + t) = p_α(x)` and `q_α(x + t) = q_α(x) + t * p_α(x)` for all `x : Fin 3 → F_4`, `t : F_4`. -/
theorem tp_translate (α : Bool) (t : F4) (x : Fin 3 → F4) :
    evalML (tp α false) (fun r => x r + t) = evalML (tp α false) x ∧
    evalML (tp α true) (fun r => x r + t) = evalML (tp α true) x + t * evalML (tp α false) x := by
  revert α t x
  decide

/-- **Eq. (5.2) (Single-triple Gram matrix on `U`)**:
Summing over the `6` permutations of `{1, w, w^2}` gives the nondegenerate anti-diagonal pairing
`⟨tp α1 b1, tp α2 b2⟩_1 = 1` iff `α2 = !α1` and `b2 = !b1`. -/
theorem single_triple_gram (α1 b1 α2 b2 : Bool) :
    (∑ x : Fin 3 → F4,
      if IsSinglePerm x then evalML (tp α1 b1) x * evalML (tp α2 b2) x else 0) =
    if α2 = !α1 ∧ b2 = !b1 then 1 else 0 := by
  revert α1 b1 α2 b2
  decide

/-- Single-triple self-adjointness of translation `τ_t` on `U` with respect to the `{1, w, w^2}`
permutation inner product. -/
theorem single_triple_tau_selfAdj (t : F4) (α1 b1 α2 b2 : Bool) :
    (∑ x : Fin 3 → F4,
      if IsSinglePerm x then
        evalML (tp α1 b1) (fun r => x r + t) * evalML (tp α2 b2) x
      else 0) =
    (∑ x : Fin 3 → F4,
      if IsSinglePerm x then
        evalML (tp α1 b1) x * evalML (tp α2 b2) (fun r => x r + t)
      else 0) := by
  revert t α1 b1 α2 b2
  decide

/-! ### 3. Tensor subspace `D = U^{⊗ m} ⊂ V_{3m}` and exact rank formula Eq. (5.3) -/

/-- Slice of a subset `S : Finset (Fin (3m))` onto triple `v : Fin m`. -/
def tripleSlice {m : ℕ} (S : Finset (Fin (3 * m))) (v : Fin m) : Finset (Fin 3) :=
  Finset.univ.filter (fun r : Fin 3 => tripleIdxEquiv m (v, r) ∈ S)

/-- Reassemble `g : Fin m → Finset (Fin 3)` into a subset of `Fin (3m)`. -/
def tripleAssemble {m : ℕ} (g : Fin m → Finset (Fin 3)) : Finset (Fin (3 * m)) :=
  Finset.univ.filter (fun i : Fin (3 * m) =>
    ((tripleIdxEquiv m).symm i).2 ∈ g ((tripleIdxEquiv m).symm i).1)

theorem tripleSlice_assemble {m : ℕ} (g : Fin m → Finset (Fin 3)) :
    tripleSlice (tripleAssemble g) = g := by
  funext v; ext r
  simp [tripleSlice, tripleAssemble]

theorem tripleAssemble_slice {m : ℕ} (S : Finset (Fin (3 * m))) :
    tripleAssemble (tripleSlice S) = S := by
  ext i
  simp [tripleSlice, tripleAssemble]

/-- Tensor product `⨂_{v : Fin m} f v` in `MLPoly (3 * m)`. -/
def tensorProdML {m : ℕ} (f : Fin m → MLPoly 3) : MLPoly (3 * m) :=
  fun S => ∏ v : Fin m, f v (tripleSlice S v)

/-- Evaluation of a tensor product factors over the `m` triples. -/
theorem evalML_tensorProdML {m : ℕ} (f : Fin m → MLPoly 3) (c : Fin (3 * m) → F4) :
    evalML (tensorProdML f) c =
      ∏ v : Fin m, evalML (f v) (fun r => c (tripleIdxEquiv m (v, r))) := by
  simp only [evalML, tensorProdML]
  rw [Fintype.prod_sum]
  refine Finset.sum_bij (fun S _ => tripleSlice S)
    (fun _ _ => Finset.mem_univ _)
    (fun S1 _ S2 _ h => by rw [← tripleAssemble_slice S1, ← tripleAssemble_slice S2, h])
    (fun g _ => ⟨tripleAssemble g, Finset.mem_univ _, tripleSlice_assemble g⟩)
    (fun S _ => ?_)
  rw [Finset.prod_mul_distrib]
  congr 1
  -- Factor `∏ i ∈ S, c i = ∏ v, ∏ r ∈ tripleSlice S v, c (tripleIdxEquiv m (v, r))`.
  rw [Finset.prod_sigma']
  refine Finset.prod_bij (fun i _ => ⟨((tripleIdxEquiv m).symm i).1, ((tripleIdxEquiv m).symm i).2⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, tripleSlice, Finset.mem_filter]
    simpa using hi
  · intro i1 _ i2 _ heq
    simp only [Sigma.mk.inj_iff] at heq
    have hp : (tripleIdxEquiv m).symm i1 = (tripleIdxEquiv m).symm i2 :=
      Prod.ext heq.1 (eq_of_heq heq.2)
    exact (tripleIdxEquiv m).symm.injective hp
  · rintro ⟨v, r⟩ hvr
    simp only [Finset.mem_sigma, Finset.mem_univ, true_and, tripleSlice, Finset.mem_filter] at hvr
    refine ⟨tripleIdxEquiv m (v, r), hvr, ?_⟩
    simp
  · intro i _
    simp

/-- Basis vectors `b_{α, S} ∈ D = U^{⊗ m}` indexed by `α : Fin m → Bool` and `S : Finset (Fin m)`:
at triple `v`, places `q_{α v}` if `v ∈ S` and `p_{α v}` if `v ∉ S`. -/
def basisD (m : ℕ) (α : Fin m → Bool) (S : Finset (Fin m)) : MLPoly (3 * m) :=
  tensorProdML (fun v => tp (α v) (decide (v ∈ S)))

private theorem evalML_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MLPoly n) (c : Fin n → F4) :
    evalML (∑ i ∈ s, f i) c = ∑ i ∈ s, evalML (f i) c := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [evalML]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, evalML_add, ih]

/-- Product evaluation of `formB u*` on any two basis vectors `basisD m α1 S1`, `basisD m α2 S2`
when `u*` has exact qualifying words `IsTriplePerm`. -/
theorem formB_basisD {m : ℕ} {uStar : Fin (3 * m + 1) → E m}
    (hu : ∀ c : Fin (3 * m) → F4, Qualifies uStar c ↔ IsTriplePerm c)
    (α1 α2 : Fin m → Bool) (S1 S2 : Finset (Fin m)) :
    formB uStar (basisD m α1 S1) (basisD m α2 S2) =
      if α2 = (fun v => !(α1 v)) ∧ S2 = S1ᶜ then 1 else 0 := by
  let eC : (Fin (3 * m) → F4) ≃ (Fin m → (Fin 3 → F4)) :=
    { toFun := fun c v r => c (tripleIdxEquiv m (v, r))
      invFun := fun x i => x ((tripleIdxEquiv m).symm i).1 ((tripleIdxEquiv m).symm i).2
      left_inv := fun c => by funext i; simp
      right_inv := fun x => by funext v r; simp }
  have hform : formB uStar (basisD m α1 S1) (basisD m α2 S2) =
      ∑ x : Fin m → (Fin 3 → F4),
        ∏ v : Fin m,
          if IsSinglePerm (x v) then
            evalML (tp (α1 v) (decide (v ∈ S1))) (x v) *
            evalML (tp (α2 v) (decide (v ∈ S2))) (x v)
          else 0 := by
    rw [formB, ← eC.symm.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hq : Qualifies uStar (eC.symm x) ↔ ∀ v : Fin m, IsSinglePerm (x v) := by
      rw [hu, isTriplePerm_iff_forall_single]
      refine forall_congr' fun v => ?_
      have hfun : (fun r => eC.symm x (tripleIdxEquiv m (v, r))) = x v := by
        funext r; simp [eC]
      rw [hfun]
    have he1 : evalML (basisD m α1 S1) (eC.symm x) =
        ∏ v : Fin m, evalML (tp (α1 v) (decide (v ∈ S1))) (x v) := by
      rw [basisD, evalML_tensorProdML]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hfun : (fun r => eC.symm x (tripleIdxEquiv m (v, r))) = x v := by
        funext r; simp [eC]
      rw [hfun]
    have he2 : evalML (basisD m α2 S2) (eC.symm x) =
        ∏ v : Fin m, evalML (tp (α2 v) (decide (v ∈ S2))) (x v) := by
      rw [basisD, evalML_tensorProdML]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hfun : (fun r => eC.symm x (tripleIdxEquiv m (v, r))) = x v := by
        funext r; simp [eC]
      rw [hfun]
    by_cases hall : ∀ v : Fin m, IsSinglePerm (x v)
    · have hh : hInd uStar (eC.symm x) = 1 := by simp [hInd, hq.mpr hall]
      rw [hh, one_mul, he1, he2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [hall v]
    · have hh : hInd uStar (eC.symm x) = 0 := by simp [hInd, hq, hall]
      rw [hh, zero_mul, zero_mul]
      push Not at hall
      rcases hall with ⟨v0, hv0⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ v0) (by simp [hv0])
  rw [hform]
  rw [← Fintype.prod_sum (fun v y =>
    if IsSinglePerm y then
      evalML (tp (α1 v) (decide (v ∈ S1))) y * evalML (tp (α2 v) (decide (v ∈ S2))) y
    else 0)]
  have hfac : ∀ v : Fin m,
      (∑ y : Fin 3 → F4,
        if IsSinglePerm y then
          evalML (tp (α1 v) (decide (v ∈ S1))) y * evalML (tp (α2 v) (decide (v ∈ S2))) y
        else 0) =
      if α2 v = !(α1 v) ∧ decide (v ∈ S2) = !(decide (v ∈ S1)) then 1 else 0 :=
    fun v => single_triple_gram (α1 v) (decide (v ∈ S1)) (α2 v) (decide (v ∈ S2))
  simp_rw [hfac]
  by_cases hcond : α2 = (fun v => !(α1 v)) ∧ S2 = S1ᶜ
  · rcases hcond with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    refine Finset.prod_eq_one fun v _ => ?_
    by_cases hv : v ∈ S1 <;> simp [hv]
  · simp only [hcond, ↓reduceIte]
    have hex : ∃ v : Fin m, ¬ (α2 v = !(α1 v) ∧ decide (v ∈ S2) = !(decide (v ∈ S1))) := by
      by_contra hall
      push Not at hall
      apply hcond
      refine ⟨funext fun v => (hall v).1, ?_⟩
      ext v
      have h2 := (hall v).2
      by_cases hv : v ∈ S1 <;> simp [hv] at h2 ⊢ <;> exact h2
    rcases hex with ⟨v0, hv0⟩
    exact Finset.prod_eq_zero (Finset.mem_univ v0) (by simp [hv0])

/-- Translation self-adjointness on `basisD m`:
`formB u* (tauOp (3m) t (basisD m α1 S1)) (basisD m α2 S2) = formB u* (basisD m α1 S1) (tauOp (3m) t (basisD m α2 S2))`. -/
theorem formB_tauOp_basisD_selfAdj {m : ℕ} {uStar : Fin (3 * m + 1) → E m}
    (hu : ∀ c : Fin (3 * m) → F4, Qualifies uStar c ↔ IsTriplePerm c)
    (t : F4) (α1 α2 : Fin m → Bool) (S1 S2 : Finset (Fin m)) :
    formB uStar (tauOp (3 * m) t (basisD m α1 S1)) (basisD m α2 S2) =
    formB uStar (basisD m α1 S1) (tauOp (3 * m) t (basisD m α2 S2)) := by
  let eC : (Fin (3 * m) → F4) ≃ (Fin m → (Fin 3 → F4)) :=
    { toFun := fun c v r => c (tripleIdxEquiv m (v, r))
      invFun := fun x i => x ((tripleIdxEquiv m).symm i).1 ((tripleIdxEquiv m).symm i).2
      left_inv := fun c => by funext i; simp
      right_inv := fun x => by funext v r; simp }
  have hside : ∀ (t1 t2 : F4),
      formB uStar (tauOp (3 * m) t1 (basisD m α1 S1)) (tauOp (3 * m) t2 (basisD m α2 S2)) =
      ∏ v : Fin m, ∑ y : Fin 3 → F4,
        if IsSinglePerm y then
          evalML (tp (α1 v) (decide (v ∈ S1))) (fun r => y r + t1) *
          evalML (tp (α2 v) (decide (v ∈ S2))) (fun r => y r + t2)
        else 0 := by
    intro t1 t2
    rw [formB, ← eC.symm.sum_comp, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hq : Qualifies uStar (eC.symm x) ↔ ∀ v : Fin m, IsSinglePerm (x v) := by
      rw [hu, isTriplePerm_iff_forall_single]
      refine forall_congr' fun v => ?_
      have hfun : (fun r => eC.symm x (tripleIdxEquiv m (v, r))) = x v := by
        funext r; simp [eC]
      rw [hfun]
    have he1 : evalML (tauOp (3 * m) t1 (basisD m α1 S1)) (eC.symm x) =
        ∏ v : Fin m, evalML (tp (α1 v) (decide (v ∈ S1))) (fun r => x v r + t1) := by
      rw [evalML_tauOp, basisD, evalML_tensorProdML]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hfun : (fun r => eC.symm x (tripleIdxEquiv m (v, r)) + t1) = fun r => x v r + t1 := by
        funext r; simp [eC]
      rw [hfun]
    have he2 : evalML (tauOp (3 * m) t2 (basisD m α2 S2)) (eC.symm x) =
        ∏ v : Fin m, evalML (tp (α2 v) (decide (v ∈ S2))) (fun r => x v r + t2) := by
      rw [evalML_tauOp, basisD, evalML_tensorProdML]
      refine Finset.prod_congr rfl fun v _ => ?_
      have hfun : (fun r => eC.symm x (tripleIdxEquiv m (v, r)) + t2) = fun r => x v r + t2 := by
        funext r; simp [eC]
      rw [hfun]
    by_cases hall : ∀ v : Fin m, IsSinglePerm (x v)
    · have hh : hInd uStar (eC.symm x) = 1 := by simp [hInd, hq.mpr hall]
      rw [hh, one_mul, he1, he2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [hall v]
    · have hh : hInd uStar (eC.symm x) = 0 := by simp [hInd, hq, hall]
      rw [hh, zero_mul, zero_mul]
      push Not at hall
      rcases hall with ⟨v0, hv0⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ v0) (by simp [hv0])
  have h0L : tauOp (3 * m) 0 (basisD m α2 S2) = basisD m α2 S2 := by
    apply evalML_injective; funext c; simp [evalML_tauOp]
  have h0R : tauOp (3 * m) 0 (basisD m α1 S1) = basisD m α1 S1 := by
    apply evalML_injective; funext c; simp [evalML_tauOp]
  calc formB uStar (tauOp (3 * m) t (basisD m α1 S1)) (basisD m α2 S2)
      = formB uStar (tauOp (3 * m) t (basisD m α1 S1)) (tauOp (3 * m) 0 (basisD m α2 S2)) := by
          rw [h0L]
    _ = ∏ v : Fin m, ∑ y : Fin 3 → F4,
          if IsSinglePerm y then
            evalML (tp (α1 v) (decide (v ∈ S1))) (fun r => y r + t) *
            evalML (tp (α2 v) (decide (v ∈ S2))) (fun r => y r + 0)
          else 0 := hside t 0
    _ = ∏ v : Fin m, ∑ y : Fin 3 → F4,
          if IsSinglePerm y then
            evalML (tp (α1 v) (decide (v ∈ S1))) (fun r => y r + 0) *
            evalML (tp (α2 v) (decide (v ∈ S2))) (fun r => y r + t)
          else 0 := by
          refine Finset.prod_congr rfl fun v _ => ?_
          simpa using single_triple_tau_selfAdj t (α1 v) (decide (v ∈ S1)) (α2 v) (decide (v ∈ S2))
    _ = formB uStar (tauOp (3 * m) 0 (basisD m α1 S1)) (tauOp (3 * m) t (basisD m α2 S2)) :=
          (hside 0 t).symm
    _ = formB uStar (basisD m α1 S1) (tauOp (3 * m) t (basisD m α2 S2)) := by rw [h0R]

/-- Action of `tauOp (3 * m) t` on `basisD m α S`: matches `tauOp m t (mlBasis S)` exactly! -/
theorem tauOp_basisD (m : ℕ) (t : F4) (α : Fin m → Bool) (S : Finset (Fin m)) :
    tauOp (3 * m) t (basisD m α S) =
      ∑ T ∈ S.powerset, t ^ (S.card - T.card) • basisD m α T := by
  apply evalML_injective
  funext c
  rw [evalML_tauOp, evalML_sum, basisD, evalML_tensorProdML]
  have hfac : ∀ v : Fin m,
      evalML (tp (α v) (decide (v ∈ S))) (fun r => c (tripleIdxEquiv m (v, r)) + t) =
      if v ∈ S then
        evalML (tp (α v) true) (fun r => c (tripleIdxEquiv m (v, r))) +
          t * evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r)))
      else
        evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r))) := by
    intro v
    by_cases hv : v ∈ S
    · simp only [hv, decide_true, ↓reduceIte]
      exact (tp_translate (α v) t (fun r => c (tripleIdxEquiv m (v, r)))).2
    · simp only [hv, decide_false, ↓reduceIte]
      exact (tp_translate (α v) t (fun r => c (tripleIdxEquiv m (v, r)))).1
  simp_rw [hfac]
  -- Split the product over `Fin m` into `S` and `Sᶜ`, then expand `∏_{v ∈ S} (q_v + t p_v)`.
  have hpart : (Finset.univ : Finset (Fin m)) = S ∪ Sᶜ := by ext v; simp
  have hdisj : Disjoint S Sᶜ := disjoint_compl_right
  conv_lhs => rw [hpart, Finset.prod_union hdisj]
  have hS_prod :
      (∏ v ∈ S, if v ∈ S then
          evalML (tp (α v) true) (fun r => c (tripleIdxEquiv m (v, r))) +
            t * evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r)))
        else evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r)))) =
      ∑ T ∈ S.powerset,
        (∏ v ∈ T, evalML (tp (α v) true) (fun r => c (tripleIdxEquiv m (v, r)))) *
        (∏ v ∈ S \ T, (t * evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r))))) := by
    have h1 : (∏ v ∈ S, if v ∈ S then
          evalML (tp (α v) true) (fun r => c (tripleIdxEquiv m (v, r))) +
            t * evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r)))
        else evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r)))) =
        ∏ v ∈ S, (evalML (tp (α v) true) (fun r => c (tripleIdxEquiv m (v, r))) +
          t * evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r)))) :=
      Finset.prod_congr rfl fun v hv => by simp [hv]
    rw [h1, Finset.prod_add]
  have hSc_prod :
      (∏ v ∈ Sᶜ, if v ∈ S then
          evalML (tp (α v) true) (fun r => c (tripleIdxEquiv m (v, r))) +
            t * evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r)))
        else evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r)))) =
      ∏ v ∈ Sᶜ, evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r))) :=
    Finset.prod_congr rfl fun v hv => by
      have : v ∉ S := Finset.mem_compl.mp hv
      simp [this]
  rw [hS_prod, hSc_prod, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTS : T ⊆ S := Finset.mem_powerset.mp hT
  rw [evalML_smul, basisD, evalML_tensorProdML, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_sdiff_of_subset hTS]
  have hsplit_T :
      (∏ v : Fin m, evalML (tp (α v) (decide (v ∈ T))) (fun r => c (tripleIdxEquiv m (v, r)))) =
      (∏ v ∈ T, evalML (tp (α v) true) (fun r => c (tripleIdxEquiv m (v, r)))) *
      ((∏ v ∈ S \ T, evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r)))) *
       (∏ v ∈ Sᶜ, evalML (tp (α v) false) (fun r => c (tripleIdxEquiv m (v, r))))) := by
    have hun1 : (Finset.univ : Finset (Fin m)) = T ∪ ((S \ T) ∪ Sᶜ) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl, true_iff]
      by_cases hvT : v ∈ T
      · exact Or.inl hvT
      · by_cases hvS : v ∈ S
        · exact Or.inr (Or.inl ⟨hvS, hvT⟩)
        · exact Or.inr (Or.inr hvS)
    have hd1 : Disjoint T ((S \ T) ∪ Sᶜ) := by
      rw [Finset.disjoint_left]
      intro v hvT h2
      rcases Finset.mem_union.mp h2 with hST | hSc
      · exact (Finset.mem_sdiff.mp hST).2 hvT
      · exact (Finset.mem_compl.mp hSc) (hTS hvT)
    have hd2 : Disjoint (S \ T) Sᶜ := by
      rw [Finset.disjoint_left]
      intro v hST hSc
      exact (Finset.mem_compl.mp hSc) (Finset.mem_sdiff.mp hST).1
    conv_lhs => rw [hun1, Finset.prod_union hd1, Finset.prod_union hd2]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => by simp [hv]
    · congr 1
      · refine Finset.prod_congr rfl fun v hv => by
          have : v ∉ T := (Finset.mem_sdiff.mp hv).2
          simp [this]
      · refine Finset.prod_congr rfl fun v hv => by
          have : v ∉ T := fun h => (Finset.mem_compl.mp hv) (hTS h)
          simp [this]
  rw [hsplit_T]
  ring

/-- Linear embedding `embedD m : ((Fin m → Bool) → MLPoly m) →ₗ[F4] MLPoly (3 * m)` realizing
`D = U^{⊗ m}` as `2^m` explicit copies of `V_m = MLPoly m`. -/
def embedD (m : ℕ) : ((Fin m → Bool) → MLPoly m) →ₗ[F4] MLPoly (3 * m) where
  toFun F := ∑ α : Fin m → Bool, ∑ S : Finset (Fin m), F α S • basisD m α S
  map_add' F G := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r F := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- `embedD m` intertwines `tauOp m t` coordinatewise with `tauOp (3 * m) t`. -/
theorem tauOp_embedD (m : ℕ) (t : F4) (F : (Fin m → Bool) → MLPoly m) :
    tauOp (3 * m) t (embedD m F) = embedD m (fun α => tauOp m t (F α)) := by
  simp only [embedD, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, tauOp_basisD]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hL : ∀ P : MLPoly m,
      ∑ S : Finset (Fin m), P S • ∑ T ∈ S.powerset, t ^ (S.card - T.card) • basisD m α T =
      ∑ T : Finset (Fin m), (tauOp m t P T) • basisD m α T := by
    intro P
    have hstep1 : (∑ S : Finset (Fin m), P S • ∑ T ∈ S.powerset, t ^ (S.card - T.card) • basisD m α T) =
        ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          if T ⊆ S then (P S * t ^ (S.card - T.card)) • basisD m α T else 0 := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.smul_sum, ← Finset.sum_filter]
      have hfeq : Finset.univ.filter (fun T : Finset (Fin m) => T ⊆ S) = S.powerset := by
        ext T; simp
      rw [hfeq]
      refine Finset.sum_congr rfl fun T _ => by rw [smul_smul]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [tauOp, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_smul, ← Finset.sum_filter]
  exact hL (F α)

/-- `embedD m` intertwines `L_op m` coordinatewise with `L_op (3 * m)`. -/
theorem L_op_embedD (m : ℕ) (F : (Fin m → Bool) → MLPoly m) :
    L_op (3 * m) (embedD m F) = embedD m (fun α => L_op m (F α)) := by
  simp only [L_op, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    tauOp_embedD]
  have hadd : ∀ G H : (Fin m → Bool) → MLPoly m,
      embedD m G + embedD m H = embedD m (fun α => G α + H α) := fun G H =>
    (map_add (embedD m) G H).symm
  have hsmul : ∀ (r : F4) (G : (Fin m → Bool) → MLPoly m),
      r • embedD m G = embedD m (fun α => r • G α) := fun r G =>
    (map_smul (embedD m) r G).symm
  rw [hadd, hadd, hsmul, hadd]

/-- Exact formula for `formB u* (embedD m F) (embedD m G)` when `u*` has qualifying words `IsTriplePerm`. -/
theorem formB_embedD {m : ℕ} {uStar : Fin (3 * m + 1) → E m}
    (hu : ∀ c : Fin (3 * m) → F4, Qualifies uStar c ↔ IsTriplePerm c)
    (F G : (Fin m → Bool) → MLPoly m) :
    formB uStar (embedD m F) (embedD m G) =
      ∑ α : Fin m → Bool, ∑ S : Finset (Fin m), F α S * G (fun v => !(α v)) Sᶜ := by
  have hbilin : ∀ (s : Finset (Fin m → Bool)) (A : (Fin m → Bool) → MLPoly (3 * m)) (R : MLPoly (3 * m)),
      formB uStar (∑ α ∈ s, A α) R = ∑ α ∈ s, formB uStar (A α) R := by
    intro s A R
    simp only [formB, evalML_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hbilinR : ∀ (s : Finset (Fin m → Bool)) (P : MLPoly (3 * m)) (B : (Fin m → Bool) → MLPoly (3 * m)),
      formB uStar P (∑ α ∈ s, B α) = ∑ α ∈ s, formB uStar P (B α) := by
    intro s P B
    simp only [formB, evalML_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hbilinS : ∀ (s : Finset (Finset (Fin m))) (A : Finset (Fin m) → MLPoly (3 * m)) (R : MLPoly (3 * m)),
      formB uStar (∑ S ∈ s, A S) R = ∑ S ∈ s, formB uStar (A S) R := by
    intro s A R
    simp only [formB, evalML_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hbilinSR : ∀ (s : Finset (Finset (Fin m))) (P : MLPoly (3 * m)) (B : Finset (Fin m) → MLPoly (3 * m)),
      formB uStar P (∑ S ∈ s, B S) = ∑ S ∈ s, formB uStar P (B S) := by
    intro s P B
    simp only [formB, evalML_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hsmulL : ∀ (r : F4) (P R : MLPoly (3 * m)), formB uStar (r • P) R = r * formB uStar P R := by
    intro r P R; simp only [formB, evalML_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hsmulR : ∀ (r : F4) (P R : MLPoly (3 * m)), formB uStar P (r • R) = r * formB uStar P R := by
    intro r P R; simp only [formB, evalML_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  simp only [embedD, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hbilin]
  refine Finset.sum_congr rfl fun α1 _ => ?_
  rw [hbilinS]
  refine Finset.sum_congr rfl fun S1 _ => ?_
  rw [hsmulL, hbilinR]
  have hinner : ∑ α2 : Fin m → Bool,
      formB uStar (basisD m α1 S1) (∑ S2 : Finset (Fin m), G α2 S2 • basisD m α2 S2) =
      G (fun v => !(α1 v)) S1ᶜ := by
    have hstep : ∀ α2 : Fin m → Bool,
        formB uStar (basisD m α1 S1) (∑ S2 : Finset (Fin m), G α2 S2 • basisD m α2 S2) =
        if α2 = (fun v => !(α1 v)) then G α2 S1ᶜ else 0 := by
      intro α2
      rw [hbilinSR]
      have hterm : ∀ S2 : Finset (Fin m),
          formB uStar (basisD m α1 S1) (G α2 S2 • basisD m α2 S2) =
          if S2 = S1ᶜ then (if α2 = (fun v => !(α1 v)) then G α2 S2 else 0) else 0 := by
        intro S2
        rw [hsmulR, formB_basisD hu]
        by_cases h1 : α2 = (fun v => !(α1 v)) <;> by_cases h2 : S2 = S1ᶜ <;> simp [h1, h2]
      simp_rw [hterm]; simp
    simp_rw [hstep]; simp
  rw [hinner]

/-- `embedD m` is injective whenever there exists an array with exact qualifying words `IsTriplePerm`
(in fact for all `m = d + 1` via `exists_regular_simplex_words d`). -/
theorem embedD_injective_of_words {m : ℕ} {uStar : Fin (3 * m + 1) → E m}
    (hu : ∀ c : Fin (3 * m) → F4, Qualifies uStar c ↔ IsTriplePerm c) :
    Function.Injective (embedD m) := by
  intro F1 F2 heq
  have h0 : embedD m (F1 - F2) = 0 := by rw [map_sub, heq, sub_self]
  funext α0 S0
  have hpair : formB uStar (embedD m (F1 - F2))
      (embedD m (fun α S => if α = (fun v => !(α0 v)) ∧ S = S0ᶜ then 1 else 0)) = 0 := by
    rw [h0]; simp [formB, evalML]
  rw [formB_embedD hu] at hpair
  have hval : (∑ α : Fin m → Bool, ∑ S : Finset (Fin m),
      (F1 - F2) α S * (if (fun v => !(α v)) = (fun v => !(α0 v)) ∧ Sᶜ = S0ᶜ then (1 : F4) else 0)) =
      (F1 - F2) α0 S0 := by
    have hα : ∀ α : Fin m → Bool,
        (∑ S : Finset (Fin m), (F1 - F2) α S *
          (if (fun v => !(α v)) = (fun v => !(α0 v)) ∧ Sᶜ = S0ᶜ then (1 : F4) else 0)) =
        if α = α0 then (F1 - F2) α S0 else 0 := by
      intro α
      have hα_iff : (fun v => !(α v)) = (fun v => !(α0 v)) ↔ α = α0 := by
        constructor
        · intro h; funext v; have hv := congrFun h v; cases ha : α v <;> cases ha0 : α0 v <;> simp [ha, ha0] at hv ⊢
        · rintro rfl; rfl
      have hterm : ∀ S : Finset (Fin m),
          (F1 - F2) α S * (if (fun v => !(α v)) = (fun v => !(α0 v)) ∧ Sᶜ = S0ᶜ then (1 : F4) else 0) =
          if S = S0 then (if α = α0 then (F1 - F2) α S else 0) else 0 := by
        intro S
        have hS_iff : Sᶜ = S0ᶜ ↔ S = S0 := ⟨fun h => compl_injective h, fun h => by rw [h]⟩
        by_cases h1 : α = α0 <;> by_cases h2 : S = S0 <;> simp [hα_iff, hS_iff, h1, h2]
      simp_rw [hterm]; simp
    simp_rw [hα]; simp
  rw [hval] at hpair
  exact sub_eq_zero.mp hpair

/-- Self-adjointness of `L_op (3 * m)` on `embedD m` with respect to `formB u*`. -/
theorem formB_L_op_embedD_selfAdj {m : ℕ} {uStar : Fin (3 * m + 1) → E m}
    (hu : ∀ c : Fin (3 * m) → F4, Qualifies uStar c ↔ IsTriplePerm c)
    (F G : (Fin m → Bool) → MLPoly m) :
    formB uStar (L_op (3 * m) (embedD m F)) (embedD m G) =
    formB uStar (embedD m F) (L_op (3 * m) (embedD m G)) := by
  have htau : ∀ t : F4,
      formB uStar (tauOp (3 * m) t (embedD m F)) (embedD m G) =
      formB uStar (embedD m F) (tauOp (3 * m) t (embedD m G)) := by
    intro t
    have hbilin : ∀ (s : Finset (Fin m → Bool)) (A : (Fin m → Bool) → MLPoly (3 * m)) (R : MLPoly (3 * m)),
        formB uStar (∑ α ∈ s, A α) R = ∑ α ∈ s, formB uStar (A α) R := by
      intro s A R; simp only [formB, evalML_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have hbilinR : ∀ (s : Finset (Fin m → Bool)) (P : MLPoly (3 * m)) (B : (Fin m → Bool) → MLPoly (3 * m)),
        formB uStar P (∑ α ∈ s, B α) = ∑ α ∈ s, formB uStar P (B α) := by
      intro s P B; simp only [formB, evalML_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    have hbilinS : ∀ (s : Finset (Finset (Fin m))) (A : Finset (Fin m) → MLPoly (3 * m)) (R : MLPoly (3 * m)),
        formB uStar (∑ S ∈ s, A S) R = ∑ S ∈ s, formB uStar (A S) R := by
      intro s A R; simp only [formB, evalML_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    have hbilinSR : ∀ (s : Finset (Finset (Fin m))) (P : MLPoly (3 * m)) (B : Finset (Fin m) → MLPoly (3 * m)),
        formB uStar P (∑ S ∈ s, B S) = ∑ S ∈ s, formB uStar P (B S) := by
      intro s P B; simp only [formB, evalML_sum, Finset.mul_sum]; rw [Finset.sum_comm]
    have hsmulL : ∀ (r : F4) (P R : MLPoly (3 * m)), formB uStar (r • P) R = r * formB uStar P R := by
      intro r P R; simp only [formB, evalML_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    have hsmulR : ∀ (r : F4) (P R : MLPoly (3 * m)), formB uStar P (r • R) = r * formB uStar P R := by
      intro r P R; simp only [formB, evalML_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    simp only [embedD, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
    rw [hbilin, hbilin]
    refine Finset.sum_congr rfl fun α1 _ => ?_
    rw [hbilinS, hbilinS]
    refine Finset.sum_congr rfl fun S1 _ => ?_
    rw [hsmulL, hsmulL, hbilinR, hbilinR]
    congr 1
    refine Finset.sum_congr rfl fun α2 _ => ?_
    rw [hbilinSR, hbilinSR]
    refine Finset.sum_congr rfl fun S2 _ => ?_
    rw [hsmulR, hsmulR, formB_tauOp_basisD_selfAdj hu t α1 α2 S1 S2]
  have haddL : ∀ P1 P2 R : MLPoly (3 * m),
      formB uStar (P1 + P2) R = formB uStar P1 R + formB uStar P2 R := by
    intro P1 P2 R; simp only [formB, evalML_add, mul_add, add_mul, Finset.sum_add_distrib]
  have haddR : ∀ P R1 R2 : MLPoly (3 * m),
      formB uStar P (R1 + R2) = formB uStar P R1 + formB uStar P R2 := by
    intro P R1 R2; simp only [formB, evalML_add, mul_add, Finset.sum_add_distrib]
  have hsmulL : ∀ (r : F4) (P R : MLPoly (3 * m)), formB uStar (r • P) R = r * formB uStar P R := by
    intro r P R; simp only [formB, evalML_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  have hsmulR : ∀ (r : F4) (P R : MLPoly (3 * m)), formB uStar P (r • R) = r * formB uStar P R := by
    intro r P R; simp only [formB, evalML_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  simp only [L_op, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    haddL, haddR, hsmulL, hsmulR, htau]

private theorem finrank_dual_eq_finrank {V : Type*} [AddCommGroup V] [Module F4 V]
    [Module.Finite F4 V] : Module.finrank F4 (V →ₗ[F4] F4) = Module.finrank F4 V := by
  let b := Module.finBasis F4 V
  let e : (V →ₗ[F4] F4) ≃ₗ[F4] (Fin (Module.finrank F4 V) → F4) :=
    { toFun := fun φ i => φ (b i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f => b.constr F4 f
      left_inv := fun φ => b.ext fun i => by simp
      right_inv := fun f => by funext i; simp }
  rw [e.finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun F4 _), Fintype.card_fin]

/-- **Eq. (5.3) (Exact rank on `W = D ∩ ker L`)**:
For any array `u*` whose qualifying rooted words are exactly `IsTriplePerm`, letting
`W := LinearMap.range (embedD m) ⊓ LinearMap.ker (L_op (3 * m))`, we have
`rank (formBMap u* W) = 2 ^ (m + (m + 1) / 2)`. -/
theorem rank_formBMap_D_inter_kerL {m : ℕ} {uStar : Fin (3 * m + 1) → E m}
    (hu : ∀ c : Fin (3 * m) → F4, Qualifies uStar c ↔ IsTriplePerm c) :
    let W : Submodule F4 (MLPoly (3 * m)) :=
      LinearMap.range (embedD m) ⊓ LinearMap.ker (L_op (3 * m))
    Module.finrank F4 (LinearMap.range (formBMap uStar W)) = 2 ^ (m + (m + 1) / 2) := by
  intro W
  -- Work inside `X := (Fin m → Bool) → MLPoly m`, linearly equivalent to `D = range (embedD m)`.
  let X := (Fin m → Bool) → MLPoly m
  let L_X : X →ₗ[F4] X :=
    { toFun := fun F α => L_op m (F α)
      map_add' := fun F G => by funext α; exact map_add (L_op m) (F α) (G α)
      map_smul' := fun r F => by funext α; exact map_smul (L_op m) r (F α) }
  let K : Submodule F4 X := LinearMap.ker L_X
  let I : Submodule F4 X := LinearMap.range L_X
  -- `K` is linearly equivalent to `W` via `embedD m`.
  have hinj : Function.Injective (embedD m) := embedD_injective_of_words hu
  let eKW : K ≃ₗ[F4] W :=
    { toFun := fun F => ⟨embedD m F.1, ⟨F.1, rfl⟩, by
        change L_op (3 * m) (embedD m F.1) = 0
        rw [L_op_embedD]
        have hF : L_X F.1 = 0 := F.2
        have hzero : (fun α => L_op m (F.1 α)) = 0 := hF
        rw [hzero, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add (embedD m) _ _)
      map_smul' := fun r _ => Subtype.ext (map_smul (embedD m) r _)
      invFun := fun P =>
        let F := Classical.choose P.2.1
        ⟨F, by
          have hF : embedD m F = P.1 := Classical.choose_spec P.2.1
          have hLP : L_op (3 * m) (embedD m F) = 0 := by rw [hF]; exact P.2.2
          rw [L_op_embedD] at hLP
          exact hinj (hLP.trans (map_zero (embedD m)).symm)⟩
      left_inv := fun F => by
        apply Subtype.ext
        exact hinj (Classical.choose_spec (⟨F.1, rfl⟩ : embedD m F.1 ∈ LinearMap.range (embedD m)))
      right_inv := fun P => Subtype.ext (Classical.choose_spec P.2.1) }
  -- Bilinear map `Ψ : X →ₗ[F4] (X →ₗ[F4] F4)` given by `formB u* (embedD m F) (embedD m G)`.
  let Ψ : X →ₗ[F4] (X →ₗ[F4] F4) :=
    { toFun := fun F =>
        { toFun := fun G => formB uStar (embedD m F) (embedD m G)
          map_add' := fun G1 G2 => by
            rw [formB_embedD hu, formB_embedD hu, formB_embedD hu, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun S _ => ?_
            change F α S * (G1 (fun v => !(α v)) Sᶜ + G2 (fun v => !(α v)) Sᶜ) = _
            ring
          map_smul' := fun r G => by
            rw [formB_embedD hu, formB_embedD hu]
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun S _ => ?_
            change F α S * (r * G (fun v => !(α v)) Sᶜ) = _
            ring }
      map_add' := fun F1 F2 => by
        apply LinearMap.ext; intro G
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [formB_embedD hu, formB_embedD hu, formB_embedD hu, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S _ => ?_
        change (F1 α S + F2 α S) * G (fun v => !(α v)) Sᶜ = _
        ring
      map_smul' := fun r F => by
        apply LinearMap.ext; intro G
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [formB_embedD hu, formB_embedD hu]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun S _ => ?_
        change (r * F α S) * G (fun v => !(α v)) Sᶜ = _
        ring }
  -- Restriction map `res : (X →ₗ[F4] F4) →ₗ[F4] (K →ₗ[F4] F4)`.
  let res : (X →ₗ[F4] F4) →ₗ[F4] (K →ₗ[F4] F4) :=
    { toFun := fun φ => φ.comp K.subtype
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- `Ψ_K := res ∘ Ψ : X →ₗ[F4] (K →ₗ[F4] F4)`, and `Φ := Ψ_K ∘ K.subtype : K →ₗ[F4] (K →ₗ[F4] F4)`.
  let Ψ_K : X →ₗ[F4] (K →ₗ[F4] F4) := res.comp Ψ
  let Φ : K →ₗ[F4] (K →ₗ[F4] F4) := Ψ_K.comp K.subtype
  -- Step 1: `rank (formBMap uStar W) = rank Φ`.
  have hrank_Φ : Module.finrank F4 (LinearMap.range (formBMap uStar W)) =
      Module.finrank F4 (LinearMap.range Φ) := by
    let eDual : (W →ₗ[F4] F4) ≃ₗ[F4] (K →ₗ[F4] F4) :=
      { toFun := fun φ => φ.comp eKW.toLinearMap
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun ψ => ψ.comp eKW.symm.toLinearMap
        left_inv := fun φ => by apply LinearMap.ext; intro P; simp
        right_inv := fun ψ => by apply LinearMap.ext; intro F; simp }
    have hmap : Submodule.map eDual.toLinearMap (LinearMap.range (formBMap uStar W)) =
        LinearMap.range Φ := by
      ext ψ
      simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨P, rfl⟩, rfl⟩
        refine ⟨eKW.symm P, ?_⟩
        apply LinearMap.ext; intro G
        change formB uStar (embedD m (eKW.symm P).1) (embedD m G.1) =
          formB uStar P.1 (eKW G).1
        have hP : embedD m (eKW.symm P).1 = P.1 := congrArg Subtype.val (eKW.apply_symm_apply P)
        rw [hP]; rfl
      · rintro ⟨F, rfl⟩
        refine ⟨formBMap uStar W (eKW F), ⟨eKW F, rfl⟩, ?_⟩
        apply LinearMap.ext; intro G; rfl
    rw [← LinearEquiv.finrank_map_eq eDual, hmap]
  -- Step 2: `Ψ` is injective, hence bijective (finite-dimensional of equal finrank).
  have hΨ_inj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro F hF
    funext α0 S0
    have h0 : Ψ F (fun α S => if α = (fun v => !(α0 v)) ∧ S = S0ᶜ then 1 else 0) = 0 := by
      rw [hF]; rfl
    change formB uStar (embedD m F)
      (embedD m (fun α S => if α = (fun v => !(α0 v)) ∧ S = S0ᶜ then 1 else 0)) = 0 at h0
    rw [formB_embedD hu] at h0
    have hα : ∀ α : Fin m → Bool,
        (∑ S : Finset (Fin m), F α S *
          (if (fun v => !(α v)) = (fun v => !(α0 v)) ∧ Sᶜ = S0ᶜ then (1 : F4) else 0)) =
        if α = α0 then F α S0 else 0 := by
      intro α
      have hα_iff : (fun v => !(α v)) = (fun v => !(α0 v)) ↔ α = α0 := by
        constructor
        · intro h; funext v; have hv := congrFun h v; cases ha : α v <;> cases ha0 : α0 v <;> simp [ha, ha0] at hv ⊢
        · rintro rfl; rfl
      have hterm : ∀ S : Finset (Fin m),
          F α S * (if (fun v => !(α v)) = (fun v => !(α0 v)) ∧ Sᶜ = S0ᶜ then (1 : F4) else 0) =
          if S = S0 then (if α = α0 then F α S else 0) else 0 := by
        intro S
        have hS_iff : Sᶜ = S0ᶜ ↔ S = S0 := ⟨fun h => compl_injective h, fun h => by rw [h]⟩
        by_cases h1 : α = α0 <;> by_cases h2 : S = S0 <;> simp [hα_iff, hS_iff, h1, h2]
      simp_rw [hterm]; simp
    simp_rw [hα] at h0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact h0
  have hΨ_surj : Function.Surjective Ψ := by
    have hdual : Module.finrank F4 (X →ₗ[F4] F4) = Module.finrank F4 X := finrank_dual_eq_finrank
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    have hker0 : LinearMap.ker Ψ = ⊥ := LinearMap.ker_eq_bot.mpr hΨ_inj
    rw [hker0, finrank_bot, add_zero] at hrn
    have htop : LinearMap.range Ψ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hrn.trans hdual.symm)
    exact LinearMap.range_eq_top.mp htop
  -- Step 3: `res` is surjective (via complement of `K` in `X`), so `Ψ_K` is surjective!
  have hres_surj : Function.Surjective res := by
    intro ψ
    obtain ⟨K', hcompl⟩ := K.exists_isCompl
    refine ⟨ψ.comp (K.projectionOnto K' hcompl), ?_⟩
    apply LinearMap.ext; intro x
    change ψ (K.projectionOnto K' hcompl x.1) = ψ x
    rw [Submodule.projectionOnto_apply_left hcompl x]
  have hΨK_surj : Function.Surjective Ψ_K := hres_surj.comp hΨ_surj
  -- Step 4: `I ≤ K` (since `L_op^2 = 0`) and `I ≤ ker Ψ_K` (by self-adjointness of `L_op`).
  have hI_le_K : I ≤ K := by
    rintro _ ⟨F, rfl⟩
    rw [LinearMap.mem_ker]
    funext α
    change L_op m (L_op m (F α)) = 0
    have h := LinearMap.congr_fun (L_op_comp_self m) (F α)
    simpa [LinearMap.comp_apply] using h
  have hI_le_kerΨK : I ≤ LinearMap.ker Ψ_K := by
    rintro _ ⟨F, rfl⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext; intro G
    change formB uStar (embedD m (fun α => L_op m (F α))) (embedD m G.1) = 0
    rw [← L_op_embedD, formB_L_op_embedD_selfAdj hu, L_op_embedD]
    have hG : L_X G.1 = 0 := G.2
    have hzero : (fun α => L_op m (G.1 α)) = 0 := hG
    rw [hzero, map_zero]
    simp [formB, evalML]
  -- Step 5: `finrank (ker Ψ_K) = finrank I`, hence `I = ker Ψ_K`!
  have hfin_kerΨK : Module.finrank F4 (LinearMap.ker Ψ_K) = Module.finrank F4 I := by
    have hrn1 := LinearMap.finrank_range_add_finrank_ker Ψ_K
    have hrn2 := LinearMap.finrank_range_add_finrank_ker L_X
    have hrange_top : LinearMap.range Ψ_K = ⊤ := LinearMap.range_eq_top.mpr hΨK_surj
    rw [hrange_top, finrank_top, finrank_dual_eq_finrank] at hrn1
    change Module.finrank F4 I + Module.finrank F4 K = Module.finrank F4 X at hrn2
    omega
  have hI_eq_kerΨK : I = LinearMap.ker Ψ_K :=
    Submodule.eq_of_le_of_finrank_eq hI_le_kerΨK hfin_kerΨK.symm
  -- Step 6: `finrank (ker Φ) = finrank I` because `ker Φ` maps isomorphically onto `K ⊓ ker Ψ_K = I`.
  have hfin_kerΦ : Module.finrank F4 (LinearMap.ker Φ) = Module.finrank F4 I := by
    have hmap_ker : Submodule.map K.subtype (LinearMap.ker Φ) = I := by
      ext F
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨F', hF'K⟩, hΦ0, rfl⟩
        rw [hI_eq_kerΨK, LinearMap.mem_ker]
        exact hΦ0
      · intro hFI
        refine ⟨⟨F, hI_le_K hFI⟩, ?_, rfl⟩
        rw [hI_eq_kerΨK, LinearMap.mem_ker] at hFI
        exact hFI
    rw [← hmap_ker]
    exact (Submodule.equivMapOfInjective K.subtype Subtype.val_injective (LinearMap.ker Φ)).finrank_eq
  -- Step 7: Compute `finrank X = 2^m * 2^m` and `finrank I = 2^m * rank (L_op m)`.
  have hfin_X : Module.finrank F4 X = 2 ^ m * 2 ^ m := by
    have h1 : Module.finrank F4 X = Fintype.card (Fin m → Bool) * Module.finrank F4 (MLPoly m) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [h1, Fintype.card_pi, finrank_MLPoly m]
    simp
  have hfin_I : Module.finrank F4 I = 2 ^ m * Module.finrank F4 (LinearMap.range (L_op m)) := by
    let eI : I ≃ₗ[F4] ((Fin m → Bool) → LinearMap.range (L_op m)) :=
      { toFun := fun y α => ⟨y.1 α, by
          rcases y.2 with ⟨F, hF⟩
          exact ⟨F α, congrFun hF α⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun f => ⟨fun α => (f α).1, ⟨fun α => Classical.choose (f α).2, by
          funext α; exact Classical.choose_spec (f α).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [eI.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_pi]
    simp
  -- Step 8: Assemble Eq. (5.3) via rank-nullity on `Φ` and `L_X` plus Lemma 5.1!
  have hrn_Φ := LinearMap.finrank_range_add_finrank_ker Φ
  have hrn_L := LinearMap.finrank_range_add_finrank_ker L_X
  change Module.finrank F4 I + Module.finrank F4 K = Module.finrank F4 X at hrn_L
  rw [hrank_Φ]
  have hrank_eq : Module.finrank F4 (LinearMap.range Φ) + 2 * Module.finrank F4 I =
      Module.finrank F4 X := by
    omega
  rw [hfin_X, hfin_I] at hrank_eq
  have hhom := lemma_homology_rank_eq m
  have hmul : 2 ^ m * (2 * Module.finrank F4 (LinearMap.range (L_op m)) + 2 ^ ((m + 1) / 2)) =
      2 ^ m * 2 ^ m := congrArg (fun x => 2 ^ m * x) hhom
  rw [mul_add, ← pow_add] at hmul
  have hcomm : 2 ^ m * (2 * Module.finrank F4 (LinearMap.range (L_op m))) =
      2 * (2 ^ m * Module.finrank F4 (LinearMap.range (L_op m))) := by ring
  rw [hcomm] at hmul
  omega

/-! ### 4. Proof of Theorem 2 (`thm:highdim`): Exponential higher-dimensional lower bound -/

/-- **Theorem 2 (`thm:highdim`, Pointwise lower bound in every dimension `d ≥ 1`)**:
For every dimension `d` (with `m = d + 1`) and every configuration `a` of `3m + 1 = 3d + 4`
points in `ℝ^d` (no general-position assumption),
`2 ^ (m + (m + 1) / 2) ≤ 6 * tverbergCount 4 a`. -/
theorem theorem_highdim_all (d : ℕ) (a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ)) :
    2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * tverbergCount 4 a := by
  obtain ⟨uStar, huStar_reg, huStar_words⟩ := exists_regular_simplex_words d
  let W : Submodule F4 (MLPoly (3 * (d + 1))) :=
    LinearMap.range (embedD (d + 1)) ⊓ LinearMap.ker (L_op (3 * (d + 1)))
  have hW_le : W ≤ LinearMap.ker (L_op (3 * (d + 1))) := inf_le_right
  have hrank := rank_formBMap_D_inter_kerL huStar_words
  have hbound := rank_formBMap_le_six_mul_tverbergCount huStar_reg hW_le a
  rw [← hrank]
  exact hbound

theorem theorem_highdim {d : ℕ} (_hd : 1 ≤ d) (a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ)) :
    2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * tverbergCount 4 a :=
  theorem_highdim_all d a

/-- **Theorem 2 (`thm:highdim`, Lower bound on `Tv_4(d)`)**:
For every `d : ℕ` (`m = d + 1`), `2 ^ (m + (m + 1) / 2) ≤ 6 * Tv 4 d`. -/
theorem theorem_highdim_Tv (d : ℕ) :
    2 ^ ((d + 1) + ((d + 1) + 1) / 2) ≤ 6 * Tv 4 d := by
  have hne : ({ k : ℕ | ∃ a : Fin (3 * (d + 1) + 1) → (Fin d → ℝ), tverbergCount 4 a = k }).Nonempty :=
    ⟨tverbergCount 4 (simplexBarycenterConfig d), simplexBarycenterConfig d, rfl⟩
  rcases Nat.sInf_mem hne with ⟨a, ha⟩
  rw [Tv, ← ha]
  exact theorem_highdim_all d a

/-- **Theorem 2 (`thm:highdim`, Asymptotic exponential growth rate `liminf Tv_4(d)^{1/d} ≥ √8`)**. -/
theorem theorem_highdim_liminf :
    Real.sqrt 8 ≤ Filter.liminf (fun d : ℕ => (Tv 4 d : ℝ) ^ (1 / (d : ℝ))) Filter.atTop := by
  let f : ℕ → ℝ := fun d => (Tv 4 d : ℝ) ^ (1 / (d : ℝ))
  let g : ℕ → ℝ := fun d => ((2 : ℝ) / 9) ^ (1 / (2 * (d : ℝ))) * Real.sqrt 8
  -- 1. Pointwise lower bound `g d ≤ f d` for all `d ≥ 1`.
  have hgf : ∀ d : ℕ, 1 ≤ d → g d ≤ f d := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2d_pos : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    have hnat := theorem_highdim_Tv d
    have hexp : 3 * d + 3 ≤ 2 * ((d + 1) + ((d + 1) + 1) / 2) := by omega
    have hpow_nat : 8 * 8 ^ d ≤ (6 * Tv 4 d) ^ 2 := by
      calc 8 * 8 ^ d = 2 ^ (3 * d + 3) := by
            have : (8 : ℕ) = 2 ^ 3 := by norm_num
            rw [this, ← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (2 * ((d + 1) + ((d + 1) + 1) / 2)) :=
            Nat.pow_le_pow_right (by norm_num) hexp
        _ = (2 ^ ((d + 1) + ((d + 1) + 1) / 2)) ^ 2 := by rw [mul_comm, pow_mul]
        _ ≤ (6 * Tv 4 d) ^ 2 := Nat.pow_le_pow_left hnat 2
    have hpow_real : ((2 : ℝ) / 9) * (8 : ℝ) ^ d ≤ (Tv 4 d : ℝ) ^ 2 := by
      have hcast : (8 : ℝ) * (8 : ℝ) ^ d ≤ (6 * (Tv 4 d : ℝ)) ^ 2 := by exact_mod_cast hpow_nat
      linarith
    have htv_nn : (0 : ℝ) ≤ (Tv 4 d : ℝ) := Nat.cast_nonneg _
    have hrpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ ((2 : ℝ) / 9) * (8 : ℝ) ^ d)
      hpow_real (le_of_lt (one_div_pos.mpr h2d_pos))
    have hlhs : (((2 : ℝ) / 9) * (8 : ℝ) ^ d) ^ (1 / (2 * (d : ℝ))) = g d := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      have h8 : ((8 : ℝ) ^ d) ^ (1 / (2 * (d : ℝ))) = Real.sqrt 8 := by
        rw [← Real.rpow_natCast (8 : ℝ) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8),
          Real.sqrt_eq_rpow]
        congr 1
        field_simp [ne_of_gt hd_pos]
      rw [h8]
    have hrhs : ((Tv 4 d : ℝ) ^ 2) ^ (1 / (2 * (d : ℝ))) = f d := by
      rw [← Real.rpow_natCast (Tv 4 d : ℝ) 2, ← Real.rpow_mul htv_nn]
      congr 1
      push_cast
      field_simp [ne_of_gt hd_pos]
    rw [hlhs, hrhs] at hrpow
    exact hrpow
  -- 2. Pointwise upper bound `f d ≤ 6` for all `d ≥ 1` (from Remark 1.3).
  have hf_ub : ∀ d : ℕ, 1 ≤ d → f d ≤ 6 := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have htv_le : (Tv 4 d : ℝ) ≤ (6 : ℝ) ^ d := by exact_mod_cast Tv_four_le d
    calc f d = (Tv 4 d : ℝ) ^ (1 / (d : ℝ)) := rfl
      _ ≤ ((6 : ℝ) ^ d) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) htv_le (le_of_lt (one_div_pos.mpr hd_pos))
      _ = (6 : ℝ) := by
          rw [← Real.rpow_natCast (6 : ℝ) d, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]
          have h1 : (d : ℝ) * (1 / (d : ℝ)) = 1 := by field_simp [ne_of_gt hd_pos]
          rw [h1, Real.rpow_one]
  -- 3. `g d → √8` as `d → ∞`.
  have hg_tendsto : Filter.Tendsto g Filter.atTop (𝓝 (Real.sqrt 8)) := by
    have hinv : Filter.Tendsto (fun d : ℕ => 1 / (2 * (d : ℝ))) Filter.atTop (𝓝 0) := by
      have h1 : Filter.Tendsto (fun d : ℕ => (1 / 2 : ℝ) / (d : ℝ)) Filter.atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)
      refine h1.congr fun d => by ring
    have hrpow_t : Filter.Tendsto (fun d : ℕ => ((2 : ℝ) / 9) ^ (1 / (2 * (d : ℝ))))
        Filter.atTop (𝓝 (((2 : ℝ) / 9) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow (by norm_num : ((2 : ℝ) / 9) ≠ 0)).tendsto.comp hinv
    rw [Real.rpow_zero] at hrpow_t
    simpa [g] using hrpow_t.mul_const (Real.sqrt 8)
  -- 4. Conclude `Real.sqrt 8 = liminf g ≤ liminf f`!
  change Real.sqrt 8 ≤ Filter.liminf f Filter.atTop
  rw [← hg_tendsto.liminf_eq]
  refine Filter.liminf_le_liminf (Filter.eventually_atTop.mpr ⟨1, hgf⟩)
    hg_tendsto.isBoundedUnder_ge ?_
  refine ⟨6, fun b hb => ?_⟩
  rcases Filter.eventually_atTop.mp hb with ⟨N, hN⟩
  exact (hN (max N 1) (le_max_left N 1)).trans (hf_ub (max N 1) (le_max_right N 1))

end SierksmaTv42
