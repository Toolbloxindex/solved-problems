module

public import SierksmaTv42.Defs
public import Mathlib.Data.Fintype.Perm

/-!
# Sharp Upper-Bound Configuration (Remark 1.3)

For every dimension `d ≥ 1` (with `m = d + 1` and `N = 3 * m + 1`), we construct the
classical simplex-and-barycenter configuration placing index `0` at the barycenter of
the standard `d`-simplex and three copies at each of the `m` vertices consecutively at
indices `(1, 2, 3), ..., (3m - 2, 3m - 1, 3m)`.

We prove Remark 1.3 in full generality:
- A 4-part partition of `Fin (3 * (d + 1) + 1)` is a Tverberg partition of
  `simplexBarycenterConfig d` if and only if `{0}` is a singleton part and each of the
  other three parts contains exactly one copy of every simplex vertex.
- Consequently, `tverbergCount 4 (simplexBarycenterConfig d) = 6 ^ d`, and
  `Tv 4 d ≤ 6 ^ d` (in particular, `tverbergCount 4 (simplexBarycenterConfig 2) = 36`
  and `Tv 4 2 ≤ 36`).
-/

@[expose] public section

namespace SierksmaTv42

open scoped BigOperators

/-- The `m = d + 1` vertices of the standard `d`-simplex in `ℝ^d`:
vertex `0` is the origin and vertex `k + 1` is the `k`-th standard basis vector. -/
def simplexVertex (d : ℕ) (v : Fin (d + 1)) : Fin d → ℝ :=
  if h : v.val = 0 then 0
  else Pi.single ⟨v.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h) v.isLt⟩ (1 : ℝ)

/-- The barycenter of the standard `d`-simplex in `ℝ^d`: all coordinates equal `1 / (d + 1)`. -/
noncomputable def simplexBarycenter (d : ℕ) : Fin d → ℝ :=
  fun _ => (1 : ℝ) / ((d + 1 : ℕ) : ℝ)

/-- Barycentric coordinates of a point `q ∈ ℝ^d` with respect to `simplexVertex d`. -/
def baryCoord {d : ℕ} (q : Fin d → ℝ) (v : Fin (d + 1)) : ℝ :=
  if h : v.val = 0 then 1 - ∑ i : Fin d, q i
  else q ⟨v.val - 1, by omega⟩

theorem baryCoord_zero {d : ℕ} (q : Fin d → ℝ) :
    baryCoord q 0 = 1 - ∑ i : Fin d, q i := by
  simp [baryCoord]

theorem baryCoord_succ {d : ℕ} (q : Fin d → ℝ) (i : Fin d) :
    baryCoord q i.succ = q i := by
  simp [baryCoord]

theorem sum_baryCoord {d : ℕ} (q : Fin d → ℝ) :
    ∑ v : Fin (d + 1), baryCoord q v = 1 := by
  rw [Fin.sum_univ_succ]
  simp [baryCoord_zero, baryCoord_succ]

theorem baryCoord_simplexVertex {d : ℕ} (u v : Fin (d + 1)) :
    baryCoord (simplexVertex d u) v = if u = v then 1 else 0 := by
  refine Fin.cases ?_ (fun i => ?_) u
  · refine Fin.cases ?_ (fun j => ?_) v
    · simp [baryCoord_zero, simplexVertex]
    · simp [baryCoord_succ, simplexVertex, (Fin.succ_ne_zero j).symm]
  · refine Fin.cases ?_ (fun j => ?_) v
    · simp [baryCoord_zero, simplexVertex, Pi.single_apply]
    · rw [baryCoord_succ]
      simp [simplexVertex, Pi.single_apply, Fin.succ_inj]
      split_ifs with h1 h2
      · rfl
      · exact (h2 h1.symm).elim
      · exact (h1 (by symm; assumption)).elim
      · rfl

theorem baryCoord_simplexBarycenter {d : ℕ} (v : Fin (d + 1)) :
    baryCoord (simplexBarycenter d) v = (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by
  have hpos : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  refine Fin.cases ?_ (fun i => ?_) v
  · rw [baryCoord_zero]
    simp only [simplexBarycenter, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp [hpos]
    ring
  · simp [baryCoord_succ, simplexBarycenter]

theorem baryCoord_convex_comb {d : ℕ} {ι : Type*} (S : Finset ι)
    (w : ι → ℝ) (f : ι → (Fin d → ℝ)) (hw : ∑ j ∈ S, w j = 1) (v : Fin (d + 1)) :
    baryCoord (∑ j ∈ S, w j • f j) v = ∑ j ∈ S, w j * baryCoord (f j) v := by
  refine Fin.cases ?_ (fun i => ?_) v
  · simp only [baryCoord_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib, hw]
  · simp only [baryCoord_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The simplex-and-barycenter configuration of `3 * (d + 1) + 1` points in `ℝ^d`:
index `0` is at the barycenter, and indices `3 * v + 1, 3 * v + 2, 3 * v + 3` are at vertex `v`. -/
noncomputable def simplexBarycenterConfig (d : ℕ) (j : Fin (3 * (d + 1) + 1)) : Fin d → ℝ :=
  if h : j.val = 0 then simplexBarycenter d
  else simplexVertex d
    ⟨(j.val - 1) / 3, Nat.div_lt_of_lt_mul (Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h) j.isLt)⟩

/-- The `3`-element fiber of indices placed at simplex vertex `v`. -/
def vertexCopy (d : ℕ) (v : Fin (d + 1)) (c : Fin 3) : Fin (3 * (d + 1) + 1) :=
  ⟨3 * v.val + c.val + 1, by omega⟩

theorem vertexCopy_ne_zero {d : ℕ} (v : Fin (d + 1)) (c : Fin 3) :
    vertexCopy d v c ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [vertexCopy] at this

theorem vertexCopy_inj {d : ℕ} {v1 v2 : Fin (d + 1)} {c1 c2 : Fin 3}
    (h : vertexCopy d v1 c1 = vertexCopy d v2 c2) : v1 = v2 ∧ c1 = c2 := by
  have hv := congrArg Fin.val h
  simp only [vertexCopy] at hv
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

theorem simplexBarycenterConfig_zero (d : ℕ) :
    simplexBarycenterConfig d 0 = simplexBarycenter d := by
  simp [simplexBarycenterConfig]

theorem simplexBarycenterConfig_vertexCopy (d : ℕ) (v : Fin (d + 1)) (c : Fin 3) :
    simplexBarycenterConfig d (vertexCopy d v c) = simplexVertex d v := by
  simp only [simplexBarycenterConfig, vertexCopy, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceDIte, Nat.add_sub_cancel]
  congr 1
  ext
  simp only
  omega

/-- Vertex index of a nonzero point `j : Fin (3 * (d + 1) + 1)`. -/
def vertexOf {d : ℕ} (j : Fin (3 * (d + 1) + 1)) (_hj : j ≠ 0) : Fin (d + 1) :=
  ⟨(j.val - 1) / 3, by omega⟩

/-- Copy index in `Fin 3` of a nonzero point `j : Fin (3 * (d + 1) + 1)`. -/
def copyOf {d : ℕ} (j : Fin (3 * (d + 1) + 1)) (_hj : j ≠ 0) : Fin 3 :=
  ⟨(j.val - 1) % 3, by omega⟩

theorem vertexCopy_vertexOf_copyOf {d : ℕ} (j : Fin (3 * (d + 1) + 1)) (hj : j ≠ 0) :
    vertexCopy d (vertexOf j hj) (copyOf j hj) = j := by
  have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
  ext
  simp only [vertexCopy, vertexOf, copyOf]
  omega

/-- The 3-element set of indices placed at vertex `v`. -/
def vertexFiber (d : ℕ) (v : Fin (d + 1)) : Finset (Fin (3 * (d + 1) + 1)) :=
  Finset.univ.image (vertexCopy d v)

theorem card_vertexFiber (d : ℕ) (v : Fin (d + 1)) : (vertexFiber d v).card = 3 := by
  rw [vertexFiber, Finset.card_image_of_injective]
  · simp
  · intro c1 c2 h
    exact (vertexCopy_inj h).2

theorem mem_vertexFiber_iff {d : ℕ} {v : Fin (d + 1)} {j : Fin (3 * (d + 1) + 1)} :
    j ∈ vertexFiber d v ↔ ∃ h : j ≠ 0, vertexOf j h = v := by
  constructor
  · intro hj
    rcases Finset.mem_image.mp hj with ⟨c, _, rfl⟩
    refine ⟨vertexCopy_ne_zero v c, ?_⟩
    ext
    simp only [vertexOf, vertexCopy, Nat.add_sub_cancel]
    omega
  · rintro ⟨hj, rfl⟩
    rw [vertexFiber, Finset.mem_image]
    exact ⟨copyOf j hj, Finset.mem_univ _, vertexCopy_vertexOf_copyOf j hj⟩

/-- Characterization of the qualifying 4-part Tverberg partitions of `simplexBarycenterConfig d`
(Remark 1.3): `{0}` is a singleton part and every other part meets every vertex fiber in
exactly one index. -/
def IsSharpPartition (d : ℕ) (P : Finset (Finset (Fin (3 * (d + 1) + 1)))) : Prop :=
  IsPartitionInto 4 P ∧
  ({0} : Finset (Fin (3 * (d + 1) + 1))) ∈ P ∧
  ∀ S ∈ P, S ≠ {0} → ∀ v : Fin (d + 1), (S ∩ vertexFiber d v).card = 1

theorem isTverbergPartition_simplexBarycenter_iff (d : ℕ)
    (P : Finset (Finset (Fin (3 * (d + 1) + 1)))) :
    IsTverbergPartition 4 (simplexBarycenterConfig d) P ↔ IsSharpPartition d P := by
  classical
  have hm_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  constructor
  · rintro ⟨hpart, q, hq⟩
    rcases hpart with ⟨hcard, hne, hdisj, hunion⟩
    -- Obtain convex weights `w S` for each part `S ∈ P`.
    have hw_ex : ∀ S ∈ P, ∃ w : Fin (3 * (d + 1) + 1) → ℝ,
        (∀ j ∈ S, 0 ≤ w j) ∧ (∑ j ∈ S, w j = 1) ∧
        ∑ j ∈ S, w j • simplexBarycenterConfig d j = q := fun S hS =>
      (mem_convexHull_image_iff_exists_weights S (simplexBarycenterConfig d) q).mp (hq S hS)
    -- Helper: barycentric coordinate formula for any part `S ∈ P`.
    have hbary_part : ∀ S ∈ P, ∀ (w : Fin (3 * (d + 1) + 1) → ℝ),
        (∀ j ∈ S, 0 ≤ w j) → (∑ j ∈ S, w j = 1) →
        (∑ j ∈ S, w j • simplexBarycenterConfig d j = q) →
        ∀ v : Fin (d + 1),
          baryCoord q v =
            (if (0 : Fin (3 * (d + 1) + 1)) ∈ S then w 0 * (1 / ((d + 1 : ℕ) : ℝ)) else 0) +
            ∑ j ∈ S ∩ vertexFiber d v, w j := by
      intro S _ w _ hw1 hsum v
      rw [← hsum, baryCoord_convex_comb S w (simplexBarycenterConfig d) hw1 v]
      have hterm : ∀ j ∈ S,
          w j * baryCoord (simplexBarycenterConfig d j) v =
            (if j = 0 then w 0 * (1 / ((d + 1 : ℕ) : ℝ)) else 0) +
            (if j ∈ vertexFiber d v then w j else 0) := by
        intro j _
        by_cases hj : j = 0
        · subst hj
          have hnot : (0 : Fin (3 * (d + 1) + 1)) ∉ vertexFiber d v := by
            rw [mem_vertexFiber_iff]
            rintro ⟨h0, _⟩
            exact h0 rfl
          simp [simplexBarycenterConfig_zero, baryCoord_simplexBarycenter, hnot]
        · have hjcopy : j = vertexCopy d (vertexOf j hj) (copyOf j hj) :=
            (vertexCopy_vertexOf_copyOf j hj).symm
          have hmem : j ∈ vertexFiber d v ↔ vertexOf j hj = v := by
            rw [mem_vertexFiber_iff]
            exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hj, h⟩⟩
          rw [hjcopy, simplexBarycenterConfig_vertexCopy, baryCoord_simplexVertex]
          rw [← hjcopy]
          simp [hj, hmem]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_ite_eq']
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp
    -- Find the unique part `S0 ∈ P` containing `0`.
    have h0_mem : (0 : Fin (3 * (d + 1) + 1)) ∈ P.biUnion id := by
      rw [hunion]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp h0_mem with ⟨S0, hS0P, h0S0⟩
    change (0 : Fin (3 * (d + 1) + 1)) ∈ S0 at h0S0
    -- Every barycentric coordinate of `q` is nonnegative.
    have hbary_nonneg : ∀ v : Fin (d + 1), 0 ≤ baryCoord q v := by
      intro v
      rcases hw_ex S0 hS0P with ⟨w, hw0, hw1, hsum⟩
      rw [hbary_part S0 hS0P w hw0 hw1 hsum v]
      apply add_nonneg
      · split_ifs
        exact mul_nonneg (hw0 0 h0S0) (by positivity)
      · exact Finset.sum_nonneg fun j hj => hw0 j (Finset.mem_of_mem_inter_left hj)
    -- At least one barycentric coordinate `v0` is strictly positive.
    have hex_pos : ∃ v0 : Fin (d + 1), 0 < baryCoord q v0 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ v : Fin (d + 1), baryCoord q v = 0 := fun v =>
        le_antisymm (hall v) (hbary_nonneg v)
      have h1 := sum_baryCoord q
      simp [hzero] at h1
    rcases hex_pos with ⟨v0, hv0_pos⟩
    -- Claim: EVERY barycentric coordinate of `q` is strictly positive.
    have hall_pos : ∀ v : Fin (d + 1), 0 < baryCoord q v := by
      intro v
      by_contra hle
      have hv_zero : baryCoord q v = 0 := le_antisymm (not_lt.mp hle) (hbary_nonneg v)
      rcases hw_ex S0 hS0P with ⟨w0, hw0_nn, hw0_1, hw0_sum⟩
      have hS0_v := hbary_part S0 hS0P w0 hw0_nn hw0_1 hw0_sum v
      simp only [hv_zero, h0S0, ↓reduceIte] at hS0_v
      have hterm1_nn : 0 ≤ w0 0 * (1 / ((d + 1 : ℕ) : ℝ)) :=
        mul_nonneg (hw0_nn 0 h0S0) (by positivity)
      have hterm2_nn : 0 ≤ ∑ j ∈ S0 ∩ vertexFiber d v, w0 j :=
        Finset.sum_nonneg fun j hj => hw0_nn j (Finset.mem_of_mem_inter_left hj)
      have hw0_zero : w0 0 = 0 := by
        have hmul : w0 0 * (1 / ((d + 1 : ℕ) : ℝ)) = 0 := by linarith
        have hinv : (1 : ℝ) / ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hmul).resolve_right hinv
      have hall_meet : ∀ S ∈ P, (S ∩ vertexFiber d v0).Nonempty := by
        intro S hSP
        by_cases hSS0 : S = S0
        · subst hSS0
          have hS0_v0 := hbary_part S hS0P w0 hw0_nn hw0_1 hw0_sum v0
          simp only [h0S0, ↓reduceIte, hw0_zero, zero_mul, zero_add] at hS0_v0
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sum_empty] at hS0_v0
          linarith
        · rcases hw_ex S hSP with ⟨w, hw_nn, hw_1, hw_sum⟩
          have h0_not : (0 : Fin (3 * (d + 1) + 1)) ∉ S := by
            intro h0S
            exact Finset.disjoint_left.mp (hdisj hS0P hSP (Ne.symm hSS0)) h0S0 h0S
          have hS_v0 := hbary_part S hSP w hw_nn hw_1 hw_sum v0
          simp only [h0_not, ↓reduceIte, zero_add] at hS_v0
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          rw [hempty, Finset.sum_empty] at hS_v0
          linarith
      have hcard_le : ∑ S ∈ P, (S ∩ vertexFiber d v0).card ≤ (vertexFiber d v0).card := by
        rw [← Finset.card_biUnion]
        · apply Finset.card_le_card
          intro j hj
          rcases Finset.mem_biUnion.mp hj with ⟨S, _, hjS⟩
          exact Finset.mem_of_mem_inter_right hjS
        · intro S1 hS1 S2 hS2 hne12
          exact (hdisj hS1 hS2 hne12).mono Finset.inter_subset_left Finset.inter_subset_left
      have hcard_ge : 4 ≤ ∑ S ∈ P, (S ∩ vertexFiber d v0).card := by
        calc
          4 = P.card := hcard.symm
          _ = ∑ _S ∈ P, 1 := by simp
          _ ≤ ∑ S ∈ P, (S ∩ vertexFiber d v0).card := by
            refine Finset.sum_le_sum fun S hSP => ?_
            exact Finset.card_pos.mpr (hall_meet S hSP)
      have h3 := card_vertexFiber d v0
      omega
    -- Now every part `S ∈ P.erase S0` meets every `vertexFiber d v`.
    have hother_meet : ∀ S ∈ P.erase S0, ∀ v : Fin (d + 1), 1 ≤ (S ∩ vertexFiber d v).card := by
      intro S hS v
      have hSP : S ∈ P := Finset.mem_of_mem_erase hS
      have hne0 : S ≠ S0 := Finset.ne_of_mem_erase hS
      have h0_not : (0 : Fin (3 * (d + 1) + 1)) ∉ S := by
        intro h0S
        exact Finset.disjoint_left.mp (hdisj hS0P hSP (Ne.symm hne0)) h0S0 h0S
      rcases hw_ex S hSP with ⟨w, hw_nn, hw_1, hw_sum⟩
      have hSv := hbary_part S hSP w hw_nn hw_1 hw_sum v
      simp only [h0_not, ↓reduceIte, zero_add] at hSv
      have hne_inter : (S ∩ vertexFiber d v).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        rw [hempty, Finset.sum_empty] at hSv
        linarith [hall_pos v]
      exact Finset.card_pos.mpr hne_inter
    have hcard_erase : (P.erase S0).card = 3 := by
      rw [Finset.card_erase_of_mem hS0P, hcard]
    have hsum_fiber : ∀ v : Fin (d + 1),
        ∑ S ∈ P.erase S0, (S ∩ vertexFiber d v).card ≤ 3 := by
      intro v
      calc
        ∑ S ∈ P.erase S0, (S ∩ vertexFiber d v).card
          = ((P.erase S0).biUnion (fun S => S ∩ vertexFiber d v)).card := by
            rw [Finset.card_biUnion]
            intro S1 hS1 S2 hS2 hne12
            exact (hdisj (Finset.mem_of_mem_erase hS1) (Finset.mem_of_mem_erase hS2) hne12).mono
              Finset.inter_subset_left Finset.inter_subset_left
        _ ≤ (vertexFiber d v).card := by
            apply Finset.card_le_card
            intro j hj
            rcases Finset.mem_biUnion.mp hj with ⟨S, _, hjS⟩
            exact Finset.mem_of_mem_inter_right hjS
        _ = 3 := card_vertexFiber d v
    have hcard_eq_one : ∀ S ∈ P.erase S0, ∀ v : Fin (d + 1), (S ∩ vertexFiber d v).card = 1 := by
      intro S hS v
      have hle := hsum_fiber v
      have hge : 3 ≤ ∑ T ∈ P.erase S0, (T ∩ vertexFiber d v).card := by
        calc
          3 = (P.erase S0).card := hcard_erase.symm
          _ = ∑ _T ∈ P.erase S0, 1 := by simp
          _ ≤ ∑ T ∈ P.erase S0, (T ∩ vertexFiber d v).card :=
            Finset.sum_le_sum fun T hT => hother_meet T hT v
      have heq3 : ∑ T ∈ P.erase S0, (T ∩ vertexFiber d v).card = ∑ _T ∈ P.erase S0, 1 := by
        have : ∑ _T ∈ P.erase S0, 1 = 3 := by simp [hcard_erase]
        omega
      have hall1 : ∀ T ∈ P.erase S0, (T ∩ vertexFiber d v).card = 1 := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨T0, hT0, hne1⟩
        have hgt1 : 1 < (T0 ∩ vertexFiber d v).card :=
          lt_of_le_of_ne (hother_meet T0 hT0 v) (Ne.symm hne1)
        have hstrict := Finset.sum_lt_sum (fun T hT => hother_meet T hT v) ⟨T0, hT0, hgt1⟩
        omega
      exact hall1 S hS
    have hS0_eq : S0 = {0} := by
      ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hjS0
        by_contra hj0
        set v := vertexOf j hj0
        have hjv : j ∈ vertexFiber d v := mem_vertexFiber_iff.mpr ⟨hj0, rfl⟩
        have hsub : (P.erase S0).biUnion (fun S => S ∩ vertexFiber d v) ⊆
            (vertexFiber d v).erase j := by
          intro x hx
          rcases Finset.mem_biUnion.mp hx with ⟨S, hS, hxS⟩
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_of_mem_inter_right hxS⟩
          intro hxj
          subst hxj
          exact Finset.disjoint_left.mp
            (hdisj hS0P (Finset.mem_of_mem_erase hS) (Ne.symm (Finset.ne_of_mem_erase hS)))
            hjS0 (Finset.mem_of_mem_inter_left hxS)
        have hcard_bi : ((P.erase S0).biUnion (fun S => S ∩ vertexFiber d v)).card = 3 := by
          rw [Finset.card_biUnion]
          · simp [Finset.sum_congr rfl fun S hS => hcard_eq_one S hS v, hcard_erase]
          · intro S1 hS1 S2 hS2 hne12
            exact (hdisj (Finset.mem_of_mem_erase hS1) (Finset.mem_of_mem_erase hS2) hne12).mono
              Finset.inter_subset_left Finset.inter_subset_left
        have hle2 := Finset.card_le_card hsub
        rw [hcard_bi, Finset.card_erase_of_mem hjv, card_vertexFiber] at hle2
        omega
      · rintro rfl
        exact h0S0
    refine ⟨⟨hcard, hne, hdisj, hunion⟩, hS0_eq ▸ hS0P, ?_⟩
    intro S hSP hSne v
    have hS_er : S ∈ P.erase S0 := Finset.mem_erase.mpr ⟨hS0_eq ▸ hSne, hSP⟩
    exact hcard_eq_one S hS_er v
  · rintro ⟨hpart, h0P, hmeet⟩
    refine ⟨hpart, simplexBarycenter d, ?_⟩
    intro S hSP
    rw [mem_convexHull_image_iff_exists_weights]
    by_cases hS0 : S = {0}
    · subst hS0
      refine ⟨fun _ => 1, fun _ _ => zero_le_one, by simp, ?_⟩
      simp [simplexBarycenterConfig_zero]
    · have h0_not : (0 : Fin (3 * (d + 1) + 1)) ∉ S := by
        intro h0S
        exact Finset.disjoint_left.mp (hpart.2.2.1 h0P hSP (Ne.symm hS0))
          (Finset.mem_singleton_self 0) h0S
      have hex_g : ∀ v : Fin (d + 1), ∃ j, S ∩ vertexFiber d v = {j} := fun v =>
        Finset.card_eq_one.mp (hmeet S hSP hS0 v)
      choose g hg using hex_g
      have hg_mem_S : ∀ v, g v ∈ S := fun v =>
        Finset.mem_of_mem_inter_left (hg v ▸ Finset.mem_singleton_self (g v))
      have hg_mem_fib : ∀ v, g v ∈ vertexFiber d v := fun v =>
        Finset.mem_of_mem_inter_right (hg v ▸ Finset.mem_singleton_self (g v))
      have hg_inj : Function.Injective g := by
        intro v1 v2 h12
        rcases mem_vertexFiber_iff.mp (hg_mem_fib v1) with ⟨hne1, hv1⟩
        rcases mem_vertexFiber_iff.mp (h12 ▸ hg_mem_fib v2) with ⟨hne2, hv2⟩
        rw [← hv1, ← hv2]
      have hS_eq : S = Finset.univ.image g := by
        ext j
        constructor
        · intro hjS
          have hj0 : j ≠ 0 := fun h => h0_not (h ▸ hjS)
          refine Finset.mem_image.mpr ⟨vertexOf j hj0, Finset.mem_univ _, ?_⟩
          have hj_inter : j ∈ S ∩ vertexFiber d (vertexOf j hj0) :=
            Finset.mem_inter.mpr ⟨hjS, mem_vertexFiber_iff.mpr ⟨hj0, rfl⟩⟩
          rw [hg] at hj_inter
          exact (Finset.mem_singleton.mp hj_inter).symm
        · intro hj
          rcases Finset.mem_image.mp hj with ⟨v, _, rfl⟩
          exact hg_mem_S v
      refine ⟨fun _ => (1 : ℝ) / ((d + 1 : ℕ) : ℝ), fun _ _ => by positivity, ?_, ?_⟩
      · rw [hS_eq, Finset.sum_image (fun v1 _ v2 _ h => hg_inj h)]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hm_pos]
      · rw [hS_eq, Finset.sum_image (fun v1 _ v2 _ h => hg_inj h)]
        have hval : ∀ v : Fin (d + 1), simplexBarycenterConfig d (g v) = simplexVertex d v := by
          intro v
          rcases Finset.mem_image.mp (hg_mem_fib v) with ⟨c, _, hc⟩
          rw [← hc, simplexBarycenterConfig_vertexCopy]
        simp_rw [hval]
        ext i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simplexBarycenter]
        rw [Fin.sum_univ_succ]
        have h0v : simplexVertex d 0 i = 0 := by simp [simplexVertex]
        have hsucc : ∀ k : Fin d, simplexVertex d k.succ i = if k = i then 1 else 0 := by
          intro k
          simp [simplexVertex, Pi.single_apply, eq_comm]
        simp [h0v, hsucc]

/-! ### Exact bijection counting the `6^d` sharp partitions -/

/-- Build a sharp 4-part partition from `d` permutations `π : Fin d → Equiv.Perm (Fin 3)`.
For vertex `0` we use the identity permutation; for vertex `k + 1` we use `π k`. -/
def sharpPartOfPerm (d : ℕ) (π : Fin d → Equiv.Perm (Fin 3)) (c : Fin 3) :
    Finset (Fin (3 * (d + 1) + 1)) :=
  Finset.univ.image fun v : Fin (d + 1) =>
    if h : v.val = 0 then vertexCopy d 0 c
    else vertexCopy d v (π ⟨v.val - 1, by omega⟩ c)

def sharpPartitionOfPerm (d : ℕ) (π : Fin d → Equiv.Perm (Fin 3)) :
    Finset (Finset (Fin (3 * (d + 1) + 1))) :=
  insert ({0} : Finset (Fin (3 * (d + 1) + 1)))
    (Finset.univ.image (sharpPartOfPerm d π))

theorem vertexCopy_zero_mem_sharpPartOfPerm (d : ℕ) (π : Fin d → Equiv.Perm (Fin 3)) (c : Fin 3) :
    vertexCopy d 0 c ∈ sharpPartOfPerm d π c := by
  rw [sharpPartOfPerm, Finset.mem_image]
  exact ⟨0, Finset.mem_univ _, by simp⟩

theorem sharpPartOfPerm_inter_fiber (d : ℕ) (π : Fin d → Equiv.Perm (Fin 3))
    (c : Fin 3) (v : Fin (d + 1)) :
    sharpPartOfPerm d π c ∩ vertexFiber d v =
      {if h : v.val = 0 then vertexCopy d 0 c
       else vertexCopy d v (π ⟨v.val - 1, by omega⟩ c)} := by
  ext j
  simp only [Finset.mem_inter, sharpPartOfPerm, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨u, rfl⟩, hjfib⟩
    split_ifs at hjfib ⊢ with hu hv hv
    · rfl
    · rcases mem_vertexFiber_iff.mp hjfib with ⟨_, huv⟩
      exfalso
      have : (vertexOf (vertexCopy d 0 c) (vertexCopy_ne_zero 0 c)).val = 0 := by
        simp [vertexOf, vertexCopy]
      rw [huv] at this
      exact hv this
    · rcases mem_vertexFiber_iff.mp hjfib with ⟨_, huv⟩
      exfalso
      have : (vertexOf (vertexCopy d u (π ⟨u.val - 1, by omega⟩ c))
          (vertexCopy_ne_zero u _)).val = u.val := by
        simp only [vertexOf, vertexCopy, Nat.add_sub_cancel]
        omega
      rw [huv] at this
      omega
    · rcases mem_vertexFiber_iff.mp hjfib with ⟨_, huv⟩
      have hu_eq : u = v := by
        have h1 : (vertexOf (vertexCopy d u (π ⟨u.val - 1, by omega⟩ c))
            (vertexCopy_ne_zero u _)).val = u.val := by
          simp only [vertexOf, vertexCopy, Nat.add_sub_cancel]
          omega
        exact Fin.ext (by rw [← h1, huv])
      subst hu_eq
      rfl
  · rintro rfl
    refine ⟨⟨v, rfl⟩, ?_⟩
    split_ifs with hv
    · have hv0 : v = 0 := Fin.ext hv
      subst hv0
      exact Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨π ⟨v.val - 1, by omega⟩ c, Finset.mem_univ _, rfl⟩

theorem sharpPartOfPerm_disjoint (d : ℕ) (π : Fin d → Equiv.Perm (Fin 3))
    {c1 c2 : Fin 3} (hne : c1 ≠ c2) :
    Disjoint (sharpPartOfPerm d π c1) (sharpPartOfPerm d π c2) := by
  rw [Finset.disjoint_left]
  intro j hj1 hj2
  rcases Finset.mem_image.mp hj1 with ⟨v1, _, rfl⟩
  rcases Finset.mem_image.mp hj2 with ⟨v2, _, h2⟩
  split_ifs at h2 with h1 h2v h2v
  · exact hne (vertexCopy_inj h2).2.symm
  · have := (vertexCopy_inj h2).1
    exact h2v (by rw [← this]; rfl)
  · have := (vertexCopy_inj h2).1
    exact h1 (by rw [this]; rfl)
  · rcases vertexCopy_inj h2 with ⟨hv, hc⟩
    subst hv
    exact hne ((π ⟨v2.val - 1, by omega⟩).injective hc).symm

theorem zero_not_mem_sharpPartOfPerm (d : ℕ) (π : Fin d → Equiv.Perm (Fin 3)) (c : Fin 3) :
    (0 : Fin (3 * (d + 1) + 1)) ∉ sharpPartOfPerm d π c := by
  intro h0
  rcases Finset.mem_image.mp h0 with ⟨v, _, hv⟩
  split_ifs at hv
  · exact vertexCopy_ne_zero 0 c hv
  · exact vertexCopy_ne_zero v _ hv

theorem sharpPartitionOfPerm_isSharp (d : ℕ) (π : Fin d → Equiv.Perm (Fin 3)) :
    IsSharpPartition d (sharpPartitionOfPerm d π) := by
  have hinj : Function.Injective (sharpPartOfPerm d π) := by
    intro c1 c2 h
    by_contra hne
    have hd := sharpPartOfPerm_disjoint d π hne
    rw [h] at hd
    have hmem := vertexCopy_zero_mem_sharpPartOfPerm d π c2
    exact Finset.disjoint_left.mp hd hmem hmem
  have h0_not_img : ({0} : Finset (Fin (3 * (d + 1) + 1))) ∉
      Finset.univ.image (sharpPartOfPerm d π) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
    have h0in : (0 : Fin (3 * (d + 1) + 1)) ∈ sharpPartOfPerm d π c := by
      rw [hc]; exact Finset.mem_singleton_self 0
    exact zero_not_mem_sharpPartOfPerm d π c h0in
  refine ⟨⟨?_, ?_, ?_, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
  · rw [sharpPartitionOfPerm, Finset.card_insert_of_notMem h0_not_img,
      Finset.card_image_of_injective _ hinj]
    simp
  · intro S hS
    rcases Finset.mem_insert.mp hS with rfl | hSimg
    · exact Finset.singleton_nonempty 0
    · rcases Finset.mem_image.mp hSimg with ⟨c, _, rfl⟩
      exact ⟨vertexCopy d 0 c, vertexCopy_zero_mem_sharpPartOfPerm d π c⟩
  · intro S1 hS1 S2 hS2 hne
    rcases Finset.mem_insert.mp hS1 with rfl | hS1img <;>
    rcases Finset.mem_insert.mp hS2 with rfl | hS2img
    · exact (hne rfl).elim
    · rcases Finset.mem_image.mp hS2img with ⟨c2, _, rfl⟩
      exact Finset.disjoint_singleton_left.mpr (zero_not_mem_sharpPartOfPerm d π c2)
    · rcases Finset.mem_image.mp hS1img with ⟨c1, _, rfl⟩
      exact Finset.disjoint_singleton_right.mpr (zero_not_mem_sharpPartOfPerm d π c1)
    · rcases Finset.mem_image.mp hS1img with ⟨c1, _, rfl⟩
      rcases Finset.mem_image.mp hS2img with ⟨c2, _, rfl⟩
      exact sharpPartOfPerm_disjoint d π (fun h => hne (by rw [h]))
  · ext j
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    by_cases hj : j = 0
    · subst hj
      exact ⟨{0}, Finset.mem_insert_self _ _, Finset.mem_singleton_self 0⟩
    · set v := vertexOf j hj
      set c := copyOf j hj
      by_cases hv : v.val = 0
      · refine ⟨sharpPartOfPerm d π c, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩), ?_⟩
        rw [sharpPartOfPerm, Finset.mem_image]
        refine ⟨v, Finset.mem_univ _, ?_⟩
        simp only [hv, ↓reduceDIte]
        have hv0 : v = 0 := Fin.ext hv
        rw [← hv0]
        exact vertexCopy_vertexOf_copyOf j hj
      · set c0 := (π ⟨v.val - 1, by omega⟩).symm c
        refine ⟨sharpPartOfPerm d π c0, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨c0, Finset.mem_univ _, rfl⟩), ?_⟩
        rw [sharpPartOfPerm, Finset.mem_image]
        refine ⟨v, Finset.mem_univ _, ?_⟩
        simp only [hv, ↓reduceDIte, c0, Equiv.apply_symm_apply]
        exact vertexCopy_vertexOf_copyOf j hj
  · intro S hS hSne v
    rcases Finset.mem_insert.mp hS with rfl | hSimg
    · exact (hSne rfl).elim
    · rcases Finset.mem_image.mp hSimg with ⟨c, _, rfl⟩
      rw [sharpPartOfPerm_inter_fiber]
      simp

theorem sharpPartitionOfPerm_injective (d : ℕ) :
    Function.Injective (sharpPartitionOfPerm d) := by
  intro π1 π2 heq
  funext k
  ext c
  -- The unique part of `sharpPartitionOfPerm d π1` containing `vertexCopy d 0 c` is
  -- `sharpPartOfPerm d π1 c`. The same part must equal `sharpPartOfPerm d π2 c`!
  have hmem1 : sharpPartOfPerm d π1 c ∈ sharpPartitionOfPerm d π2 := by
    rw [← heq]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)
  have hne0 : sharpPartOfPerm d π1 c ≠ {0} := by
    intro h
    have h0 : (0 : Fin (3 * (d + 1) + 1)) ∈ sharpPartOfPerm d π1 c := by
      rw [h]; exact Finset.mem_singleton_self 0
    exact zero_not_mem_sharpPartOfPerm d π1 c h0
  rcases Finset.mem_insert.mp hmem1 with h0 | himg
  · exact (hne0 h0).elim
  · rcases Finset.mem_image.mp himg with ⟨c', _, hc'⟩
    have hmem_v0 : vertexCopy d 0 c ∈ sharpPartOfPerm d π2 c' := by
      rw [hc']; exact vertexCopy_zero_mem_sharpPartOfPerm d π1 c
    have hcc' : c' = c := by
      by_contra hne
      have hd := sharpPartOfPerm_disjoint d π2 hne
      exact Finset.disjoint_left.mp hd hmem_v0 (vertexCopy_zero_mem_sharpPartOfPerm d π2 c)
    subst hcc'
    have hinter := congrArg (fun S => S ∩ vertexFiber d k.succ) hc'
    rw [sharpPartOfPerm_inter_fiber, sharpPartOfPerm_inter_fiber] at hinter
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta,
      Finset.singleton_inj] at hinter
    exact congrArg Fin.val (vertexCopy_inj hinter).2.symm

theorem sharpPartitionOfPerm_surjective (d : ℕ)
    (P : Finset (Finset (Fin (3 * (d + 1) + 1)))) (hP : IsSharpPartition d P) :
    ∃ π : Fin d → Equiv.Perm (Fin 3), sharpPartitionOfPerm d π = P := by
  classical
  rcases hP with ⟨⟨hcard, _, hdisj, hunion⟩, h0P, hmeet⟩
  -- For each `c : Fin 3`, find the unique part `part c ∈ P` containing `vertexCopy d 0 c`.
  have hpart_ex : ∀ c : Fin 3, ∃ S ∈ P, vertexCopy d 0 c ∈ S := by
    intro c
    have hmem : vertexCopy d 0 c ∈ P.biUnion id := by rw [hunion]; exact Finset.mem_univ _
    rcases Finset.mem_biUnion.mp hmem with ⟨S, hSP, hcS⟩
    exact ⟨S, hSP, hcS⟩
  choose part hpart_mem hpart_has using hpart_ex
  have hpart_ne0 : ∀ c : Fin 3, part c ≠ {0} := by
    intro c heq
    have hc := hpart_has c
    rw [heq, Finset.mem_singleton] at hc
    exact vertexCopy_ne_zero 0 c hc
  have hpart_inj : Function.Injective part := by
    intro c1 c2 h
    have hcard1 := hmeet (part c1) (hpart_mem c1) (hpart_ne0 c1) 0
    rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
    have hm1 : vertexCopy d 0 c1 ∈ part c1 ∩ vertexFiber d 0 :=
      Finset.mem_inter.mpr ⟨hpart_has c1, Finset.mem_image.mpr ⟨c1, Finset.mem_univ _, rfl⟩⟩
    have hm2 : vertexCopy d 0 c2 ∈ part c1 ∩ vertexFiber d 0 :=
      Finset.mem_inter.mpr ⟨h ▸ hpart_has c2, Finset.mem_image.mpr ⟨c2, Finset.mem_univ _, rfl⟩⟩
    rw [hx, Finset.mem_singleton] at hm1 hm2
    exact (vertexCopy_inj (hm1.trans hm2.symm)).2
  have hP_eq : P = insert ({0} : Finset (Fin (3 * (d + 1) + 1))) (Finset.univ.image part) := by
    apply Finset.eq_of_subset_of_card_le
    · intro S hS
      by_contra hnot
      -- Impossible since RHS already has cardinality 4 and is a subset of P.
      have hsub : insert ({0} : Finset (Fin (3 * (d + 1) + 1))) (Finset.univ.image part) ⊆ P := by
        intro T hT
        rcases Finset.mem_insert.mp hT with rfl | hTimg
        · exact h0P
        · rcases Finset.mem_image.mp hTimg with ⟨c, _, rfl⟩
          exact hpart_mem c
      have h0not : ({0} : Finset (Fin (3 * (d + 1) + 1))) ∉ Finset.univ.image part := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
        exact hpart_ne0 c hc
      have hcard_rhs : (insert ({0} : Finset (Fin (3 * (d + 1) + 1)))
          (Finset.univ.image part)).card = 4 := by
        rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective _ hpart_inj]
        simp
      have heq_sub := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hcard_rhs])
      rw [← heq_sub] at hS
      exact hnot hS
    · have h0not : ({0} : Finset (Fin (3 * (d + 1) + 1))) ∉ Finset.univ.image part := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
        exact hpart_ne0 c hc
      rw [hcard, Finset.card_insert_of_notMem h0not, Finset.card_image_of_injective _ hpart_inj]
      simp
  -- For each `k : Fin d` and `c : Fin 3`, `part c ∩ vertexFiber d k.succ` has size 1,
  -- giving a unique copy `f k c : Fin 3`.
  have hf_ex : ∀ (k : Fin d) (c : Fin 3), ∃ c' : Fin 3, vertexCopy d k.succ c' ∈ part c := by
    intro k c
    have hcard1 := hmeet (part c) (hpart_mem c) (hpart_ne0 c) k.succ
    rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
    have hx_mem : x ∈ part c ∩ vertexFiber d k.succ := hx ▸ Finset.mem_singleton_self x
    rcases Finset.mem_image.mp (Finset.mem_of_mem_inter_right hx_mem) with ⟨c', _, rfl⟩
    exact ⟨c', Finset.mem_of_mem_inter_left hx_mem⟩
  choose f hf_mem using hf_ex
  have hf_inj : ∀ k : Fin d, Function.Injective (f k) := by
    intro k c1 c2 h
    by_contra hne
    have hd := hdisj (hpart_mem c1) (hpart_mem c2) (fun heq => hne (hpart_inj heq))
    exact Finset.disjoint_left.mp hd (hf_mem k c1) (h ▸ hf_mem k c2)
  let π : Fin d → Equiv.Perm (Fin 3) := fun k => Equiv.ofBijective (f k)
    ((Finite.injective_iff_bijective).mp (hf_inj k))
  refine ⟨π, ?_⟩
  rw [sharpPartitionOfPerm, hP_eq]
  congr 1
  ext S
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hpart_eq : ∀ c : Fin 3, sharpPartOfPerm d π c = part c := by
    intro c
    ext j
    constructor
    · intro hj
      rcases Finset.mem_image.mp hj with ⟨v, _, rfl⟩
      split_ifs with hv
      · exact hpart_has c
      · have hv' : v = (⟨v.val - 1, by omega⟩ : Fin d).succ := by ext; simp; omega
        have hmem := hf_mem ⟨v.val - 1, by omega⟩ c
        rw [← hv'] at hmem
        exact hmem
    · intro hj
      have hj0 : j ≠ 0 := by
        intro h0
        subst h0
        exact Finset.disjoint_left.mp (hdisj h0P (hpart_mem c) (Ne.symm (hpart_ne0 c)))
          (Finset.mem_singleton_self 0) hj
      set v := vertexOf j hj0
      have hj_inter : j ∈ part c ∩ vertexFiber d v :=
        Finset.mem_inter.mpr ⟨hj, mem_vertexFiber_iff.mpr ⟨hj0, rfl⟩⟩
      have hcard1 := hmeet (part c) (hpart_mem c) (hpart_ne0 c) v
      rcases Finset.card_eq_one.mp hcard1 with ⟨x, hx⟩
      have hjx : j = x := by
        rw [hx, Finset.mem_singleton] at hj_inter
        exact hj_inter
      rw [sharpPartOfPerm, Finset.mem_image]
      refine ⟨v, Finset.mem_univ _, ?_⟩
      split_ifs with hv
      · have hv0 : v = 0 := Fin.ext hv
        have hm0 : vertexCopy d 0 c ∈ part c ∩ vertexFiber d v :=
          Finset.mem_inter.mpr ⟨hpart_has c, hv0 ▸ Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩
        rw [hx, Finset.mem_singleton] at hm0
        exact hm0.trans hjx.symm
      · have hv' : v = (⟨v.val - 1, by omega⟩ : Fin d).succ := by ext; simp; omega
        have hmf : vertexCopy d v (π ⟨v.val - 1, by omega⟩ c) ∈ part c ∩ vertexFiber d v := by
          refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩
          have hm := hf_mem ⟨v.val - 1, by omega⟩ c
          rw [← hv'] at hm
          exact hm
        rw [hx, Finset.mem_singleton] at hmf
        exact hmf.trans hjx.symm
  simp [hpart_eq]

/-- **Remark 1.3 (`rem:sharp`)**: For every `d ≥ 0`, the simplex-and-barycenter
configuration of `3 * (d + 1) + 1` points in `ℝ^d` has exactly `6 ^ d` unordered
four-part Tverberg partitions. -/
theorem tverbergCount_simplexBarycenter (d : ℕ) :
    tverbergCount 4 (simplexBarycenterConfig d) = 6 ^ d := by
  classical
  have heq : tverbergPartitions 4 (simplexBarycenterConfig d) =
      Finset.univ.image (sharpPartitionOfPerm d) := by
    ext P
    rw [mem_tverbergPartitions_iff, isTverbergPartition_simplexBarycenter_iff, Finset.mem_image]
    constructor
    · intro hP
      rcases sharpPartitionOfPerm_surjective d P hP with ⟨π, rfl⟩
      exact ⟨π, Finset.mem_univ _, rfl⟩
    · rintro ⟨π, _, rfl⟩
      exact sharpPartitionOfPerm_isSharp d π
  rw [tverbergCount, heq, Finset.card_image_of_injective _ (sharpPartitionOfPerm_injective d),
    Finset.card_univ, Fintype.card_pi]
  have hperm : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
  simp [hperm]

/-- Upper bound `Tv_4(d) ≤ 6^d` from Remark 1.3. -/
theorem Tv_four_le (d : ℕ) : Tv 4 d ≤ 6 ^ d := by
  rw [← tverbergCount_simplexBarycenter d]
  exact Tv_le_tverbergCount (r := 4) (d := d) (simplexBarycenterConfig d)

/-- Sharp planar upper bound `Tv_4(2) ≤ 36` witnessed by `simplexBarycenterConfig 2`. -/
theorem Tv_four_two_le : Tv 4 2 ≤ 36 := by
  simpa using Tv_four_le 2

end SierksmaTv42
