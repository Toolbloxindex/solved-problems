import OMAStatements.S_mo_498158

open OMA.S_mo_498158
open scoped BigOperators

namespace Hodge498158

def edgeSet (b : Bool) := if b then edgesB else edgesA

def complex (b : Bool) := joinEdge (edgeSet b)

def facet (e : Finset Vertex) : Finset Vertex := insert 6 (insert 7 e)

instance decJoin (es : Finset (Finset Vertex)) (s : Finset Vertex) :
    Decidable (joinEdge es s) := by
  unfold joinEdge
  infer_instance

instance decComplex (b : Bool) (s : Finset Vertex) : Decidable (complex b s) :=
  decJoin (edgeSet b) s

lemma facet_card (b : Bool) : ∀ e ∈ edgeSet b, (facet e).card = 4 := by
  cases b <;> decide +kernel

lemma firstEdge (b : Bool) : ({0, 2} : Finset Vertex) ∈ edgeSet b := by
  cases b <;> decide +kernel

lemma facet_mem (b : Bool) (e : Finset Vertex) (he : e ∈ edgeSet b) :
    complex b (facet e) := ⟨e, he, Finset.Subset.rfl⟩

lemma pure (b : Bool) : PureThree (complex b) := by
  refine ⟨⟨facet {0, 2}, facet_mem b _ (firstEdge b), facet_card b _ (firstEdge b)⟩, ?_⟩
  rintro s ⟨e, he, hs⟩
  exact ⟨facet e, facet_mem b e he, facet_card b e he, hs⟩

def apex : Vertex → ℝ := Pi.single 6 1

lemma apex_mem (b : Bool) : apex ∈ realization (complex b) := by
  change (∀ v, 0 ≤ apex v) ∧ (∑ v, apex v) = 1 ∧ _
  refine ⟨?_, ?_, ⟨{0, 2}, firstEdge b, ?_⟩⟩
  · intro v
    by_cases h : v = 6 <;> simp [apex, h]
  · simp [apex]
  · intro v hv
    have hn := (Finset.mem_filter.mp hv).2
    have h : v = 6 := by
      by_contra hv'
      exact hn (by simp [apex, hv'])
    simp [h]

lemma simplyConnected (b : Bool) : SimplyConnectedSpace ↥(realization (complex b)) := by
  have hstar : StarConvex ℝ apex (realization (complex b)) := by
    intro x hx a c ha hc hac
    change (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = 1 ∧ _ at hx
    obtain ⟨hx0, hx1, e, he, hs⟩ := hx
    change (∀ v, 0 ≤ (a • apex + c • x) v) ∧
      (∑ v, (a • apex + c • x) v) = 1 ∧ _
    have hp := apex_mem b
    change (∀ v, 0 ≤ apex v) ∧ (∑ v, apex v) = 1 ∧ _ at hp
    refine ⟨?_, ?_, ⟨e, he, ?_⟩⟩
    · intro v
      exact add_nonneg (mul_nonneg ha (hp.1 v)) (mul_nonneg hc (hx0 v))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hp.2.1, hx1, mul_one, hac]
    · intro v hv
      by_contra hvt
      have hv6 : v ≠ 6 := by
        intro h
        exact hvt (by simp [h])
      have hxv : x v = 0 := by
        by_contra hne
        exact hvt (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      exact (Finset.mem_filter.mp hv).2
        (by simp [apex, hv6, hxv])
  let : ContractibleSpace ↥(realization (complex b)) :=
    hstar.contractibleSpace ⟨apex, apex_mem b⟩
  exact SimplyConnectedSpace.ofContractible _

def neighbors (X : OMA.S_mo_498158.Complex) [DecidablePred X] (v : Vertex) : Finset Vertex :=
  Finset.univ.filter fun w => w ≠ v ∧ X {v, w}

lemma not_iso : ¬ Isomorphic (complex false) (complex true) := by
  rintro ⟨e, h⟩
  have hm : (neighbors (complex false) 0).map e.toEmbedding =
      neighbors (complex true) (e 0) := by
    ext w
    simp only [neighbors, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨v, ⟨hv, hvX⟩, rfl⟩
      refine ⟨fun he => hv (e.injective he), ?_⟩
      simpa only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply]
        using (h _).mp hvX
    · rintro ⟨hw, hwX⟩
      refine ⟨e.symm w, ⟨?_, (h _).mpr ?_⟩, e.apply_symm_apply w⟩
      · intro hv
        exact hw (by simpa only [e.apply_symm_apply] using congrArg e hv)
      · simpa only [Finset.map_insert, Finset.map_singleton, Equiv.toEmbedding_apply,
          e.apply_symm_apply] using hwX
  have hA : (neighbors (complex false) 0).card = 6 := by decide +kernel
  have hB : ∀ v : Vertex, (neighbors (complex true) v).card ≠ 6 := by decide +kernel
  exact hB (e 0) (by rw [← hm, Finset.card_map, hA])

def adjacent (b : Bool) (s t : Finset Vertex) : Prop :=
  complex b s ∧ s.card = 4 ∧ complex b t ∧ t.card = 4 ∧ (s ∩ t).card = 3

instance (b : Bool) (s t : Finset Vertex) : Decidable (adjacent b s t) := by
  unfold adjacent
  infer_instance

instance (b : Bool) : Std.Symm (adjacent b) :=
  ⟨fun s t ⟨hs, hsc, ht, htc, hst⟩ =>
    ⟨ht, htc, hs, hsc, by simpa only [Finset.inter_comm t s] using hst⟩⟩

lemma paths (b : Bool) (e : Finset Vertex) (he : e ∈ edgeSet b) :
    Relation.ReflTransGen (adjacent b) (facet {0, 2}) (facet e) := by
  cases b
  · have hs : e = {0, 2} ∨ e = {0, 3} ∨ e = {0, 4} ∨ e = {0, 5} ∨
        e = {1, 4} ∨ e = {1, 5} ∨ e = {2, 3} := by
      change e ∈ edgesA at he
      simpa only [edgesA, Finset.mem_insert,
        Finset.mem_singleton] using he
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .tail (b := facet {0, 4}) (.single (by decide)) (by decide)
    · exact .tail (b := facet {0, 5}) (.single (by decide)) (by decide)
    · exact .single (by decide)
  · have hs : e = {0, 2} ∨ e = {0, 4} ∨ e = {0, 5} ∨ e = {1, 2} ∨
        e = {1, 4} ∨ e = {1, 5} ∨ e = {2, 3} := by
      change e ∈ edgesB at he
      simpa only [edgesB, Finset.mem_insert,
        Finset.mem_singleton] using he
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .tail (b := facet {1, 2}) (.single (by decide)) (by decide)
    · exact .tail (b := facet {1, 2}) (.single (by decide)) (by decide)
    · exact .single (by decide)

lemma connected (b : Bool) : FaceConnected (complex b) := by
  have reaches (s : Finset Vertex) (hs : complex b s) (hc : s.card = 4) :
      Relation.ReflTransGen (adjacent b) (facet {0, 2}) s := by
    obtain ⟨e, he, hse⟩ := hs
    have h : s = facet e := Finset.eq_of_subset_of_card_le hse (by rw [hc, facet_card b e he])
    rw [h]
    exact paths b e he
  intro s t hs hsc ht htc
  change Relation.ReflTransGen (adjacent b) s t
  exact (Relation.ReflTransGen.stdSymm.symm _ _ (reaches s hs hsc)).trans (reaches t ht htc)

def faceCount : ℕ → ℕ
  | 0 => 8
  | 1 => 20
  | 2 => 20
  | 3 => 7
  | _ => 0

def faceList : Bool → ℕ → List (Finset Vertex)
  | _, 0 => [{0}, {1}, {2}, {3}, {4}, {5}, {6}, {7}]
  | false, 1 =>
    [{0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {1, 4}, {1, 5}, {1, 6}, {1, 7},
     {2, 3}, {2, 6}, {2, 7}, {3, 6}, {3, 7}, {4, 6}, {4, 7}, {5, 6}, {5, 7}, {6, 7}]
  | true, 1 =>
    [{0, 2}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {1, 2}, {1, 4}, {1, 5}, {1, 6}, {1, 7},
     {2, 3}, {2, 6}, {2, 7}, {3, 6}, {3, 7}, {4, 6}, {4, 7}, {5, 6}, {5, 7}, {6, 7}]
  | false, 2 =>
    [{0, 2, 6}, {0, 2, 7}, {0, 3, 6}, {0, 3, 7}, {0, 4, 6}, {0, 4, 7}, {0, 5, 6}, {0, 5, 7}, {0, 6, 7}, {1, 4, 6},
     {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 6}, {2, 3, 7}, {2, 6, 7}, {3, 6, 7}, {4, 6, 7}, {5, 6, 7}]
  | true, 2 =>
    [{0, 2, 6}, {0, 2, 7}, {0, 4, 6}, {0, 4, 7}, {0, 5, 6}, {0, 5, 7}, {0, 6, 7}, {1, 2, 6}, {1, 2, 7}, {1, 4, 6},
     {1, 4, 7}, {1, 5, 6}, {1, 5, 7}, {1, 6, 7}, {2, 3, 6}, {2, 3, 7}, {2, 6, 7}, {3, 6, 7}, {4, 6, 7}, {5, 6, 7}]
  | false, 3 => [{0, 2, 6, 7}, {0, 3, 6, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 4, 6, 7}, {1, 5, 6, 7}, {2, 3, 6, 7}]
  | true, 3 => [{0, 2, 6, 7}, {0, 4, 6, 7}, {0, 5, 6, 7}, {1, 2, 6, 7}, {1, 4, 6, 7}, {1, 5, 6, 7}, {2, 3, 6, 7}]
  | _, _ => []

def actualFaces (b : Bool) (k : ℕ) : Finset (Finset Vertex) :=
  (edgeSet b).biUnion fun e => (facet e).powersetCard (k + 1)

lemma mem_actualFaces (b : Bool) (k : ℕ) (s : Finset Vertex) :
    s ∈ actualFaces b k ↔ complex b s ∧ s.card = k + 1 := by
  simp only [actualFaces, Finset.mem_biUnion, Finset.mem_powersetCard]
  exact ⟨fun ⟨e, he, hs, hc⟩ => ⟨⟨e, he, hs⟩, hc⟩,
    fun ⟨⟨e, he, hs⟩, hc⟩ => ⟨e, he, hs, hc⟩⟩

lemma faceList_length (b : Bool) (k : ℕ) : (faceList b k).length = faceCount k := by
  cases b <;> (obtain _ | _ | _ | _ | k := k) <;> rfl

set_option maxHeartbeats 800000 in
lemma faceList_data (b : Bool) (k : ℕ) (hk : k ≤ 4) :
    (faceList b k).Nodup ∧ (faceList b k).toFinset = actualFaces b k := by
  cases b <;> interval_cases k <;> decide +kernel

def orderedFace (b : Bool) (k : ℕ) (i : Fin (faceCount k)) : Finset Vertex :=
  (faceList b k).get (Fin.cast (faceList_length b k).symm i)

lemma orderedFace_spec (b : Bool) (k : ℕ) (hk : k ≤ 4) (i : Fin (faceCount k)) :
    complex b (orderedFace b k i) ∧ (orderedFace b k i).card = k + 1 := by
  apply (mem_actualFaces b k _).mp
  rw [← (faceList_data b k hk).2]
  apply List.mem_toFinset.mpr
  exact List.get_mem _ _

noncomputable def faceEquiv (b : Bool) (k : ℕ) (hk : k ≤ 4) :
    Fin (faceCount k) ≃ Face (complex b) k :=
  Equiv.ofBijective (fun i => ⟨orderedFace b k i, orderedFace_spec b k hk i⟩) (by
    constructor
    · intro i j h
      have hh := congrArg Subtype.val h
      change orderedFace b k i = orderedFace b k j at hh
      unfold orderedFace at hh
      apply Fin.cast_injective (faceList_length b k).symm
      have hn := (faceList_data b k hk).1
      exact (List.Nodup.get_inj_iff hn).mp hh
    · intro s
      have hm : s.val ∈ faceList b k := by
        apply List.mem_toFinset.mp
        rw [(faceList_data b k hk).2]
        exact (mem_actualFaces b k _).mpr s.property
      obtain ⟨j, hj⟩ := List.get_of_mem hm
      exact ⟨Fin.cast (faceList_length b k) j, Subtype.ext (by
        change orderedFace b k (Fin.cast (faceList_length b k) j) = s.val
        simpa only [orderedFace, Fin.cast_cast, Fin.cast_refl, id_eq] using hj)⟩)

noncomputable local instance (X : OMA.S_mo_498158.Complex) (k : ℕ) :
    Fintype (Face X k) := OMA.S_mo_498158.instFintypeFace X k

noncomputable local instance (X : OMA.S_mo_498158.Complex) (k : ℕ) :
    DecidableEq (Face X k) := OMA.S_mo_498158.instDecidableEqFace X k

def finiteBoundary (b : Bool) (k : ℕ) :
    Matrix (Fin (faceCount k)) (Fin (faceCount (k + 1))) ℤ :=
  fun i j =>
    let s := orderedFace b k i
    let t := orderedFace b (k + 1) j
    ∑ v ∈ t, if t.erase v = s then (-1 : ℤ) ^ (t.filter (fun w => w < v)).card else 0

def finiteLap (b : Bool) : (k : ℕ) → Matrix (Fin (faceCount k)) (Fin (faceCount k)) ℤ
  | 0 => finiteBoundary b 0 * (finiteBoundary b 0).transpose
  | k + 1 => (finiteBoundary b k).transpose * finiteBoundary b k +
      finiteBoundary b (k + 1) * (finiteBoundary b (k + 1)).transpose

lemma indexedLap (b : Bool) (k : ℕ) (hk : k ≤ 3) :
    (laplacian (complex b) k).submatrix (faceEquiv b k (by omega))
      (faceEquiv b k (by omega)) = finiteLap b k := by
  cases k with
  | zero =>
    rw [laplacian, finiteLap, ← Matrix.submatrix_mul_equiv _ _ _ (faceEquiv b 1 (by omega)) _]
    rfl
  | succ k =>
    let e := faceEquiv b (k + 1) (by omega)
    let D := boundary (complex b) k
    let E := boundary (complex b) (k + 1)
    rw [laplacian, finiteLap]
    change (D.transpose * D).submatrix e e + (E * E.transpose).submatrix e e = _
    rw [← Matrix.submatrix_mul_equiv _ _ _ (faceEquiv b k (by omega)) _,
      ← Matrix.submatrix_mul_equiv _ _ _ (faceEquiv b (k + 2) (by omega)) _]
    rfl

lemma lap_charpoly (b : Bool) (k : ℕ) (hk : k ≤ 3) :
    (laplacian (complex b) k).charpoly = (finiteLap b k).charpoly := by
  calc
    _ = ((Matrix.reindex (faceEquiv b k (by omega)).symm (faceEquiv b k (by omega)).symm)
          (laplacian (complex b) k)).charpoly :=
      (Matrix.charpoly_reindex _ _).symm
    _ = _ := by rw [Matrix.reindex_apply, Equiv.symm_symm, indexedLap b k hk]

lemma lap_charpoly_empty (b : Bool) (k : ℕ) (hk : 4 ≤ k) :
    (laplacian (complex b) k).charpoly = 1 := by
  have : IsEmpty (Face (complex b) k) := ⟨fun s => by
    obtain ⟨e, he, hs⟩ := s.property.1
    have hc : s.val.card ≤ (facet e).card := Finset.card_le_card hs
    rw [s.property.2, facet_card b e he] at hc
    omega⟩
  exact Matrix.det_isEmpty
-- The characteristic matrices intertwine over ℤ[X], where the determinant
-- of the intertwiner can be cancelled.
lemma charpoly_of_scaled_inverse {n : ℕ} (A B P Q : Matrix (Fin n) (Fin n) ℤ)
    (d : ℤ) (hd : d ≠ 0) (hPQ : P * Q = d • 1) (hAP : A * P = P * B) :
    A.charpoly = B.charpoly := by
  have hP : P.det ≠ 0 := by
    intro hz
    have hh := congrArg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one, hz, zero_mul] at hh
    exact (pow_ne_zero _ hd) hh.symm
  have hs : (Matrix.scalar (Fin n)) (Polynomial.X : Polynomial ℤ) * Polynomial.C.mapMatrix P =
      Polynomial.C.mapMatrix P * (Matrix.scalar (Fin n)) Polynomial.X := by
    change Matrix.diagonal (fun _ => Polynomial.X) * _ =
      _ * Matrix.diagonal (fun _ => Polynomial.X)
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  have hC : A.charmatrix * Polynomial.C.mapMatrix P =
      Polynomial.C.mapMatrix P * B.charmatrix := by
    have hm := congrArg (Polynomial.C.mapMatrix) hAP
    rw [map_mul, map_mul] at hm
    rw [Matrix.charmatrix, Matrix.charmatrix, sub_mul, mul_sub, hm, hs]
  have hD := congrArg Matrix.det hC
  rw [Matrix.det_mul, Matrix.det_mul] at hD
  have hPC : (Polynomial.C.mapMatrix P).det ≠ 0 := by
    rw [← Polynomial.C.map_det]
    simpa using hP
  apply mul_right_cancel₀ hPC
  simpa only [Matrix.charpoly, mul_comm] using hD

-- Matrix certificates in the face orders above. The two integer matrices
-- for each degree are an intertwiner and a scaled inverse.
def fromRows {n m : ℕ} (rows : List (List ℤ)) : Matrix (Fin n) (Fin m) ℤ :=
  fun i j => (rows.getD i.val []).getD j.val 0

def a0 : Matrix (Fin 8) (Fin 8) ℤ := fromRows [
    [6, 0, -1, -1, -1, -1, -1, -1],
    [0, 4, 0, 0, -1, -1, -1, -1],
    [-1, 0, 4, -1, 0, 0, -1, -1],
    [-1, 0, -1, 4, 0, 0, -1, -1],
    [-1, -1, 0, 0, 4, 0, -1, -1],
    [-1, -1, 0, 0, 0, 4, -1, -1],
    [-1, -1, -1, -1, -1, -1, 7, -1],
    [-1, -1, -1, -1, -1, -1, -1, 7]
  ]

def b0 : Matrix (Fin 8) (Fin 8) ℤ := fromRows [
    [5, 0, -1, 0, -1, -1, -1, -1],
    [0, 5, -1, 0, -1, -1, -1, -1],
    [-1, -1, 5, -1, 0, 0, -1, -1],
    [0, 0, -1, 3, 0, 0, -1, -1],
    [-1, -1, 0, 0, 4, 0, -1, -1],
    [-1, -1, 0, 0, 0, 4, -1, -1],
    [-1, -1, -1, -1, -1, -1, 7, -1],
    [-1, -1, -1, -1, -1, -1, -1, 7]
  ]

def p0 : Matrix (Fin 8) (Fin 8) ℤ := fromRows [
    [1, 1, -1, 1, 0, 0, 0, 0],
    [1, 1, 1, -1, 0, 0, 0, 0],
    [1, -1, 1, 1, 0, 0, 0, 0],
    [-1, 1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 2]
  ]

def q0 : Matrix (Fin 8) (Fin 8) ℤ := fromRows [
    [1, 1, 1, -1, 0, 0, 0, 0],
    [1, 1, -1, 1, 0, 0, 0, 0],
    [-1, 1, 1, 1, 0, 0, 0, 0],
    [1, -1, 1, 1, 0, 0, 0, 0],
    [0, 0, 0, 0, 2, 0, 0, 0],
    [0, 0, 0, 0, 0, 2, 0, 0],
    [0, 0, 0, 0, 0, 0, 2, 0],
    [0, 0, 0, 0, 0, 0, 0, 2]
  ]

def a1 : Matrix (Fin 20) (Fin 20) ℤ := fromRows [
    [4, 1, 1, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 4, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 4, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 1, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 7, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]
  ]

def b1 : Matrix (Fin 20) (Fin 20) ℤ := fromRows [
    [4, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 4, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 1, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [1, 0, 0, 0, 0, 4, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 1, 4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 1, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [-1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 1, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 5, 0, 1, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 5, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8]
  ]

def p1 : Matrix (Fin 20) (Fin 20) ℤ := fromRows [
    [20, 20, -10, 28, 0, -20, -20, 10, -32, 0, -30, -8, 0, 4, 0, 4, 0, 4, 0, 0],
    [0, 0, 30, -28, 0, 0, 0, -30, 32, 0, -30, 8, 0, -4, 0, -4, 0, -4, 0, 0],
    [25, -5, -5, 0, 0, 5, 35, -25, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [5, 5, 5, 0, 0, 25, -35, 25, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0, -30, 0, 30, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0, -30, 0, 30, 0, 0, 0, 0, 0],
    [-45, 30, -30, 0, 0, 15, 30, 30, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-25, -40, 20, 0, 0, -5, 40, 40, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0, 30, 0, -30, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 30, 0, 0, 0, 0, 30, 0, 0, 30, 0, -30, 0, 0, 0, 0, 0],
    [10, 10, -20, -56, 0, -10, -10, 20, 64, 0, 0, 16, 0, -8, 0, -8, 0, -8, 0, 0],
    [0, 0, 0, 2, 28, 0, 0, 0, 2, -32, 0, 38, -8, 26, 4, -4, 4, -4, 4, 0],
    [12, -12, -12, 0, 2, 12, -12, -12, 0, 2, -24, 0, 38, 0, 26, 0, -4, 0, -4, 0],
    [0, 0, 0, -2, -28, 0, 0, 0, -2, 32, 0, 22, 8, 34, -4, 4, -4, 4, -4, 0],
    [-12, 12, 12, 0, -2, -12, 12, 12, 0, -2, 24, 0, 22, 0, 34, 0, 4, 0, 4, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]
  ]

def q1 : Matrix (Fin 20) (Fin 20) ℤ := fromRows [
    [50, 10, 75, 45, 0, 0, -15, 15, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [42, 42, 30, 30, 0, -4, 36, -24, 0, 8, 0, 0, -28, 0, 32, 0, -4, 0, -4, 0],
    [22, 62, 15, 45, 0, -4, -9, 21, 0, 8, -20, 0, -28, 0, 32, 0, -4, 0, -4, 0],
    [10, -10, 0, 0, 26, 0, 0, 0, 38, 0, -20, 2, 0, 2, 0, -4, 0, -4, 0, 0],
    [0, 0, 0, 0, 4, 26, 0, 0, -8, 38, 0, 28, 2, -32, 2, 4, -4, 4, -4, 0],
    [-2, 38, 45, 75, 0, 4, 39, 9, 0, -8, -20, 0, 28, 0, -32, 0, 4, 0, 4, 0],
    [30, 30, 60, 0, 0, 0, 30, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [50, 10, 15, 45, 0, 0, 15, 45, 0, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [-10, 10, 0, 0, 34, 0, 0, 0, 22, 0, 20, -2, 0, -2, 0, 4, 0, 4, 0, 0],
    [0, 0, 0, 0, -4, 34, 0, 0, 8, 22, 0, -28, -2, 32, -2, -4, 4, -4, 4, 0],
    [-48, -48, 0, 0, 0, -4, -24, -24, 0, 8, 0, 0, -28, 0, 32, 0, -4, 0, -4, 0],
    [0, 0, 0, 0, -30, 0, 0, 0, 30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, -30, 0, 0, 0, 30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 30, 0, 0, 0, -30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 30, 0, 0, 0, -30, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]
  ]

def a2 : Matrix (Fin 20) (Fin 20) ℤ := fromRows [
    [4, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    [0, 4, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [1, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    [0, 1, 0, 4, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [1, 0, 1, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 4, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 5, 0, 0, 1, 1, 0, 0],
    [-1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0],
    [0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 5, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 5, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 5, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 5]
  ]

def b2 : Matrix (Fin 20) (Fin 20) ℤ := fromRows [
    [4, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0],
    [0, 4, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0],
    [1, 0, 4, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0],
    [1, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0],
    [0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 1, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    [0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 4, 0, 0, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 1, 0, 0],
    [-1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0],
    [0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 1, 1],
    [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 4, 1, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 5, 1],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 5]
  ]

def p2 : Matrix (Fin 20) (Fin 20) ℤ := fromRows [
    [20, 0, 20, 0, -10, 0, 28, -20, 0, -20, 0, 10, 0, -32, -30, 0, -8, 4, 4, 4],
    [12, 20, -12, 20, -12, -10, 0, 12, -20, -12, -20, -12, 10, 0, -24, -30, 0, 0, 0, 0],
    [0, 0, 0, 0, 30, 0, -28, 0, 0, 0, 0, -30, 0, 32, -30, 0, 8, -4, -4, -4],
    [-12, 0, 12, 0, 12, 30, 0, -12, 0, 12, 0, 12, -30, 0, 24, -30, 0, 0, 0, 0],
    [25, 0, -5, 0, -5, 0, 0, 5, 0, 35, 0, -25, 0, 0, 15, 0, 0, 0, 0, 0],
    [0, 25, 0, -5, 0, -5, 0, 0, 5, 0, 35, 0, -25, 0, 0, 15, 0, 0, 0, 0],
    [5, 0, 5, 0, 5, 0, 0, 25, 0, -35, 0, 25, 0, 0, 15, 0, 0, 0, 0, 0],
    [0, 5, 0, 5, 0, 5, 0, 0, 25, 0, -35, 0, 25, 0, 0, 15, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 30, 0, 0, -30, 30, 0, 0],
    [-45, 0, 30, 0, -30, 0, 0, 15, 0, 30, 0, 30, 0, 0, 15, 0, 0, 0, 0, 0],
    [0, -45, 0, 30, 0, -30, 0, 0, 15, 0, 30, 0, 30, 0, 0, 15, 0, 0, 0, 0],
    [-25, 0, -40, 0, 20, 0, 0, -5, 0, 40, 0, 40, 0, 0, 15, 0, 0, 0, 0, 0],
    [0, -25, 0, -40, 0, 20, 0, 0, -5, 0, 40, 0, 40, 0, 0, 15, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 30, 0, 0, 30, -30, 0, 0],
    [10, 0, 10, 0, -20, 0, -56, -10, 0, -10, 0, 20, 0, 64, 0, 0, 16, -8, -8, -8],
    [-24, 10, 24, 10, 24, -20, 0, -24, -10, 24, -10, 24, 20, 0, 48, 0, 0, 0, 0, 0],
    [0, 12, 0, -12, 0, -12, 2, 0, 12, 0, -12, 0, -12, 2, 0, -24, 38, 26, -4, -4],
    [0, -12, 0, 12, 0, 12, -2, 0, -12, 0, 12, 0, 12, -2, 0, 24, 22, 34, 4, 4],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]
  ]

def q2 : Matrix (Fin 20) (Fin 20) ℤ := fromRows [
    [50, 0, 10, 0, 75, 0, 45, 0, 0, -15, 0, 15, 0, 0, 20, 0, 0, 0, 0, 0],
    [0, 50, 0, 10, 0, 75, 0, 45, 0, 0, -15, 0, 15, 0, 0, 20, 0, 0, 0, 0],
    [42, -10, 42, 10, 30, 0, 30, 0, 0, 36, 0, -24, 0, 0, 0, 20, 0, 0, 0, 0],
    [0, 42, 0, 42, 0, 30, 0, 30, -4, 0, 36, 0, -24, 8, 0, 0, -28, 32, -4, -4],
    [22, -10, 62, 10, 15, 0, 45, 0, 0, -9, 0, 21, 0, 0, -20, 20, 0, 0, 0, 0],
    [0, 22, 0, 62, 0, 15, 0, 45, -4, 0, -9, 0, 21, 8, 0, -20, -28, 32, -4, -4],
    [10, 0, -10, 0, 0, 0, 0, 0, 26, 0, 0, 0, 0, 38, -20, 0, 2, 2, -4, -4],
    [-2, 10, 38, -10, 45, 0, 75, 0, 0, 39, 0, 9, 0, 0, -20, -20, 0, 0, 0, 0],
    [0, -2, 0, 38, 0, 45, 0, 75, 4, 0, 39, 0, 9, -8, 0, -20, 28, -32, 4, 4],
    [30, 0, 30, 0, 60, 0, 0, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0],
    [0, 30, 0, 30, 0, 60, 0, 0, 0, 0, 30, 0, 30, 0, 0, 0, 0, 0, 0, 0],
    [50, 0, 10, 0, 15, 0, 45, 0, 0, 15, 0, 45, 0, 0, 20, 0, 0, 0, 0, 0],
    [0, 50, 0, 10, 0, 15, 0, 45, 0, 0, 15, 0, 45, 0, 0, 20, 0, 0, 0, 0],
    [-10, 0, 10, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 22, 20, 0, -2, -2, 4, 4],
    [-48, -10, -48, 10, 0, 0, 0, 0, 0, -24, 0, -24, 0, 0, 0, 20, 0, 0, 0, 0],
    [0, -48, 0, -48, 0, 0, 0, 0, -4, 0, -24, 0, -24, 8, 0, 0, -28, 32, -4, -4],
    [0, 0, 0, 0, 0, 0, 0, 0, -30, 0, 0, 0, 0, 30, 0, 0, 30, 30, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, -30, 0, 0, 30, 30, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 60]
  ]

def a3 : Matrix (Fin 7) (Fin 7) ℤ := fromRows [
    [4, 1, 1, 1, 0, 0, -1],
    [1, 4, 1, 1, 0, 0, 1],
    [1, 1, 4, 1, 1, 0, 0],
    [1, 1, 1, 4, 0, 1, 0],
    [0, 0, 1, 0, 4, 1, 0],
    [0, 0, 0, 1, 1, 4, 0],
    [-1, 1, 0, 0, 0, 0, 4]
  ]

def b3 : Matrix (Fin 7) (Fin 7) ℤ := fromRows [
    [4, 1, 1, 1, 0, 0, -1],
    [1, 4, 1, 0, 1, 0, 0],
    [1, 1, 4, 0, 0, 1, 0],
    [1, 0, 0, 4, 1, 1, -1],
    [0, 1, 0, 1, 4, 1, 0],
    [0, 0, 1, 1, 1, 4, 0],
    [-1, 0, 0, -1, 0, 0, 4]
  ]

def p3 : Matrix (Fin 7) (Fin 7) ℤ := fromRows [
    [32, 8, -22, -8, -32, -2, -54],
    [-12, 12, 42, -12, 12, -18, -6],
    [25, -5, -5, 5, 35, -25, 15],
    [5, 5, 5, 25, -35, 25, 15],
    [-45, 30, -30, 15, 30, 30, 15],
    [-25, -40, 20, -5, 40, 40, 15],
    [-14, 34, 4, -34, 14, 44, 48]
  ]

def q3 : Matrix (Fin 7) (Fin 7) ℤ := fromRows [
    [50, 10, 75, 45, -15, 15, 20],
    [32, 52, 30, 30, 36, -24, 20],
    [12, 72, 15, 45, -9, 21, 0],
    [8, 28, 45, 75, 39, 9, -40],
    [30, 30, 60, 0, 30, 30, 0],
    [50, 10, 15, 45, 15, 45, 20],
    [-58, -38, 0, 0, -24, -24, 20]
  ]

-- Abstract the matrices before constructing the decidable entrywise test.
-- This keeps instance search from unfolding the simplicial boundary.
def matrixEntryDecidable {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ) :
    Decidable (∀ i j, M i j = N i j) := by
  let : ∀ i j, Decidable (M i j = N i j) := fun i j => Int.decEq (M i j) (N i j)
  infer_instance

lemma eq_of_matrixCheck {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℤ)
    (h : @decide _ (matrixEntryDecidable M N) = true) : M = N :=
  Matrix.ext (@of_decide_eq_true _ (matrixEntryDecidable M N) h)

set_option maxHeartbeats 1500000 in
lemma finiteLapA0 : finiteLap false 0 = a0 := by
  apply eq_of_matrixCheck (n := 8)
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma finiteLapB0 : finiteLap true 0 = b0 := by
  apply eq_of_matrixCheck (n := 8)
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma intertwine0 : a0 * p0 = p0 * b0 := by
  apply Matrix.ext
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma inverse0 : p0 * q0 = (4 : ℤ) • 1 := by
  apply Matrix.ext
  decide +kernel

lemma spectra0 : (laplacian (complex false) 0).charpoly =
    (laplacian (complex true) 0).charpoly := by
  rw [lap_charpoly false 0 (by omega), lap_charpoly true 0 (by omega),
    finiteLapA0, finiteLapB0]
  exact charpoly_of_scaled_inverse _ _ _ _ _ (by norm_num) inverse0 intertwine0

set_option maxHeartbeats 1500000 in
lemma finiteLapA1 : finiteLap false 1 = a1 := by
  apply eq_of_matrixCheck (n := 20)
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma finiteLapB1 : finiteLap true 1 = b1 := by
  apply eq_of_matrixCheck (n := 20)
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma intertwine1 : a1 * p1 = p1 * b1 := by
  apply Matrix.ext
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma inverse1 : p1 * q1 = (3600 : ℤ) • 1 := by
  apply Matrix.ext
  decide +kernel

lemma spectra1 : (laplacian (complex false) 1).charpoly =
    (laplacian (complex true) 1).charpoly := by
  rw [lap_charpoly false 1 (by omega), lap_charpoly true 1 (by omega),
    finiteLapA1, finiteLapB1]
  exact charpoly_of_scaled_inverse _ _ _ _ _ (by norm_num) inverse1 intertwine1

set_option maxHeartbeats 1500000 in
lemma finiteLapA2 : finiteLap false 2 = a2 := by
  apply eq_of_matrixCheck (n := 20)
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma finiteLapB2 : finiteLap true 2 = b2 := by
  apply eq_of_matrixCheck (n := 20)
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma intertwine2 : a2 * p2 = p2 * b2 := by
  apply Matrix.ext
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma inverse2 : p2 * q2 = (3600 : ℤ) • 1 := by
  apply Matrix.ext
  decide +kernel

lemma spectra2 : (laplacian (complex false) 2).charpoly =
    (laplacian (complex true) 2).charpoly := by
  rw [lap_charpoly false 2 (by omega), lap_charpoly true 2 (by omega),
    finiteLapA2, finiteLapB2]
  exact charpoly_of_scaled_inverse _ _ _ _ _ (by norm_num) inverse2 intertwine2

set_option maxHeartbeats 1500000 in
lemma finiteLapA3 : finiteLap false 3 = a3 := by
  apply eq_of_matrixCheck (n := 7)
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma finiteLapB3 : finiteLap true 3 = b3 := by
  apply eq_of_matrixCheck (n := 7)
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma intertwine3 : a3 * p3 = p3 * b3 := by
  apply Matrix.ext
  decide +kernel

set_option maxHeartbeats 1500000 in
lemma inverse3 : p3 * q3 = (3600 : ℤ) • 1 := by
  apply Matrix.ext
  decide +kernel

lemma spectra3 : (laplacian (complex false) 3).charpoly =
    (laplacian (complex true) 3).charpoly := by
  rw [lap_charpoly false 3 (by omega), lap_charpoly true 3 (by omega),
    finiteLapA3, finiteLapB3]
  exact charpoly_of_scaled_inverse _ _ _ _ _ (by norm_num) inverse3 intertwine3

lemma spectra (k : ℕ) : (laplacian (complex false) k).charpoly =
    (laplacian (complex true) k).charpoly := by
  by_cases hk : k ≤ 3
  · interval_cases k
    · exact spectra0
    · exact spectra1
    · exact spectra2
    · exact spectra3
  · rw [lap_charpoly_empty false k (by omega), lap_charpoly_empty true k (by omega)]

end Hodge498158

theorem OMA.solution : type_of% @OMA.S_mo_498158.main := by
  exact ⟨⟨Hodge498158.pure false, Hodge498158.connected false, Hodge498158.simplyConnected false⟩,
    ⟨Hodge498158.pure true, Hodge498158.connected true, Hodge498158.simplyConnected true⟩,
    Hodge498158.not_iso, Hodge498158.spectra⟩
