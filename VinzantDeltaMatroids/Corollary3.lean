module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import VinzantDeltaMatroids.Theorem1AndCor2

/-!
# Corollary 3 (Conjecture 7.3 of Cheung–Chin–Liu–Vinzant)

Let `V` be a `(2n + 1)`-dimensional nondegenerate Hermitian space over `(K, ν, σ)` of Witt index
`n`, equipped with a Witt basis `{e_1, ..., e_n, f_1, ..., f_n, g}` where
`b((x, y, z), (x', y', z')) = x* y' + y* x' + α σ(z) z'` (`α ≠ 0`, `σ α = α`).
For any `n`-dimensional maximal isotropic subspace `L ≤ V` and any basis `B` of `L`, the
valuations of the transversal minors obtained by choosing one coordinate in each hyperbolic pair
`{e_i, f_i}` form a valuated Δ-matroid on `Fin n`.

This settles Conjecture 7.3 of Cheung, Chin, Liu, and Vinzant (*Algebraic Combinatorics* 9(5),
2026, `doi:10.5802/alco.512`) under both subset-indexing conventions (`{e_i : i ∈ S} ∪ {f_i : i ∉ S}`
as in Theorem 7.2 / Conjecture 7.3 of the published article, and `{f_i : i ∈ S} ∪ {e_i : i ∉ S}`
as in the proof of Corollary 3 in `PAPER.md`).
-/

@[expose] public section

namespace VinzantDeltaMatroids

open Matrix Finset

section WittSpace

variable {K : Type*} [Field K] {n : ℕ}

/-- Coordinate index type for a `(2n + 1)`-dimensional Hermitian space in a Witt basis:
`Sum.inl i` = `e_i`, `Sum.inr (Sum.inl i)` = `f_i`, `Sum.inr (Sum.inr ())` = `g`. -/
abbrev WittCoord (n : ℕ) := Fin n ⊕ Fin n ⊕ Unit

/-- Hyperbolic coordinate `e_i` (`x_i`). -/
abbrev xCoord (i : Fin n) : WittCoord n := Sum.inl i

/-- Hyperbolic coordinate `f_i` (`y_i`). -/
abbrev yCoord (i : Fin n) : WittCoord n := Sum.inr (Sum.inl i)

/-- Anisotropic coordinate `g` (`z`). -/
abbrev zCoord {n : ℕ} : WittCoord n := Sum.inr (Sum.inr ())

lemma finrank_wittSpace : Module.finrank K (WittCoord n → K) = 2 * n + 1 := by
  rw [Module.finrank_fintype_fun_eq_card]
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  omega

/-- The nondegenerate Hermitian form in a Witt basis:
`b((x, y, z), (x', y', z')) = ∑_i (σ(x_i) y'_i + σ(y_i) x'_i) + α σ(z) z'`. -/
def wittHermitianForm (σ : K ≃+* K) (α : K) (v w : WittCoord n → K) : K :=
  (∑ i : Fin n, (σ (v (xCoord i)) * w (yCoord i) + σ (v (yCoord i)) * w (xCoord i))) +
    α * σ (v zCoord) * w zCoord

lemma wittHermitianForm_hermitian (σ : K ≃+* K) (hσ : Function.Involutive σ)
    (α : K) (hαfix : σ α = α) (v w : WittCoord n → K) :
    wittHermitianForm σ α w v = σ (wittHermitianForm σ α v w) := by
  simp only [wittHermitianForm, map_add, map_sum, map_mul, hαfix]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [hσ, hσ]
    ring
  · rw [hσ]
    ring

lemma wittHermitianForm_nondegenerate (σ : K ≃+* K) (α : K) (hα : α ≠ 0)
    (v : WittCoord n → K) (h : ∀ w : WittCoord n → K, wittHermitianForm σ α v w = 0) :
    v = 0 := by
  ext c
  rcases c with i | (i | u)
  · have h1 := h (Pi.single (yCoord i) 1)
    simp only [wittHermitianForm, Pi.single_apply] at h1
    have hsum :
        (∑ j : Fin n,
          (σ (v (xCoord j)) * (if yCoord j = yCoord i then (1 : K) else 0) +
           σ (v (yCoord j)) * (if xCoord j = yCoord i then (1 : K) else 0))) =
          σ (v (xCoord i)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum] at h1
    have hz : (if zCoord = yCoord i then (1 : K) else 0) = 0 := by simp [zCoord, yCoord]
    rw [hz, mul_zero, add_zero] at h1
    exact (map_eq_zero σ).mp h1
  · have h1 := h (Pi.single (xCoord i) 1)
    simp only [wittHermitianForm, Pi.single_apply] at h1
    have hsum :
        (∑ j : Fin n,
          (σ (v (xCoord j)) * (if yCoord j = xCoord i then (1 : K) else 0) +
           σ (v (yCoord j)) * (if xCoord j = xCoord i then (1 : K) else 0))) =
          σ (v (yCoord i)) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    rw [hsum] at h1
    have hz : (if zCoord = xCoord i then (1 : K) else 0) = 0 := by simp [zCoord, xCoord]
    rw [hz, mul_zero, add_zero] at h1
    exact (map_eq_zero σ).mp h1
  · cases u
    have h1 := h (Pi.single zCoord 1)
    simp only [wittHermitianForm, Pi.single_apply] at h1
    have hsum :
        (∑ j : Fin n,
          (σ (v (xCoord j)) * (if yCoord j = zCoord then (1 : K) else 0) +
           σ (v (yCoord j)) * (if xCoord j = zCoord then (1 : K) else 0))) = 0 := by
      refine Finset.sum_eq_zero fun j _ => by simp [xCoord, yCoord, zCoord]
    rw [hsum, zero_add] at h1
    simp only [↓reduceIte, mul_one] at h1
    rcases mul_eq_zero.mp h1 with hα0 | hσ0
    · exact (hα hα0).elim
    · exact (map_eq_zero σ).mp hσ0

/-- A subspace `L ≤ K^{2n+1}` is isotropic for `wittHermitianForm σ α`. -/
def IsWittIsotropic (σ : K ≃+* K) (α : K) (L : Submodule K (WittCoord n → K)) : Prop :=
  ∀ v ∈ L, ∀ w ∈ L, wittHermitianForm σ α v w = 0

/-- Transversal matrix selecting `f_i` (`y_i`) for `i ∈ S` and `e_i` (`x_i`) for `i ∉ S`. -/
noncomputable def transversalMatrixFE {L : Submodule K (WittCoord n → K)}
    (B : Module.Basis (Fin n) K L) (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r i => (B r : WittCoord n → K) (if i ∈ S then yCoord i else xCoord i)

/-- Transversal matrix selecting `e_i` (`x_i`) for `i ∈ S` and `f_i` (`y_i`) for `i ∉ S`,
matching the convention `p_S(L) = ν(det M[{e_i : i ∈ S} ∪ {f_i : i ∉ S}])` of
Cheung–Chin–Liu–Vinzant Theorem 7.2 / Conjecture 7.3. -/
noncomputable def transversalMatrixEF {L : Submodule K (WittCoord n → K)}
    (B : Module.Basis (Fin n) K L) (S : Finset (Fin n)) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r i => (B r : WittCoord n → K) (if i ∈ S then xCoord i else yCoord i)

lemma transversalMatrixEF_eq_compl {L : Submodule K (WittCoord n → K)}
    (B : Module.Basis (Fin n) K L) (S : Finset (Fin n)) :
    transversalMatrixEF B S = transversalMatrixFE B (Finset.univ \ S) := by
  ext r i
  by_cases hi : i ∈ S <;> simp [transversalMatrixEF, transversalMatrixFE, hi]

/-- Swap the hyperbolic pair coordinates `(e_i, f_i)` for `i ∈ C`. -/
def swapCoord (C : Finset (Fin n)) : WittCoord n → WittCoord n
  | Sum.inl i => if i ∈ C then yCoord i else xCoord i
  | Sum.inr (Sum.inl i) => if i ∈ C then xCoord i else yCoord i
  | Sum.inr (Sum.inr u) => Sum.inr (Sum.inr u)

lemma swapCoord_involutive (C : Finset (Fin n)) : Function.Involutive (swapCoord C) := by
  intro c
  rcases c with i | (i | u)
  · by_cases hi : i ∈ C <;> simp [swapCoord, hi]
  · by_cases hi : i ∈ C <;> simp [swapCoord, hi]
  · rfl

/-- Bijection on coordinates swapping `(e_i, f_i)` for `i ∈ C`. -/
def swapCoordEquiv (C : Finset (Fin n)) : WittCoord n ≃ WittCoord n where
  toFun := swapCoord C
  invFun := swapCoord C
  left_inv := swapCoord_involutive C
  right_inv := swapCoord_involutive C

/-- Coordinate-swap linear automorphism of `WittCoord n → K`. -/
def swapVecEquiv (K : Type*) [Field K] (C : Finset (Fin n)) :
    (WittCoord n → K) ≃ₗ[K] (WittCoord n → K) :=
  LinearEquiv.funCongrLeft K K (swapCoordEquiv C)

@[simp]
lemma swapVecEquiv_apply (C : Finset (Fin n)) (v : WittCoord n → K) (c : WittCoord n) :
    swapVecEquiv K C v c = v (swapCoord C c) :=
  rfl

lemma wittHermitianForm_swapVecEquiv (σ : K ≃+* K) (α : K) (C : Finset (Fin n))
    (v w : WittCoord n → K) :
    wittHermitianForm σ α (swapVecEquiv K C v) (swapVecEquiv K C w) =
      wittHermitianForm σ α v w := by
  simp only [wittHermitianForm, swapVecEquiv_apply, swapCoord]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]
    ring
  · simp [hi]

/-- Coordinate functional `x_i` (when `b = false`) or `y_i` (when `b = true`) restricted to `L`. -/
def coordDual (L : Submodule K (WittCoord n → K)) (b : Bool) (i : Fin n) : Module.Dual K L where
  toFun v := (v : WittCoord n → K) (if b then yCoord i else xCoord i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma exists_transversal_x_is_injective (σ : K ≃+* K) (α : K) (hα : α ≠ 0)
    (L : Submodule K (WittCoord n → K)) (hiso : IsWittIsotropic σ α L)
    (hdim : Module.finrank K L = n) :
    ∃ C : Finset (Fin n),
      Function.Injective (fun v : L => fun i : Fin n =>
        (swapVecEquiv K C v.1) (xCoord i)) := by
  classical
  let Good : Finset (Fin n) × (Fin n → Bool) → Prop :=
    fun p => LinearIndependent K (fun i : p.1 => coordDual L (p.2 i.1) i.1)
  let Sgood : Finset (Finset (Fin n) × (Fin n → Bool)) := Finset.univ.filter Good
  have hSgood_ne : Sgood.Nonempty := by
    refine ⟨(∅, fun _ => false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact linearIndependent_empty_type
  rcases Finset.exists_max_image Sgood (fun p => p.1.card) hSgood_ne with
    ⟨⟨I, choice⟩, hmem, hmax⟩
  have hInd : LinearIndependent K (fun i : I => coordDual L (choice i.1) i.1) :=
    (Finset.mem_filter.mp hmem).2
  -- Define the linear map `φ : L →ₗ[K] (I → K)` evaluating the chosen functionals.
  let φ : L →ₗ[K] (I → K) :=
    { toFun := fun v i => coordDual L (choice i.1) i.1 v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Show `φ` is injective (its kernel is `0`).
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hφv : ∀ i : I, coordDual L (choice i.1) i.1 v = 0 := fun i => congrFun hv i
    -- Step A: For every `j ∉ I`, both `x_j(v) = 0` and `y_j(v) = 0` by maximality of `I.card`.
    have hout : ∀ j : Fin n, j ∉ I → ∀ b : Bool, coordDual L b j v = 0 := by
      intro j hj b
      by_contra hne
      let I' : Finset (Fin n) := insert j I
      let choice' : Fin n → Bool := Function.update choice j b
      have hInd' : LinearIndependent K (fun k : I' => coordDual L (choice' k.1) k.1) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hcj : c ⟨j, Finset.mem_insert_self j I⟩ = 0 := by
          have heval : (∑ k : I', c k • coordDual L (choice' k.1) k.1) v = 0 := by
            rw [hc]; rfl
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at heval
          rw [Finset.sum_eq_single ⟨j, Finset.mem_insert_self j I⟩] at heval
          · simp only [choice', Function.update_self] at heval
            exact (mul_eq_zero.mp heval).resolve_right hne
          · intro k _ hkj
            have hk1 : k.1 ≠ j := fun h => hkj (Subtype.ext h)
            have hkI : k.1 ∈ I := (Finset.mem_insert.mp k.2).resolve_left hk1
            have hch : choice' k.1 = choice k.1 := Function.update_of_ne hk1 b choice
            rw [hch, hφv ⟨k.1, hkI⟩, mul_zero]
          · intro hnot
            exact (hnot (Finset.mem_univ _)).elim
        have hc_rest :
            ∑ k : I, c ⟨k.1, Finset.mem_insert_of_mem k.2⟩ • coordDual L (choice k.1) k.1 = 0 := by
          rw [← hc]
          have hsub :
              ∑ k : I', c k • coordDual L (choice' k.1) k.1 =
                c ⟨j, Finset.mem_insert_self j I⟩ •
                    coordDual L (choice' j) j +
                  ∑ k ∈ Finset.univ.erase (⟨j, Finset.mem_insert_self j I⟩ : I'),
                    c k • coordDual L (choice' k.1) k.1 :=
            (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ _)).symm
          rw [hsub, hcj, zero_smul, zero_add]
          refine Finset.sum_bij
            (fun (k : I) _ => (⟨k.1, Finset.mem_insert_of_mem k.2⟩ : I'))
            (fun k _ => ?_) (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : I' → Fin n) h))
            (fun k hk => ?_) (fun k _ => ?_)
          · rw [Finset.mem_erase]
            have hk1 : k.1 ≠ j := fun h => hj (h ▸ k.2)
            exact ⟨fun h => hk1 (congrArg (Subtype.val : I' → Fin n) h), Finset.mem_univ _⟩
          · rw [Finset.mem_erase] at hk
            have hk1 : k.1 ≠ j := fun h => hk.1 (Subtype.ext h)
            have hkI : k.1 ∈ I := (Finset.mem_insert.mp k.2).resolve_left hk1
            exact ⟨⟨k.1, hkI⟩, Finset.mem_univ _, rfl⟩
          · have hk1 : k.1 ≠ j := fun h => hj (h ▸ k.2)
            dsimp only [choice']
            rw [Function.update_of_ne hk1 b choice]
        have hzeroI := Fintype.linearIndependent_iff.mp hInd _ hc_rest
        intro k
        by_cases hk1 : k.1 = j
        · have : k = ⟨j, Finset.mem_insert_self j I⟩ := Subtype.ext hk1
          rwa [this]
        · have hkI : k.1 ∈ I := (Finset.mem_insert.mp k.2).resolve_left hk1
          exact hzeroI ⟨k.1, hkI⟩
      have hmem' : (I', choice') ∈ Sgood := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hInd'⟩
      have hcard_le : I'.card ≤ I.card := hmax (I', choice') hmem'
      rw [Finset.card_insert_of_notMem hj] at hcard_le
      omega
    -- Step B: Isotropy `b(v, v) = 0` gives `z(v) = 0`.
    have hvz : v.1 zCoord = 0 := by
      have hvv : wittHermitianForm σ α v.1 v.1 = 0 := hiso v.1 v.2 v.1 v.2
      have hsum0 :
          (∑ i : Fin n, (σ (v.1 (xCoord i)) * v.1 (yCoord i) +
            σ (v.1 (yCoord i)) * v.1 (xCoord i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i ∈ I
        · cases hci : choice i with
          | false =>
            have hx0 : v.1 (xCoord i) = 0 := by
              have h1 := hφv ⟨i, hi⟩
              simpa [coordDual, hci] using h1
            simp [hx0]
          | true =>
            have hy0 : v.1 (yCoord i) = 0 := by
              have h1 := hφv ⟨i, hi⟩
              simpa [coordDual, hci] using h1
            simp [hy0]
        · have hx0 : v.1 (xCoord i) = 0 := by
            simpa [coordDual] using hout i hi false
          simp [hx0]
      dsimp only [wittHermitianForm] at hvv
      rw [hsum0, zero_add] at hvv
      have hmul0 : σ (v.1 zCoord) * v.1 zCoord = 0 := by
        have h1 : α * (σ (v.1 zCoord) * v.1 zCoord) = 0 := by
          simpa [mul_assoc] using hvv
        exact (mul_eq_zero.mp h1).resolve_left hα
      rcases mul_eq_zero.mp hmul0 with hσ0 | h0
      · exact (map_eq_zero σ).mp hσ0
      · exact h0
    -- Step C: Orthogonality `b(v, w) = 0` for all `w ∈ L` forces the remaining coordinates on `I`
    -- to vanish by linear independence of `{coordDual L (choice i) i : i ∈ I}`.
    have hother : ∀ i : I, coordDual L (!choice i.1) i.1 v = 0 := by
      have hlincomb :
          ∑ i : I, σ (coordDual L (!choice i.1) i.1 v) • coordDual L (choice i.1) i.1 = 0 := by
        ext w
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
        have hvw : wittHermitianForm σ α v.1 w.1 = 0 := hiso v.1 v.2 w.1 w.2
        dsimp only [wittHermitianForm] at hvw
        rw [hvz, map_zero, mul_zero, zero_mul, add_zero] at hvw
        rw [← hvw]
        have hsplit :
            (∑ i : Fin n, (σ (v.1 (xCoord i)) * w.1 (yCoord i) +
                σ (v.1 (yCoord i)) * w.1 (xCoord i))) =
              ∑ i ∈ I, (σ (v.1 (xCoord i)) * w.1 (yCoord i) +
                σ (v.1 (yCoord i)) * w.1 (xCoord i)) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ I) fun i _ hi => ?_
          have hx0 : v.1 (xCoord i) = 0 := by simpa [coordDual] using hout i hi false
          have hy0 : v.1 (yCoord i) = 0 := by simpa [coordDual] using hout i hi true
          simp [hx0, hy0]
        rw [hsplit, ← Finset.sum_coe_sort I]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases hci : choice i.1 with
        | false =>
          have hx0 : v.1 (xCoord i.1) = 0 := by
            have h1 := hφv i
            simpa [coordDual, hci] using h1
          simp [coordDual, hx0]
        | true =>
          have hy0 : v.1 (yCoord i.1) = 0 := by
            have h1 := hφv i
            simpa [coordDual, hci] using h1
          simp [coordDual, hy0]
      have hcoeff0 := Fintype.linearIndependent_iff.mp hInd _ hlincomb
      intro i
      exact (map_eq_zero σ).mp (hcoeff0 i)
    -- Step D: Every coordinate of `v` is `0`, so `v = 0`.
    apply Subtype.ext
    ext c
    rcases c with i | (i | u)
    · by_cases hi : i ∈ I
      · cases hci : choice i with
        | false =>
          have h1 := hφv ⟨i, hi⟩
          simpa [coordDual, hci] using h1
        | true =>
          have h1 := hother ⟨i, hi⟩
          simpa [coordDual, hci] using h1
      · simpa [coordDual] using hout i hi false
    · by_cases hi : i ∈ I
      · cases hci : choice i with
        | false =>
          have h1 := hother ⟨i, hi⟩
          simpa [coordDual, hci] using h1
        | true =>
          have h1 := hφv ⟨i, hi⟩
          simpa [coordDual, hci] using h1
      · simpa [coordDual] using hout i hi true
    · cases u
      exact hvz
  -- From injectivity of `φ : L →ₗ[K] (I → K)`, `n = finrank L ≤ finrank (I → K) = I.card ≤ n`.
  have hcard_ge : n ≤ I.card := by
    have hle := LinearMap.finrank_le_finrank_of_injective hφ_inj
    rw [hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle
    exact hle
  have hcard_le : I.card ≤ n := by
    simpa using Finset.card_le_univ I
  have hIuniv : I = Finset.univ := Finset.eq_univ_of_card I (by rw [Fintype.card_fin]; omega)
  let C : Finset (Fin n) := Finset.univ.filter (fun i => choice i = true)
  refine ⟨C, ?_⟩
  intro v w hvw
  apply hφ_inj
  ext ⟨i, hi⟩
  have hvi := congrFun hvw i
  simp only [swapVecEquiv_apply, swapCoord, C, Finset.mem_filter, Finset.mem_univ, true_and] at hvi
  cases hci : choice i with
  | false => simpa [φ, coordDual, hci] using hvi
  | true => simpa [φ, coordDual, hci] using hvi

end WittSpace

section Corollary3

variable {K : Type*} [Field K] {n : ℕ}

/-- **Corollary 3 (FE convention):** In a `(2n + 1)`-dimensional nondegenerate Hermitian space
with Witt basis `{e_i, f_i, g}`, for any `n`-dimensional maximal isotropic subspace `L` and basis
`B` of `L`, `S ↦ ν(det transversalMatrixFE B S)` is a valuated Δ-matroid. -/
theorem corollary3_odd_hermitian_isotropic_FE
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (α : K) (hα : α ≠ 0)
    (L : Submodule K (WittCoord n → K))
    (hiso : IsWittIsotropic σ α L)
    (B : Module.Basis (Fin n) K L) :
    IsValuatedDeltaMatroid (fun S : Finset (Fin n) => ν (transversalMatrixFE B S).det) := by
  have hdim : Module.finrank K L = n := by
    rw [Module.finrank_eq_card_basis B, Fintype.card_fin]
  rcases exists_transversal_x_is_injective σ α hα L hiso hdim with ⟨C, hCinj⟩
  -- Swap hyperbolic pairs in `C` so that the `x`-projection on `L'` is an isomorphism.
  let e : (WittCoord n → K) ≃ₗ[K] (WittCoord n → K) := swapVecEquiv K C
  let L' : Submodule K (WittCoord n → K) := L.map e.toLinearMap
  let eL : L ≃ₗ[K] L' := e.submoduleMap L
  let B' : Module.Basis (Fin n) K L' := B.map eL
  have hiso' : IsWittIsotropic σ α L' := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    change wittHermitianForm σ α (swapVecEquiv K C v) (swapVecEquiv K C w) = 0
    rw [wittHermitianForm_swapVecEquiv]
    exact hiso v hv w hw
  have htrans_swap : ∀ S : Finset (Fin n),
      transversalMatrixFE B S = transversalMatrixFE B' (symmDiff S C) := by
    intro S
    ext r i
    change (B r : WittCoord n → K) (if i ∈ S then yCoord i else xCoord i) =
      (B r : WittCoord n → K) (swapCoord C (if i ∈ symmDiff S C then yCoord i else xCoord i))
    by_cases hiS : i ∈ S <;> by_cases hiC : i ∈ C <;>
      simp [Finset.mem_symmDiff, swapCoord, hiS, hiC]
  -- Reduce to showing `S ↦ ν (transversalMatrixFE B' S).det` is a valuated Δ-matroid.
  have hgoal' :
      IsValuatedDeltaMatroid (fun S : Finset (Fin n) => ν (transversalMatrixFE B' S).det) := by
    let projX : L' →ₗ[K] (Fin n → K) :=
      { toFun := fun v i => (v : WittCoord n → K) (xCoord i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hprojX_inj : Function.Injective projX := by
      intro v w hvw
      have hv_eq : v = eL (eL.symm v) := (eL.apply_symm_apply v).symm
      have hw_eq : w = eL (eL.symm w) := (eL.apply_symm_apply w).symm
      have hve : swapVecEquiv K C (eL.symm v).1 = v.1 :=
        congrArg Subtype.val (eL.apply_symm_apply v)
      have hwe : swapVecEquiv K C (eL.symm w).1 = w.1 :=
        congrArg Subtype.val (eL.apply_symm_apply w)
      have h1 : eL.symm v = eL.symm w := hCinj (by
        ext i
        dsimp only
        rw [hve, hwe]
        exact congrFun hvw i)
      rw [hv_eq, hw_eq, h1]
    have hdimL' : Module.finrank K L' = Module.finrank K (Fin n → K) := by
      rw [Module.finrank_eq_card_basis B', Module.finrank_fintype_fun_eq_card]
    have hprojX_bij : Function.Bijective projX :=
      ⟨hprojX_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdimL' |>.mp hprojX_inj⟩
    let ψ : L' ≃ₗ[K] (Fin n → K) := LinearEquiv.ofBijective projX hprojX_bij
    -- Define `A` and `u` from `ψ⁻¹` so `L'` is the graph `y = A x`, `z = u · x`.
    let wvec : Fin n → L' := fun j => ψ.symm (Pi.single j 1)
    let A : Matrix (Fin n) (Fin n) K := Matrix.of fun i j => (wvec j : WittCoord n → K) (yCoord i)
    let u : Fin n → K := fun j => (wvec j : WittCoord n → K) zCoord
    have hwvec_x : ∀ j i : Fin n, (wvec j : WittCoord n → K) (xCoord i) = if i = j then 1 else 0 := by
      intro j i
      have h : (ψ (wvec j)) i = (Pi.single j (1 : K) : Fin n → K) i :=
        congrFun (ψ.apply_symm_apply (Pi.single j 1)) i
      change (wvec j : WittCoord n → K) (xCoord i) = _ at h
      simpa [Pi.single_apply] using h
    -- Show `rank(A + A*) ≤ 1` from `A + A* = -α u* u`.
    have hArank : (A + conjTransposeσ σ A).rank ≤ 1 := by
      have hdefect : A + conjTransposeσ σ A = Matrix.vecMulVec (fun i => -α * σ (u i)) u := by
        ext i j
        have hij : wittHermitianForm σ α (wvec i).1 (wvec j).1 = 0 :=
          hiso' (wvec i).1 (wvec i).2 (wvec j).1 (wvec j).2
        dsimp only [wittHermitianForm] at hij
        have hsum1 :
            (∑ k : Fin n, (σ ((wvec i).1 (xCoord k)) * (wvec j).1 (yCoord k) +
              σ ((wvec i).1 (yCoord k)) * (wvec j).1 (xCoord k))) =
              A i j + σ (A j i) := by
          rw [Finset.sum_add_distrib]
          have hs1 : (∑ k : Fin n, σ ((wvec i).1 (xCoord k)) * (wvec j).1 (yCoord k)) = A i j := by
            rw [Finset.sum_eq_single i]
            · simp [hwvec_x, A]
            · intro k _ hki
              simp [hwvec_x, hki]
            · intro hi
              exact (hi (Finset.mem_univ i)).elim
          have hs2 : (∑ k : Fin n, σ ((wvec i).1 (yCoord k)) * (wvec j).1 (xCoord k)) = σ (A j i) := by
            rw [Finset.sum_eq_single j]
            · simp [hwvec_x, A]
            · intro k _ hkj
              simp [hwvec_x, hkj]
            · intro hj
              exact (hj (Finset.mem_univ j)).elim
          rw [hs1, hs2]
        rw [hsum1] at hij
        have heq : A i j + σ (A j i) = -(α * σ (u i) * u j) :=
          eq_neg_of_add_eq_zero_left hij
        simp only [Matrix.add_apply, conjTransposeσ_apply, Matrix.vecMulVec_apply]
        rw [heq]
        ring
      rw [hdefect]
      exact Matrix.rank_vecMulVec_le (fun i => -α * σ (u i)) u
    -- Express every vector in `L'` in terms of its `x`-coordinates.
    have hy_eq : ∀ v : L', ∀ i : Fin n,
        (v : WittCoord n → K) (yCoord i) = ∑ j : Fin n, A i j * (v : WittCoord n → K) (xCoord j) := by
      intro v i
      have hv_decomp : v = ∑ j : Fin n, (v : WittCoord n → K) (xCoord j) • wvec j := by
        apply ψ.injective
        rw [map_sum]
        ext k
        simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, wvec,
          LinearEquiv.apply_symm_apply, Pi.single_apply]
        rw [Finset.sum_eq_single k]
        · simp [ψ, projX]
        · intro j _ hjk
          simp [Ne.symm hjk]
        · intro hk
          exact (hk (Finset.mem_univ k)).elim
      have hcoord : (v : WittCoord n → K) (yCoord i) =
          (∑ j : Fin n, (v : WittCoord n → K) (xCoord j) • wvec j : L').1 (yCoord i) := by
        rw [← hv_decomp]
      rw [hcoord]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, A, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    -- Change-of-basis matrix `P r j = (B' r)(x_j)` is invertible and gives `det(transversal) = det P * A_S`.
    let P : Matrix (Fin n) (Fin n) K := Matrix.of fun r j => (B' r : WittCoord n → K) (xCoord j)
    have hPdet_ne : P.det ≠ 0 := by
      have hB'ind : LinearIndependent K (fun r : Fin n => P r) :=
        B'.linearIndependent.map' ψ.toLinearMap (LinearEquiv.ker ψ)
      have hPT_inj : Function.Injective (Matrix.mulVecLin Pᵀ) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro c hc
        have hcomb : ∑ r : Fin n, c r • P r = 0 := by
          ext j
          have hj := congrFun hc j
          rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hj
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply, mul_comm]
            using hj
        have hc0 := Fintype.linearIndependent_iff.mp hB'ind c hcomb
        ext r
        exact hc0 r
      have hPT_bij : Function.Bijective (Matrix.mulVecLin Pᵀ) :=
        ⟨hPT_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl |>.mp hPT_inj⟩
      let ePT : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
        LinearEquiv.ofBijective (Matrix.mulVecLin Pᵀ) hPT_bij
      let Q : Matrix (Fin n) (Fin n) K := LinearMap.toMatrix' ePT.symm.toLinearMap
      have hPTQ : Pᵀ * Q = 1 := by
        apply LinearMap.toMatrix'.symm.injective
        change Matrix.toLin' (Pᵀ * Q) = Matrix.toLin' 1
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        ext v j
        have hQ : Matrix.toLin' Q = ePT.symm.toLinearMap :=
          LinearMap.toMatrix'.symm_apply_apply ePT.symm.toLinearMap
        have hPT : Matrix.toLin' Pᵀ = ePT.toLinearMap := rfl
        simp only [LinearMap.comp_apply, LinearMap.id_apply, hQ, hPT,
          LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      have hdet1 : P.det * Q.det = 1 := by
        rw [← Matrix.det_transpose P, ← Matrix.det_mul, hPTQ, Matrix.det_one]
      intro hdet0
      rw [hdet0, zero_mul] at hdet1
      exact zero_ne_one hdet1
    have htrans_det : ∀ S : Finset (Fin n),
        (transversalMatrixFE B' S).det = P.det * principalMinor A S := by
      intro S
      have hmul_proj : ∀ (M : Matrix (Fin n) (Fin n) K) (r i : Fin n),
          (M * projMatrix (K := K) S) r i = if i ∈ S then M r i else 0 := by
        intro M r i
        simp [projMatrix, Matrix.mul_diagonal]
      have hmul_one_sub : ∀ (M : Matrix (Fin n) (Fin n) K) (r i : Fin n),
          (M * (1 - projMatrix (K := K) S)) r i = if i ∈ S then 0 else M r i := by
        intro M r i
        rw [mul_sub, Matrix.mul_one]
        simp only [Matrix.sub_apply, hmul_proj]
        by_cases hi : i ∈ S <;> simp [hi]
      have hmat : transversalMatrixFE B' S = P * (1 - projMatrix S + Aᵀ * projMatrix S) := by
        rw [mul_add, ← Matrix.mul_assoc]
        ext r i
        simp only [transversalMatrixFE, Matrix.of_apply, Matrix.add_apply, hmul_one_sub, hmul_proj]
        by_cases hiS : i ∈ S
        · simp only [hiS, ↓reduceIte, zero_add]
          rw [hy_eq (B' r) i, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [P, mul_comm]
        · simp [P, hiS]
      rw [hmat, Matrix.det_mul]
      congr 1
      have hPT_symm : (projMatrix (K := K) S)ᵀ = projMatrix S := by
        ext i j
        by_cases h : i = j
        · subst h; simp [projMatrix, Matrix.diagonal]
        · simp [projMatrix, Matrix.diagonal, h, eq_comm]
      have hT : (1 - projMatrix (K := K) S + Aᵀ * projMatrix (K := K) S)ᵀ =
          1 - projMatrix S + projMatrix S * A := by
        rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
          Matrix.transpose_mul, Matrix.transpose_transpose, hPT_symm]
      rw [← Matrix.det_transpose, hT]
      exact det_one_sub_proj_add_proj_mul A S
    -- Apply Theorem 1 to `A` and add the finite constant `ν(det P)`.
    have hThm1 : IsValuatedDeltaMatroid (principalMinorVal ν A) :=
      theorem1_rank_le_one_valuated_delta_matroid ν σ hσ hνσ A hArank
    have hνP_ne : ν P.det ≠ ⊤ := (ν.ne_top_iff).mpr hPdet_ne
    cases hc : ν P.det with
    | top => exact (hνP_ne hc).elim
    | coe c =>
      have hEq : (fun S : Finset (Fin n) => ν (transversalMatrixFE B' S).det) =
          (fun S : Finset (Fin n) => (c : WithTop ℝ) + principalMinorVal ν A S) := by
        funext S
        rw [htrans_det S, ν.map_mul, hc]
        rfl
      rw [hEq]
      exact isValuatedDeltaMatroid_add_const c hThm1
  -- Undo the coordinate swap `S ↦ S △ C`.
  have hEq0 : (fun S : Finset (Fin n) => ν (transversalMatrixFE B S).det) =
      (fun S : Finset (Fin n) => ν (transversalMatrixFE B' (symmDiff S C)).det) := by
    funext S
    rw [htrans_swap S]
  rw [hEq0]
  exact isValuatedDeltaMatroid_comp_symmDiff C hgoal'

/-- **Corollary 3 / Conjecture 7.3** (*Algebraic Combinatorics* 9(5), 2026, `doi:10.5802/alco.512`):
Let `V = K^{2n+1}` be a nondegenerate Hermitian space of dimension `2n + 1` and Witt index `n`
with Witt basis `{e_1, ..., e_n, f_1, ..., f_n, g}`. For any `n`-dimensional maximal isotropic
subspace `L` with basis `B`, the transversal minor valuations
`S ↦ ν(det M[{e_i : i ∈ S} ∪ {f_i : i ∉ S}])` form a valuated Δ-matroid on `Fin n`. -/
theorem corollary3_conj_7_3_odd_hermitian_isotropic
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (α : K) (hα : α ≠ 0)
    (L : Submodule K (WittCoord n → K))
    (hiso : IsWittIsotropic σ α L)
    (B : Module.Basis (Fin n) K L) :
    IsValuatedDeltaMatroid (fun S : Finset (Fin n) => ν (transversalMatrixEF B S).det) := by
  have hFE := corollary3_odd_hermitian_isotropic_FE ν σ hσ hνσ α hα L hiso B
  have hEq : (fun S : Finset (Fin n) => ν (transversalMatrixEF B S).det) =
      (fun S : Finset (Fin n) => ν (transversalMatrixFE B (Finset.univ \ S)).det) := by
    funext S
    rw [transversalMatrixEF_eq_compl]
  rw [hEq]
  exact isValuatedDeltaMatroid_compl hFE

/-- Column-ordering invariance of Corollary 3 / Conjecture 7.3: for any choice of column ordering
`π S : Equiv.Perm (Fin n)` of the selected transversal columns `{e_i : i ∈ S} ∪ {f_i : i ∉ S}`
(in particular ordering `{e_i : i ∈ S}` before `{f_i : i ∉ S}` as in the Witt-basis matrix),
the determinant valuations are unchanged and form a valuated Δ-matroid. -/
theorem corollary3_conj_7_3_any_col_order
    (ν : AddValuation K (WithTop ℝ)) (σ : K ≃+* K)
    (hσ : Function.Involutive σ) (hνσ : ∀ x : K, ν (σ x) = ν x)
    (α : K) (hα : α ≠ 0)
    (L : Submodule K (WittCoord n → K))
    (hiso : IsWittIsotropic σ α L)
    (B : Module.Basis (Fin n) K L)
    (π : Finset (Fin n) → Equiv.Perm (Fin n)) :
    IsValuatedDeltaMatroid
      (fun S : Finset (Fin n) => ν ((transversalMatrixEF B S).submatrix id (π S)).det) := by
  have hbase := corollary3_conj_7_3_odd_hermitian_isotropic ν σ hσ hνσ α hα L hiso B
  have hEq :
      (fun S : Finset (Fin n) => ν ((transversalMatrixEF B S).submatrix id (π S)).det) =
        (fun S : Finset (Fin n) => ν (transversalMatrixEF B S).det) := by
    funext S
    rw [Matrix.det_permute']
    rcases Int.units_eq_one_or (Equiv.Perm.sign (π S)) with hpos | hneg
    · simp [hpos]
    · simp [hneg]
  rwa [hEq]

end Corollary3

end VinzantDeltaMatroids
