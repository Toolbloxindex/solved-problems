module
public import PPTkUnbounded.Selection

/-! Combine the shared array with independent copies of the previous map and
append the control map. The simultaneous test, zero and error lemmas give
all fields of the next stage. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A Q I N : Type} [Fintype Q] [DecidableEq Q] [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] {k : ℕ} {δ ε : ℝ}

set_option maxHeartbeats 800000 in
lemma promote (T : MapR A A) (h : Good T) (nil : T^(k+1) = 0)
    (e : Vec A) (y : Q → I → Vec A) (er : RV e) (yr : ∀ q i, RV (y q i)) (cover : Covers N e y)
    (prec : ∀ r : Groups Q → Q, overhead r * ε ≤ δ)
    (K : M A) (kp : K.PosDef) (kr : RM K)
    (X : Q → M (A × I)) (xp : ∀ q, (X q).PosSemidef)
    (xr : ∀ q, RM (X q)) (xt : ∀ q, IPT (X q))
    (le : ∀ q, total (X q) ≤ K)
    (hit : ∀ q i, cost ((T^k) (proj (y q i))) (part (X q) i i) = 0)
    (pos : 0 < cost ((T^k) (proj e)) K)
    (err : ∀ q, cost ((T^k) (proj e)) K - cost ((T^k) (proj e)) (total (X q)) ≤
      ε * cost ((T^k) (proj e)) K) :
    Nonempty (Stage (k+1) N (Groups Q → Q) (Groups Q × I)
      (Wire Q A ⊕ Out Q I) δ) := by
  let C := joinM K X
  have hc : Shared K X C := join_shared kp kr X xp xr le
  let P := parallel (Groups Q) T
  let R := act (control C)
  have gp : Good P := h.parallel
  have gr : Good R := control_good hc kp xt
  have np : P^(k+1) = 0 := parallel_nil nil
  let E := tens (fun _ : Groups Q => e)
  let H := (T^k) (proj e)
  have hp : H.PosSemidef := h.pow_psd k (proj_psd _)
  have ep : (P ^ k) (proj E) = box (fun _ : Groups Q => H) := by
    unfold E P
    rw [proj_tens, parallel_pow]
  have sp := cp_pos gr.cp (gp.pow_psd k (proj_psd E))
  rw [ep] at sp
  have er' : RV E := fun _ => Rq.prod fun _ => er _
  have yr' (r : Groups Q → Q) (p : Groups Q × I) : RV (nextY e y r p) := by
    intro i
    unfold nextY tens
    refine Rq.prod fun j => ?_
    unfold replaceOne
    split
    · exact yr _ _ _
    · exact er _
  refine make_next P R gp gr np E (unitV none) nextX (nextY e y) (unitV_r _) nextX_r
    er' yr' cover.next ?_ ?_ ?_
  · rintro r ⟨g,i⟩
    let x := replaceOne g e (y (r g) i)
    let L (a : Groups Q) := (T^k) (proj (x a))
    have p (a) : (L a).PosSemidef := h.pow_psd k (proj_psd _)
    have z : cost (L g) (part (X (r g)) i i) = 0 := by
      simpa only [L, x, replaceOne, ↓reduceIte] using hit (r g) i
    change en (R ((parallel (Groups Q) T ^ k) (proj (tens x))))
      (coeff r g • unitV (dest g (r g) (some i))) = 0
    rw [proj_tens, parallel_pow, en_scale, cost_hit hc L p g (r g) i z,mul_zero]
  · rw [ep, cost_main hc hp]
    exact pow_pos pos _
  · intro r
    rw [ep]
    exact cost_bound hc hp sp pos err r (prec r)
