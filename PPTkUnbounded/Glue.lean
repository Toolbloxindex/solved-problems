module
public import PPTkUnbounded.Schur

/-! Glue all questions along a common base label. A single Gram matrix through
the inverse of K is positive. Independent positive remainders restore each
question exactly. Cross terms between different questions are unrestricted. -/

@[expose] public section
namespace PPT
open Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder
noncomputable section

variable {A I Q : Type} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
  [Fintype Q] [DecidableEq Q]

abbrev Labels (Q I : Type) := Option (Q × I)

def joinCol (K : M A) (X : Q → M (A × I)) : Matrix A (A × Labels Q I) ℝ :=
  Matrix.of fun a p => match p.2 with
    | none => K a p.1
    | some (q,i) => rows (X q) a (p.1,i)

def incl (q : Q) : A × I → A × Labels Q I := fun p => (p.1,some (q,p.2))

def joinM (K : M A) (X : Q → M (A × I)) :=
  (joinCol K X)ᵀ * K⁻¹ * joinCol K X + ∑ q, pad (incl q) (rest K (X q))

structure Shared (K : M A) (X : Q → M (A × I)) (C : M (A × Labels Q I)) : Prop where
  pos : C.PosSemidef
  rat : RM C
  base : ∀ a b, C (a,none) (b,none) = K a b
  mixed : ∀ a b q i, C (a,none) (b,some (q,i)) = ∑ j, X q (a,j) (b,i)
  same : ∀ a b q i j, C (a,some (q,i)) (b,some (q,j)) = X q (a,i) (b,j)

lemma join_shared {K : M A} (h : K.PosDef) (r : RM K) (X : Q → M (A × I))
    (p : ∀ q, (X q).PosSemidef) (w : ∀ q, RM (X q)) (l : ∀ q, total (X q) ≤ K) :
    Shared K X (joinM K X) := by
  let R := joinCol K X
  have inv := r.inverse h
  have sr (q : Q) : RM (rows (X q)) := by
    rintro a ⟨b,i⟩
    rw [rows_entry]
    exact Rq.sum fun j => w q _ _
  have rr : RM R := by
    rintro a ⟨b,_|⟨q,i⟩⟩
    · exact r _ _
    · exact sr _ _ _
  have e (a : A) (p : A × Labels Q I) :
      joinM K X (a,none) p = R a p := by
    have z (q : Q) : pad (incl q) (rest K (X q)) (a, none) p = 0 := by
      simp [pad_entry, incl]
    have y : (Kᵀ * K⁻¹ * R) a p = R a p := by
      rw [show Kᵀ = K from h.1, mul_nonsing_inv _ ((isUnit_iff_isUnit_det K).mp h.isUnit),
        Matrix.one_mul]
    simp only [joinM, Matrix.add_apply, Matrix.sum_apply, z, sum_const_zero, add_zero]
    exact y
  refine ⟨?_,?_,fun a b => e a (b,none),?_,?_⟩
  · exact (h.inv.posSemidef.conjTranspose_mul_mul_same R).add
      (posSemidef_sum _ fun q _ => pad_psd _ (rest_psd h (p q) (l q)))
  · exact ((rr.trans.mul inv).mul rr).add (RM.sum fun q =>
      ((w q).sub (((sr q).trans.mul inv).mul (sr q))).pad _)
  · intro a b q i
    exact (e a (b,some (q,i))).trans (rows_entry _ _ _ _)
  · intro a b q i j
    have z (u : Q) : pad (incl u) (rest K (X u)) (a,some (q,i)) (b,some (q,j)) =
        if q = u then rest K (X u) (a,i) (b,j) else 0 := by
      by_cases e' : q = u
      · subst u
        rw [ite_eq_left rfl]
        have inj : Function.Injective (incl (A := A) (I := I) q) := by
          rintro ⟨x,y⟩ ⟨x',y'⟩; simp [incl]
        exact congrArg (fun Z : M (A × I) => Z (a,i) (b,j)) (cut_pad inj (rest K (X q)))
      · simp [pad_entry, incl, e']
    simp only [joinM, Matrix.add_apply, Matrix.sum_apply, z, sum_ite_eq, mem_univ, ↓reduceIte]
    change ((rows (X q))ᵀ * K⁻¹ * rows (X q)) (a,i) (b,j) +
      rest K (X q) (a,i) (b,j) = _
    rw [rest, Matrix.sub_apply, add_sub_cancel]
