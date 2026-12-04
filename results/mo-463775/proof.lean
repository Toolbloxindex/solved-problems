import OMAStatements.S_mo_463775

open OMA.S_mo_463775

lemma mo463775_square_single {R : Type*} [Ring R] (r s : R) (a b : ℤ) :
    square (AddMonoidAlgebra.single r a) (AddMonoidAlgebra.single s b) =
      AddMonoidAlgebra.single (r * s) (a * b) := by
  change AddMonoidAlgebra.ofCoeff
    ((MonoidAlgebra.single r a * MonoidAlgebra.single s b : MonoidAlgebra ℤ R).coeff) = _
  rw [MonoidAlgebra.single_mul_single]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_463775.main := by
  constructor
  · intro R _ r s t
    dsimp only
    constructor
    · simp only [AddMonoidAlgebra.single_mul_single, mo463775_square_single, mul_one, mul_add]
    · simp only [AddMonoidAlgebra.single_mul_single, mo463775_square_single, mul_one, add_mul]
  · refine ⟨AddMonoidAlgebra.single 0 2, AddMonoidAlgebra.single 0 1,
      AddMonoidAlgebra.single 0 1, ?_⟩
    intro h
    simp only [AddMonoidAlgebra.single_mul_single, mo463775_square_single,
      zero_add, zero_mul, mul_one] at h
    have hcoeff := congrArg (fun x : AddMonoidAlgebra ℤ ℤ => x.coeff 0) h
    change Finsupp.single (0 : ℤ) (2 : ℤ) 0 =
      Finsupp.single (0 : ℤ) ((2 : ℤ) * 2) 0 at hcoeff
    norm_num [Finsupp.single_eq_same] at hcoeff
