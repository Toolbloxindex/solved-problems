import OMAStatements.S_mo_239685

private theorem mo_239685_nested_commutator {R : Type} [Ring R]
    (h : R) (β : R → R → R)
    (hc : ∀ a, h * a = a * h)
    (hb : ∀ a b, h * β a b = a * b - b * a)
    (x y z : R) :
    h * (h * β (β x y) z) = (x * y - y * x) * z - z * (x * y - y * x) := by
  rw [hb, mul_sub, ← mul_assoc, ← mul_assoc, hc z, mul_assoc z h (β x y), hb x y]

theorem OMA.solution : type_of% @OMA.S_mo_239685.main := by
  intro R _ h β hc hz hb x y z
  apply hz
  apply hz
  simp only [mul_add, mo_239685_nested_commutator h β hc hb]
  noncomm_ring
