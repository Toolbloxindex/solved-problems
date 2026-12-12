module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

@[expose] public section

namespace UnionClosed040111
open Real

/-- Write binary entropy in the form used for the logarithmic bounds. -/
lemma binEntropy_log_inv (p : ℝ) :
    binEntropy p = p * log p⁻¹ + (1 - p) * log (1 - p)⁻¹ := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [negMulLog, log_inv, neg_mul, mul_neg]

end UnionClosed040111
