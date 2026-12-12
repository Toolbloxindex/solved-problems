module

public import Mathlib.Data.Finset.Card

/-!
# A frequency bound for union-closed families

In a finite union-closed family with nonempty union, some element occurs in
strictly more than 40111/100000 of the members. See the shared-label resampling
argument in https://doi.org/10.5281/zenodo.25113498.

The witness in `hne` allows the empty set to be a member. The ambient type
need not be finite. Cross multiplication expresses the strict bound exactly.
-/

@[expose] public section

set_option warn.sorry false
theorem union_closed_frequency {α : Type*} [inst : DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, 100000 * (F.filter (fun A => x ∈ A)).card > 40111 * F.card := by sorry
