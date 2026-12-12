module

public import UnionClosed040111.Labelled
public import UnionClosed040111.Reindex

@[expose] public section

namespace UnionClosed040111

/-- The labelled entropy gain holds for every finite coordinate type. -/
theorem labelled_inequality (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LabelledInequality ι :=
  reindex_labelled (Fintype.equivFin ι) (labelled_fin _)

/-- Some element occurs in strictly more than 40111/100000 of the members
of any finite union-closed family with nonempty union. -/
theorem union_closed_frequency {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, 100000 * (F.filter (fun A => x ∈ A)).card > 40111 * F.card :=
  frequency_of_labelled labelled_inequality F hclosed hne

end UnionClosed040111
