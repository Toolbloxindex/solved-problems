module

public import UnionClosed040111

@[expose] public section

theorem union_closed_frequency {α : Type*} [inst : DecidableEq α] (F : Finset (Finset α))
    (hclosed : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F)
    (hne : ∃ A ∈ F, A.Nonempty) :
    ∃ x : α, 100000 * (F.filter (fun A => x ∈ A)).card > 40111 * F.card :=
  UnionClosed040111.union_closed_frequency F hclosed hne

#print axioms union_closed_frequency
