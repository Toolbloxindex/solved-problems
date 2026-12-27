module

public import RandomizedMakespan1913.Cert.Checker
public import RandomizedMakespan1913.Cert.Shard01
public import RandomizedMakespan1913.Cert.Shard02
public import RandomizedMakespan1913.Cert.Shard03
public import RandomizedMakespan1913.Cert.Shard04
public import RandomizedMakespan1913.Cert.Shard05
public import RandomizedMakespan1913.Cert.Shard06
public import RandomizedMakespan1913.Cert.Shard07
public import RandomizedMakespan1913.Cert.Shard08
public import RandomizedMakespan1913.Cert.Shard09
public import RandomizedMakespan1913.Cert.Shard10
public import RandomizedMakespan1913.Cert.Shard11
public import RandomizedMakespan1913.Cert.Shard12
public import RandomizedMakespan1913.Cert.Shard13
public import RandomizedMakespan1913.Cert.Shard14
public import RandomizedMakespan1913.Cert.Shard15
public import RandomizedMakespan1913.Cert.Shard16
public import RandomizedMakespan1913.Cert.Shard17
public import RandomizedMakespan1913.Cert.Shard18
public import RandomizedMakespan1913.Cert.Shard19
public import RandomizedMakespan1913.Cert.Shard20
public import RandomizedMakespan1913.Cert.Shard21
public import RandomizedMakespan1913.Cert.Shard22
public import RandomizedMakespan1913.Cert.Shard23
public import RandomizedMakespan1913.Cert.Shard24
public import RandomizedMakespan1913.Cert.Shard25
public import RandomizedMakespan1913.Cert.Shard26
public import RandomizedMakespan1913.Cert.Shard27
public import RandomizedMakespan1913.Cert.Shard28
public import RandomizedMakespan1913.Cert.Shard29
public import RandomizedMakespan1913.Cert.Shard30
public import RandomizedMakespan1913.Cert.Shard31
public import RandomizedMakespan1913.Cert.Shard32
public import RandomizedMakespan1913.Cert.Shard33
public import RandomizedMakespan1913.Cert.Shard34

@[expose] public section

namespace RandomizedMakespan1913.Cert

theorem checkOuterList_append (l1 l2 : List OuterEntry) :
    checkOuterList (l1 ++ l2) = (checkOuterList l1 && checkOuterList l2) := by
  induction l1 with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, checkOuterList, ih, Bool.and_assoc]

theorem coversChain_append (a b c : Nat) (l1 l2 : List (Nat × Nat))
    (h1 : coversChain a b l1 = true) (h2 : coversChain b c l2 = true) :
    coversChain a c (l1 ++ l2) = true := by
  induction l1 generalizing a with
  | nil =>
    simp only [coversChain, beq_iff_eq] at h1
    subst h1
    exact h2
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [List.cons_append, coversChain, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 ⊢
    exact ⟨⟨h1.1.1, h1.1.2⟩, ih y h1.2⟩

def allOuterEntries : List OuterEntry :=
  shard01 ++
  shard02 ++
  shard03 ++
  shard04 ++
  shard05 ++
  shard06 ++
  shard07 ++
  shard08 ++
  shard09 ++
  shard10 ++
  shard11 ++
  shard12 ++
  shard13 ++
  shard14 ++
  shard15 ++
  shard16 ++
  shard17 ++
  shard18 ++
  shard19 ++
  shard20 ++
  shard21 ++
  shard22 ++
  shard23 ++
  shard24 ++
  shard25 ++
  shard26 ++
  shard27 ++
  shard28 ++
  shard29 ++
  shard30 ++
  shard31 ++
  shard32 ++
  shard33 ++
  shard34

theorem allOuterEntries_valid : checkOuterList allOuterEntries = true := by
  unfold allOuterEntries
  simp only [checkOuterList_append, shard01_valid, shard02_valid, shard03_valid, shard04_valid, shard05_valid, shard06_valid, shard07_valid, shard08_valid, shard09_valid, shard10_valid, shard11_valid, shard12_valid, shard13_valid, shard14_valid, shard15_valid, shard16_valid, shard17_valid, shard18_valid, shard19_valid, shard20_valid, shard21_valid, shard22_valid, shard23_valid, shard24_valid, shard25_valid, shard26_valid, shard27_valid, shard28_valid, shard29_valid, shard30_valid, shard31_valid, shard32_valid, shard33_valid, shard34_valid]
  rfl

theorem allOuterEntries_covers :
    coversChain 23705600 26844928 (allOuterEntries.map OuterEntry.bounds) = true := by
  unfold allOuterEntries
  simp only [List.map_append, List.append_assoc]
  refine coversChain_append _ 23979560 _ _ _ shard01_covers ?_
  refine coversChain_append _ 24223080 _ _ _ shard02_covers ?_
  refine coversChain_append _ 24466600 _ _ _ shard03_covers ?_
  refine coversChain_append _ 24710120 _ _ _ shard04_covers ?_
  refine coversChain_append _ 25151500 _ _ _ shard05_covers ?_
  refine coversChain_append _ 25951552 _ _ _ shard06_covers ?_
  refine coversChain_append _ 25998082 _ _ _ shard07_covers ?_
  refine coversChain_append _ 26044612 _ _ _ shard08_covers ?_
  refine coversChain_append _ 26081836 _ _ _ shard09_covers ?_
  refine coversChain_append _ 26119060 _ _ _ shard10_covers ?_
  refine coversChain_append _ 26165590 _ _ _ shard11_covers ?_
  refine coversChain_append _ 26212120 _ _ _ shard12_covers ?_
  refine coversChain_append _ 26249344 _ _ _ shard13_covers ?_
  refine coversChain_append _ 26286568 _ _ _ shard14_covers ?_
  refine coversChain_append _ 26323792 _ _ _ shard15_covers ?_
  refine coversChain_append _ 26361016 _ _ _ shard16_covers ?_
  refine coversChain_append _ 26435464 _ _ _ shard17_covers ?_
  refine coversChain_append _ 26491300 _ _ _ shard18_covers ?_
  refine coversChain_append _ 26547136 _ _ _ shard19_covers ?_
  refine coversChain_append _ 26593666 _ _ _ shard20_covers ?_
  refine coversChain_append _ 26621584 _ _ _ shard21_covers ?_
  refine coversChain_append _ 26649502 _ _ _ shard22_covers ?_
  refine coversChain_append _ 26677420 _ _ _ shard23_covers ?_
  refine coversChain_append _ 26705338 _ _ _ shard24_covers ?_
  refine coversChain_append _ 26723950 _ _ _ shard25_covers ?_
  refine coversChain_append _ 26742562 _ _ _ shard26_covers ?_
  refine coversChain_append _ 26761174 _ _ _ shard27_covers ?_
  refine coversChain_append _ 26779786 _ _ _ shard28_covers ?_
  refine coversChain_append _ 26798398 _ _ _ shard29_covers ?_
  refine coversChain_append _ 26807704 _ _ _ shard30_covers ?_
  refine coversChain_append _ 26817010 _ _ _ shard31_covers ?_
  refine coversChain_append _ 26826316 _ _ _ shard32_covers ?_
  refine coversChain_append _ 26835622 _ _ _ shard33_covers ?_
  exact shard34_covers

end RandomizedMakespan1913.Cert
