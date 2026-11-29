import RibbonCoordinates
import RibbonSeed
import RibbonSmallTables
import RibbonMiddleTables
import RibbonLastTable

section

-- SourceCutsAbove
namespace ArmstrongInnerShell.Interface

theorem source_cuts_above (t : ℕ) (ht : 5≤t) :
    BothSourceCuts (3*t) ∧ BothSourceCuts (3*t+2) :=
  alternating_source_cuts width28Seed t ht


end ArmstrongInnerShell.Interface

end

section

-- AllSizes
namespace ArmstrongBox
open ArmstrongInnerShell.Interface

theorem allSizes
    (small : ∀ m : ℕ, 2 ≤ m → m < 15 → (m % 3 = 0 ∨ m % 3 = 2) → BothSourceCuts m)
    (a : ℕ) (ha : 5 ≤ a) (hc : Nat.Coprime a 6) :
    ribbonPartition (a-1) a 3 ∧ ribbonPartition (a-1) a ((a-1)^2-3) := by
  have residues := coprimeSixResidue hc
  let m := a/2
  have repr : 2*m+1 = a := by dsimp [m]; omega
  have hm : 2 ≤ m := by omega
  have rm : m%3=0 ∨ m%3=2 := by omega
  have covers : BothSourceCuts m := by
    by_cases h : m<15
    · exact small m hm h rm
    · obtain hb := source_cuts_above (m/3) (by omega)
      rcases rm with r | r
      · exact (show 3*(m/3)=m by omega) ▸ hb.1
      · exact (show 3*(m/3)+2=m by omega) ▸ hb.2
  have goal := partitionsOfBoth m hm covers
  rw [show a-1=2*m by omega, ←repr]
  exact goal

end ArmstrongBox

end

section

-- FiniteSourceBases


end

section

-- Solution
namespace ArmstrongBox
open ArmstrongInnerShell ArmstrongInnerShell.Interface

private theorem smallSizes (m : ℕ) (hm : 2 ≤ m) (hu : m<15) (r : m%3=0 ∨ m%3=2) :
    BothSourceCuts m := by
  have hs : m=2 ∨ m=3 ∨ m=5 ∨ m=6 ∨ m=8 ∨ m=9 ∨ m=11 ∨ m=12 ∨ m=14 := by omega
  rcases hs with h|h|h|h|h|h|h|h|h <;> subst m
  · exact ⟨_,sourceCutsOfInner (m:=2) (by decide) width2Certificate⟩
  · exact ⟨_,sourceCutsOfInner (m:=3) (by decide) width4Certificate⟩
  · exact ⟨_,sourceCutsOfInner (m:=5) (by decide) width8Certificate⟩
  · exact ⟨_,sourceCutsOfInner (m:=6) (by decide) width10Certificate⟩
  · exact ⟨_,sourceCutsOfInner (m:=8) (by decide) width14Certificate⟩
  · exact ⟨_,sourceCutsOfInner (m:=9) (by decide) width16Certificate⟩
  · exact ⟨_,sourceCutsOfInner (m:=11) (by decide) width20Certificate⟩
  · exact ⟨_,sourceCutsOfInner (m:=12) (by decide) width22Certificate⟩
  · exact ⟨_,sourceCutsOfInner (m:=14) (by decide) width26Certificate⟩

theorem sum_three_ribbon_partitions (a : ℕ) (ha : 5 ≤ a) (hc : Nat.Coprime a 6) :
    ribbonPartition (a-1) a 3 ∧ ribbonPartition (a-1) a ((a-1)^2-3) :=
  allSizes smallSizes a ha hc


end ArmstrongBox

end
