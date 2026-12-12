module

public import Bunkbed54v.EvalH
public import Bunkbed54v.EvalP

@[expose] public section

namespace Bunkbed
open Buffer

theorem hCounts : (countSame H54, countCross H54) = (EvalH.sameN,EvalH.crossN) := by
  have eq : pair (countSame H54) (countCross H54) = pair EvalH.sameN EvalH.crossN :=
    (solve_count hCode hHeight hUnique (by decide +kernel)).symm.trans EvalH.evaluated
  have h : countSame H54 < 2^264 :=
    (count_bound H54 true).trans_lt (hSize.2.2.trans_lt (by decide +kernel))
  rw [← unpack (y := countCross H54) h, eq, unpack (by decide +kernel)]

theorem pCounts : (countSame P57, countCross P57) = (EvalP.sameN,EvalP.crossN) := by
  have eq : pair (countSame P57) (countCross P57) = pair EvalP.sameN EvalP.crossN :=
    (solve_count pCode pHeight pUnique (by decide +kernel)).symm.trans EvalP.evaluated
  have h : countSame P57 < 2^264 :=
    (count_bound P57 true).trans_lt (pSize.2.2.trans_lt (by decide +kernel))
  rw [← unpack (y := countCross P57) h, eq, unpack (by decide +kernel)]

theorem hGap : (countSame H54 : ℤ) - countCross H54 =
    -44048346544912417043202761606423595644343 := by
  rw [(Prod.mk.inj hCounts).1, (Prod.mk.inj hCounts).2]
  decide +kernel

theorem pGap : (countSame P57 : ℤ) - countCross P57 =
    -188535583004119652535772314039030761360823 := by
  rw [(Prod.mk.inj pCounts).1, (Prod.mk.inj pCounts).2]
  decide +kernel

theorem hViolation : countSame H54 < countCross H54 := by
  have h := hGap
  omega

theorem pViolation : countSame P57 < countCross P57 := by
  have h := pGap
  omega

theorem hProbability : probability H54 true < probability H54 false :=
  probability_lt H54 hViolation

theorem pProbability : probability P57 true < probability P57 false :=
  probability_lt P57 pViolation

end Bunkbed
