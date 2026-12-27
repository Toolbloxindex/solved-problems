module

public import PosetNeighbors0311.SmallPosetsCore
public import PosetNeighbors0311.SmallPosetsCerts9a
public import PosetNeighbors0311.SmallPosetsCerts9b
public import PosetNeighbors0311.SmallPosetsCerts9c

@[expose] public section

namespace PosetNeighbors0311

def smallTree9_0 : SmallTree :=
  SmallTree.ofBranch [smallTree9_0_0, smallTree9_0_1, smallTree9_0_2, smallTree9_0_3]

def smallTree9 : SmallTree :=
  SmallTree.ofBranch [smallTree9_0, smallTree9_1]

private theorem small_n9_0_ok : checkSmallTree 9 [0, 0] smallTree9_0 = true :=
  checkSmallTree_branch_true rfl
    (checkSmallList_cons_true small_n9_0_0_ok
      (checkSmallList_cons_true small_n9_0_1_ok
        (checkSmallList_cons_true small_n9_0_2_ok
          (checkSmallList_cons_true small_n9_0_3_ok (checkSmallList_nil_true 9 [0, 0])))))

theorem small_n9_ok : checkSmallTree 9 [0] smallTree9 = true :=
  checkSmallTree_branch_true rfl
    (checkSmallList_cons_true small_n9_0_ok
      (checkSmallList_cons_true small_n9_1_ok (checkSmallList_nil_true 9 [0])))

end PosetNeighbors0311
