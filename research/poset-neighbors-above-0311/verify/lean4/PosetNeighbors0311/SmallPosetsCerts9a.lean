module

public import PosetNeighbors0311.SmallPosetsCore

@[expose] public section

namespace PosetNeighbors0311

local notation "AI" => SmallAtom.inv
local notation "AG" => SmallAtom.gap
local notation "AD" => SmallAtom.dual
local notation "AS" => SmallAtom.sumR
local notation "AU" => SmallAtom.minUb
local notation "A2" => SmallAtom.min2
local notation "AM" => SmallAtom.twoM
local notation "AJ" => SmallAtom.jump
local notation "ST" => SmallTree.struct
local notation "KL" => SmallTree.kill
local notation "BR" => SmallTree.ofBranch

def smallTree9_0_0 : SmallTree := (BR [(KL [(AS, 1), (AJ 0, 8), (AJ 1, 9), (AJ 2, 7)] false), (KL [(AI 0, 93), (AI 1, 120), (AI 2, 86), (AS, 2)] false), (KL [(AS, 1), (AJ 0, 9)] false), (KL [(AI 0, 48), (AI 2, 1), (AS, 1)] false), (KL [(AJ 0, 2), (AJ 1, 2)] false), (KL [(AS, 1), (AJ 0, 12), (AJ 1, 12)] false), (KL [(AS, 1), (AJ 0, 4), (AJ 1, 5)] false), (KL [(AS, 1), (AJ 0, 11), (AJ 1, 12)] false)])
private theorem s9_0_0_1 : checkSmallTree 9 [0, 0, 0, 0] (KL [(AS, 1), (AJ 0, 8), (AJ 1, 9), (AJ 2, 7)] false) = true := rfl
private theorem s9_0_0_2 : checkSmallTree 9 [0, 0, 0, 1] (KL [(AI 0, 93), (AI 1, 120), (AI 2, 86), (AS, 2)] false) = true := rfl
private theorem s9_0_0_3 : checkSmallTree 9 [0, 0, 0, 2] (KL [(AS, 1), (AJ 0, 9)] false) = true := rfl
private theorem s9_0_0_4 : checkSmallTree 9 [0, 0, 0, 3] (KL [(AI 0, 48), (AI 2, 1), (AS, 1)] false) = true := rfl
private theorem s9_0_0_5 : checkSmallTree 9 [0, 0, 0, 4] (KL [(AJ 0, 2), (AJ 1, 2)] false) = true := rfl
private theorem s9_0_0_6 : checkSmallTree 9 [0, 0, 0, 5] (KL [(AS, 1), (AJ 0, 12), (AJ 1, 12)] false) = true := rfl
private theorem s9_0_0_7 : checkSmallTree 9 [0, 0, 0, 6] (KL [(AS, 1), (AJ 0, 4), (AJ 1, 5)] false) = true := rfl
private theorem s9_0_0_8 : checkSmallTree 9 [0, 0, 0, 7] (KL [(AS, 1), (AJ 0, 11), (AJ 1, 12)] false) = true := rfl
private theorem s9_0_0_9 : checkSmallTree 9 [0, 0, 0] (BR [(KL [(AS, 1), (AJ 0, 8), (AJ 1, 9), (AJ 2, 7)] false), (KL [(AI 0, 93), (AI 1, 120), (AI 2, 86), (AS, 2)] false), (KL [(AS, 1), (AJ 0, 9)] false), (KL [(AI 0, 48), (AI 2, 1), (AS, 1)] false), (KL [(AJ 0, 2), (AJ 1, 2)] false), (KL [(AS, 1), (AJ 0, 12), (AJ 1, 12)] false), (KL [(AS, 1), (AJ 0, 4), (AJ 1, 5)] false), (KL [(AS, 1), (AJ 0, 11), (AJ 1, 12)] false)]) = true :=
  checkSmallTree_branch_true rfl (checkSmallList_cons_true s9_0_0_1 (checkSmallList_cons_true s9_0_0_2 (checkSmallList_cons_true s9_0_0_3 (checkSmallList_cons_true s9_0_0_4 (checkSmallList_cons_true s9_0_0_5 (checkSmallList_cons_true s9_0_0_6 (checkSmallList_cons_true s9_0_0_7 (checkSmallList_cons_true s9_0_0_8 (checkSmallList_nil_true 9 [0, 0, 0])))))))))
theorem small_n9_0_0_ok : checkSmallTree 9 [0, 0, 0] smallTree9_0_0 = true := s9_0_0_9

def smallTree9_0_2 : SmallTree := (KL [(AS, 1), (AJ 0, 9)] false)
private theorem s9_0_2_1 : checkSmallTree 9 [0, 0, 2] (KL [(AS, 1), (AJ 0, 9)] false) = true := rfl
theorem small_n9_0_2_ok : checkSmallTree 9 [0, 0, 2] smallTree9_0_2 = true := s9_0_2_1

def smallTree9_0_3 : SmallTree := (KL [(AS, 2), (AJ 0, 23)] false)
private theorem s9_0_3_1 : checkSmallTree 9 [0, 0, 3] (KL [(AS, 2), (AJ 0, 23)] false) = true := rfl
theorem small_n9_0_3_ok : checkSmallTree 9 [0, 0, 3] smallTree9_0_3 = true := s9_0_3_1

end PosetNeighbors0311
