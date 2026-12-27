module

public import ChromaticZeros.Cert.Delta3_0
public import ChromaticZeros.Cert.Delta3_1
public import ChromaticZeros.Cert.Delta4_0
public import ChromaticZeros.Cert.Delta4_1
public import ChromaticZeros.Cert.Delta5_0
public import ChromaticZeros.Cert.Delta5_1
public import ChromaticZeros.Cert.Delta6_0
public import ChromaticZeros.Cert.Delta6_1
public import ChromaticZeros.Cert.Delta6_2
public import ChromaticZeros.Cert.General_0
public import ChromaticZeros.Cert.General_1
public import ChromaticZeros.Cert.General_2
public import ChromaticZeros.Cert.General_3
public import ChromaticZeros.Cert.General_4
public import ChromaticZeros.Cert.TriFree_0
public import ChromaticZeros.Cert.TriFree_1
public import ChromaticZeros.Cert.TriFree_2
public import ChromaticZeros.Cert.TriFree_3
public import ChromaticZeros.Cert.TriFree_4
public import ChromaticZeros.Cert.TriFree_5
public import ChromaticZeros.Cert.TriFree_6
public import ChromaticZeros.Cert.TriFree_7
public import ChromaticZeros.Cert.TriFree_8
public import ChromaticZeros.Cert.TriFree_9

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace ChromaticZeros.Cert

def checkBinCoverAux (d : Nat) (rnum rden : Int) (triangle : Bool) (cur : Int) :
    List BinSpec → Bool
  | [] => decide (cur == halfTurnP)
  | b :: rest =>
    decide (b.d == d && b.rnum == rnum && b.rden == rden && b.triangle == triangle &&
            b.left == cur && b.left < b.right) &&
    checkBinCoverAux d rnum rden triangle b.right rest

def checkBinCover (d : Nat) (rnum rden : Int) (triangle : Bool) (bins : List BinSpec) : Bool :=
  match bins with
  | [] => false
  | b :: rest => decide (b.left == 0) && checkBinCoverAux d rnum rden triangle 0 (b :: rest)

def delta3Bins : List BinSpec := delta3Shard0 ++ delta3Shard1

theorem delta3Bins_ok : ∀ b ∈ delta3Bins, checkBin b = true := by
  intro b hb
  simp only [delta3Bins, List.mem_append] at hb
  rcases hb with h0 | h1
  · exact delta3Shard0_ok b h0
  · exact delta3Shard1_ok b h1

theorem delta3Bins_cover : checkBinCover 2 297 50 false delta3Bins = true := by
  decide

def delta4Bins : List BinSpec := delta4Shard0 ++ delta4Shard1

theorem delta4Bins_ok : ∀ b ∈ delta4Bins, checkBin b = true := by
  intro b hb
  simp only [delta4Bins, List.mem_append] at hb
  rcases hb with h0 | h1
  · exact delta4Shard0_ok b h0
  · exact delta4Shard1_ok b h1

theorem delta4Bins_cover : checkBinCover 3 963 100 false delta4Bins = true := by
  decide

def delta5Bins : List BinSpec := delta5Shard0 ++ delta5Shard1

theorem delta5Bins_ok : ∀ b ∈ delta5Bins, checkBin b = true := by
  intro b hb
  simp only [delta5Bins, List.mem_append] at hb
  rcases hb with h0 | h1
  · exact delta5Shard0_ok b h0
  · exact delta5Shard1_ok b h1

theorem delta5Bins_cover : checkBinCover 4 333 25 false delta5Bins = true := by
  decide

def delta6Bins : List BinSpec := delta6Shard0 ++ delta6Shard1 ++ delta6Shard2

theorem delta6Bins_ok : ∀ b ∈ delta6Bins, checkBin b = true := by
  intro b hb
  simp only [delta6Bins, List.mem_append, or_assoc] at hb
  rcases hb with h0 | h1 | h2
  · exact delta6Shard0_ok b h0
  · exact delta6Shard1_ok b h1
  · exact delta6Shard2_ok b h2

theorem delta6Bins_cover : checkBinCover 5 1699 100 false delta6Bins = true := by
  decide

def generalBins : List BinSpec := generalShard0 ++ generalShard1 ++ generalShard2 ++ generalShard3 ++ generalShard4

theorem generalBins_ok : ∀ b ∈ generalBins, checkBin b = true := by
  intro b hb
  simp only [generalBins, List.mem_append, or_assoc] at hb
  rcases hb with h0 | h1 | h2 | h3 | h4
  · exact generalShard0_ok b h0
  · exact generalShard1_ok b h1
  · exact generalShard2_ok b h2
  · exact generalShard3_ok b h3
  · exact generalShard4_ok b h4

theorem generalBins_cover : checkBinCover 0 367 100 false generalBins = true := by
  decide

def trifreeBins : List BinSpec := trifreeShard0 ++ trifreeShard1 ++ trifreeShard2 ++ trifreeShard3 ++ trifreeShard4 ++ trifreeShard5 ++ trifreeShard6 ++ trifreeShard7 ++ trifreeShard8 ++ trifreeShard9

theorem trifreeBins_ok : ∀ b ∈ trifreeBins, checkBin b = true := by
  intro b hb
  simp only [trifreeBins, List.mem_append, or_assoc] at hb
  rcases hb with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · exact trifreeShard0_ok b h0
  · exact trifreeShard1_ok b h1
  · exact trifreeShard2_ok b h2
  · exact trifreeShard3_ok b h3
  · exact trifreeShard4_ok b h4
  · exact trifreeShard5_ok b h5
  · exact trifreeShard6_ok b h6
  · exact trifreeShard7_ok b h7
  · exact trifreeShard8_ok b h8
  · exact trifreeShard9_ok b h9

theorem trifreeBins_cover : checkBinCover 0 73 20 true trifreeBins = true := by
  decide

end ChromaticZeros.Cert
