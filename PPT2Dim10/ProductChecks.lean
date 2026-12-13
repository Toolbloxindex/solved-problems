module

public import PPT2Dim10.Assemble
public import PPT2Dim10.ApCheck2

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pApAll : every 55 (multTest55 1600 308 860 xf yc ac) = true := by
  have h0 : every 0 (multTest55 1600 308 860 xf yc ac) = true := rfl
  have h1 := pack_split h0 pAp0
  have h2 := pack_split h1 pAp1
  have h3 := pack_split h2 pAp2
  have h4 := pack_split h3 pAp3
  have h5 := pack_split h4 pAp4
  have h6 := pack_split h5 pAp5
  have h7 := pack_split h6 pAp6
  have h8 := pack_split h7 pAp7
  have h9 := pack_split h8 pAp8
  have h10 := pack_split h9 pAp9
  have h11 := pack_split h10 pAp10
  have h12 := pack_split h11 pAp11
  have h13 := pack_split h12 pAp12
  have h14 := pack_split h13 pAp13
  have h15 := pack_split h14 pAp14
  have h16 := pack_split h15 pAp15
  have h17 := pack_split h16 pAp16
  have h18 := pack_split h17 pAp17
  have h19 := pack_split h18 pAp18
  have h20 := pack_split h19 pAp19
  have h21 := pack_split h20 pAp20
  have h22 := pack_split h21 pAp21
  have h23 := pack_split h22 pAp22
  have h24 := pack_split h23 pAp23
  have h25 := pack_split h24 pAp24
  have h26 := pack_split h25 pAp25
  have h27 := pack_split h26 pAp26
  have h28 := pack_split h27 pAp27
  have h29 := pack_split h28 pAp28
  have h30 := pack_split h29 pAp29
  have h31 := pack_split h30 pAp30
  have h32 := pack_split h31 pAp31
  have h33 := pack_split h32 pAp32
  have h34 := pack_split h33 pAp33
  have h35 := pack_split h34 pAp34
  have h36 := pack_split h35 pAp35
  have h37 := pack_split h36 pAp36
  have h38 := pack_split h37 pAp37
  have h39 := pack_split h38 pAp38
  have h40 := pack_split h39 pAp39
  have h41 := pack_split h40 pAp40
  have h42 := pack_split h41 pAp41
  have h43 := pack_split h42 pAp42
  have h44 := pack_split h43 pAp43
  have h45 := pack_split h44 pAp44
  have h46 := pack_split h45 pAp45
  have h47 := pack_split h46 pAp46
  have h48 := pack_split h47 pAp47
  have h49 := pack_split h48 pAp48
  have h50 := pack_split h49 pAp49
  have h51 := pack_split h50 pAp50
  have h52 := pack_split h51 pAp51
  have h53 := pack_split h52 pAp52
  have h54 := pack_split h53 pAp53
  have h55 := pack_split h54 pAp54
  exact h55

theorem verified : Checked := assemble pApAll

end QCh
