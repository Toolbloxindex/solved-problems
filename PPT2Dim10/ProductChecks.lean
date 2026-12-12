module

public import PPT2Dim10.Assemble
public import PPT2Dim10.ApCheck2
public import PPT2Dim10.ApFinal1

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem pApAll : every 100 (multTest 4096 308 2030 xf yc ac) = true := by
  have h0 : every 0 (multTest 4096 308 2030 xf yc ac) = true := rfl
  have h2 := pack_split h0 pAp0
  have h4 := pack_split h2 pAp2
  have h6 := pack_split h4 pAp4
  have h8 := pack_split h6 pAp6
  have h10 := pack_split h8 pAp8
  have h12 := pack_split h10 pAp10
  have h14 := pack_split h12 pAp12
  have h16 := pack_split h14 pAp14
  have h18 := pack_split h16 pAp16
  have h20 := pack_split h18 pAp18
  have h22 := pack_split h20 pAp20
  have h24 := pack_split h22 pAp22
  have h26 := pack_split h24 pAp24
  have h28 := pack_split h26 pAp26
  have h30 := pack_split h28 pAp28
  have h32 := pack_split h30 pAp30
  have h34 := pack_split h32 pAp32
  have h36 := pack_split h34 pAp34
  have h38 := pack_split h36 pAp36
  have h40 := pack_split h38 pAp38
  have h42 := pack_split h40 pAp40
  have h44 := pack_split h42 pAp42
  have h46 := pack_split h44 pAp44
  have h48 := pack_split h46 pAp46
  have h50 := pack_split h48 pAp48
  have h52 := pack_split h50 pAp50
  have h54 := pack_split h52 pAp52
  have h56 := pack_split h54 pAp54
  have h58 := pack_split h56 pAp56
  have h60 := pack_split h58 pAp58
  have h62 := pack_split h60 pAp60
  have h64 := pack_split h62 pAp62
  have h66 := pack_split h64 pAp64
  have h68 := pack_split h66 pAp66
  have h70 := pack_split h68 pAp68
  have h72 := pack_split h70 pAp70
  have h74 := pack_split h72 pAp72
  have h76 := pack_split h74 pAp74
  have h78 := pack_split h76 pAp76
  have h80 := pack_split h78 pAp78
  have h82 := pack_split h80 pAp80
  have h84 := pack_split h82 pAp82
  have h86 := pack_split h84 pAp84
  have h88 := pack_split h86 pAp86
  have h90 := pack_split h88 pAp88
  have h92 := pack_split h90 pAp90
  have h94 := pack_split h92 pAp92
  have h96 := pack_split h94 pAp94
  have h98 := pack_split h96 pAp96
  have h100 := pack_split h98 pAp98
  exact h100

theorem verified : Checked := assemble pApAll

end QCh
