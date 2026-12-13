module

public import PPT2Dim10.PackProof
public import PPT2Dim10.RowChecks
public import PPT2Dim10.FactorChecks
public import PPT2Dim10.Remainder
public import PPT2Dim10.CuCheck4

@[expose] public section

namespace QCh
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem pSqAll : every 55 (multTestSym 14144 4880 ls lc sc) = true := by
  have h0 : every 0 (multTestSym 14144 4880 ls lc sc) = true := rfl
  have h1 := pack_split h0 pSq0
  have h2 := pack_split h1 pSq1
  have h3 := pack_split h2 pSq2
  have h4 := pack_split h3 pSq3
  have h5 := pack_split h4 pSq4
  have h6 := pack_split h5 pSq5
  have h7 := pack_split h6 pSq6
  have h8 := pack_split h7 pSq7
  have h9 := pack_split h8 pSq8
  have h10 := pack_split h9 pSq9
  have h11 := pack_split h10 pSq10
  have h12 := pack_split h11 pSq11
  have h13 := pack_split h12 pSq12
  have h14 := pack_split h13 pSq13
  have h15 := pack_split h14 pSq14
  have h16 := pack_split h15 pSq15
  have h17 := pack_split h16 pSq16
  have h18 := pack_split h17 pSq17
  have h19 := pack_split h18 pSq18
  have h20 := pack_split h19 pSq19
  have h21 := pack_split h20 pSq20
  have h22 := pack_split h21 pSq21
  have h23 := pack_split h22 pSq22
  have h24 := pack_split h23 pSq23
  have h25 := pack_split h24 pSq24
  have h26 := pack_split h25 pSq25
  have h27 := pack_split h26 pSq26
  have h28 := pack_split h27 pSq27
  have h29 := pack_split h28 pSq28
  have h30 := pack_split h29 pSq29
  have h31 := pack_split h30 pSq30
  have h32 := pack_split h31 pSq31
  have h33 := pack_split h32 pSq32
  have h34 := pack_split h33 pSq33
  have h35 := pack_split h34 pSq34
  have h36 := pack_split h35 pSq35
  have h37 := pack_split h36 pSq36
  have h38 := pack_split h37 pSq37
  have h39 := pack_split h38 pSq38
  have h40 := pack_split h39 pSq39
  have h41 := pack_split h40 pSq40
  have h42 := pack_split h41 pSq41
  have h43 := pack_split h42 pSq42
  have h44 := pack_split h43 pSq43
  have h45 := pack_split h44 pSq44
  have h46 := pack_split h45 pSq45
  have h47 := pack_split h46 pSq46
  have h48 := pack_split h47 pSq47
  have h49 := pack_split h48 pSq48
  have h50 := pack_split h49 pSq49
  have h51 := pack_split h50 pSq50
  have h52 := pack_split h51 pSq51
  have h53 := pack_split h52 pSq52
  have h54 := pack_split h53 pSq53
  have h55 := pack_split h54 pSq54
  exact h55

theorem pCuAll : every 55 (multTestSym 14144 9240 ss lc cc) = true := by
  have h0 : every 0 (multTestSym 14144 9240 ss lc cc) = true := rfl
  have h1 := pack_split h0 pCu0
  have h2 := pack_split h1 pCu1
  have h3 := pack_split h2 pCu2
  have h4 := pack_split h3 pCu3
  have h5 := pack_split h4 pCu4
  have h6 := pack_split h5 pCu5
  have h7 := pack_split h6 pCu6
  have h8 := pack_split h7 pCu7
  have h9 := pack_split h8 pCu8
  have h10 := pack_split h9 pCu9
  have h11 := pack_split h10 pCu10
  have h12 := pack_split h11 pCu11
  have h13 := pack_split h12 pCu12
  have h14 := pack_split h13 pCu13
  have h15 := pack_split h14 pCu14
  have h16 := pack_split h15 pCu15
  have h17 := pack_split h16 pCu16
  have h18 := pack_split h17 pCu17
  have h19 := pack_split h18 pCu18
  have h20 := pack_split h19 pCu19
  have h21 := pack_split h20 pCu20
  have h22 := pack_split h21 pCu21
  have h23 := pack_split h22 pCu22
  have h24 := pack_split h23 pCu23
  have h25 := pack_split h24 pCu24
  have h26 := pack_split h25 pCu25
  have h27 := pack_split h26 pCu26
  have h28 := pack_split h27 pCu27
  have h29 := pack_split h28 pCu28
  have h30 := pack_split h29 pCu29
  have h31 := pack_split h30 pCu30
  have h32 := pack_split h31 pCu31
  have h33 := pack_split h32 pCu32
  have h34 := pack_split h33 pCu33
  have h35 := pack_split h34 pCu34
  have h36 := pack_split h35 pCu35
  have h37 := pack_split h36 pCu36
  have h38 := pack_split h37 pCu37
  have h39 := pack_split h38 pCu38
  have h40 := pack_split h39 pCu39
  have h41 := pack_split h40 pCu40
  have h42 := pack_split h41 pCu41
  have h43 := pack_split h42 pCu42
  have h44 := pack_split h43 pCu43
  have h45 := pack_split h44 pCu44
  have h46 := pack_split h45 pCu45
  have h47 := pack_split h46 pCu46
  have h48 := pack_split h47 pCu47
  have h49 := pack_split h48 pCu48
  have h50 := pack_split h49 pCu49
  have h51 := pack_split h50 pCu50
  have h52 := pack_split h51 pCu51
  have h53 := pack_split h52 pCu52
  have h54 := pack_split h53 pCu53
  have h55 := pack_split h54 pCu54
  exact h55

theorem lsRowAll : every 55 (rowTest55 14144 4880 lsSym lc) = true := by
  have h0 : every 0 (rowTest55 14144 4880 lsSym lc) = true := rfl
  have h1 := pack_split h0 lsRow0
  have h2 := pack_split h1 lsRow1
  have h3 := pack_split h2 lsRow2
  have h4 := pack_split h3 lsRow3
  have h5 := pack_split h4 lsRow4
  have h6 := pack_split h5 lsRow5
  have h7 := pack_split h6 lsRow6
  have h8 := pack_split h7 lsRow7
  have h9 := pack_split h8 lsRow8
  have h10 := pack_split h9 lsRow9
  have h11 := pack_split h10 lsRow10
  have h12 := pack_split h11 lsRow11
  have h13 := pack_split h12 lsRow12
  have h14 := pack_split h13 lsRow13
  have h15 := pack_split h14 lsRow14
  have h16 := pack_split h15 lsRow15
  have h17 := pack_split h16 lsRow16
  have h18 := pack_split h17 lsRow17
  have h19 := pack_split h18 lsRow18
  have h20 := pack_split h19 lsRow19
  have h21 := pack_split h20 lsRow20
  have h22 := pack_split h21 lsRow21
  have h23 := pack_split h22 lsRow22
  have h24 := pack_split h23 lsRow23
  have h25 := pack_split h24 lsRow24
  have h26 := pack_split h25 lsRow25
  have h27 := pack_split h26 lsRow26
  have h28 := pack_split h27 lsRow27
  have h29 := pack_split h28 lsRow28
  have h30 := pack_split h29 lsRow29
  have h31 := pack_split h30 lsRow30
  have h32 := pack_split h31 lsRow31
  have h33 := pack_split h32 lsRow32
  have h34 := pack_split h33 lsRow33
  have h35 := pack_split h34 lsRow34
  have h36 := pack_split h35 lsRow35
  have h37 := pack_split h36 lsRow36
  have h38 := pack_split h37 lsRow37
  have h39 := pack_split h38 lsRow38
  have h40 := pack_split h39 lsRow39
  have h41 := pack_split h40 lsRow40
  have h42 := pack_split h41 lsRow41
  have h43 := pack_split h42 lsRow42
  have h44 := pack_split h43 lsRow43
  have h45 := pack_split h44 lsRow44
  have h46 := pack_split h45 lsRow45
  have h47 := pack_split h46 lsRow46
  have h48 := pack_split h47 lsRow47
  have h49 := pack_split h48 lsRow48
  have h50 := pack_split h49 lsRow49
  have h51 := pack_split h50 lsRow50
  have h52 := pack_split h51 lsRow51
  have h53 := pack_split h52 lsRow52
  have h54 := pack_split h53 lsRow53
  have h55 := pack_split h54 lsRow54
  exact h55

theorem yfRowAll : every 308 (rowTest55 1600 700 yf yc) = true := by
  have h0 : every 0 (rowTest55 1600 700 yf yc) = true := rfl
  have h4 := pack_split h0 yfRow0
  have h8 := pack_split h4 yfRow4
  have h12 := pack_split h8 yfRow8
  have h16 := pack_split h12 yfRow12
  have h20 := pack_split h16 yfRow16
  have h24 := pack_split h20 yfRow20
  have h28 := pack_split h24 yfRow24
  have h32 := pack_split h28 yfRow28
  have h36 := pack_split h32 yfRow32
  have h40 := pack_split h36 yfRow36
  have h44 := pack_split h40 yfRow40
  have h48 := pack_split h44 yfRow44
  have h52 := pack_split h48 yfRow48
  have h56 := pack_split h52 yfRow52
  have h60 := pack_split h56 yfRow56
  have h64 := pack_split h60 yfRow60
  have h68 := pack_split h64 yfRow64
  have h72 := pack_split h68 yfRow68
  have h76 := pack_split h72 yfRow72
  have h80 := pack_split h76 yfRow76
  have h84 := pack_split h80 yfRow80
  have h88 := pack_split h84 yfRow84
  have h92 := pack_split h88 yfRow88
  have h96 := pack_split h92 yfRow92
  have h100 := pack_split h96 yfRow96
  have h104 := pack_split h100 yfRow100
  have h108 := pack_split h104 yfRow104
  have h112 := pack_split h108 yfRow108
  have h116 := pack_split h112 yfRow112
  have h120 := pack_split h116 yfRow116
  have h124 := pack_split h120 yfRow120
  have h128 := pack_split h124 yfRow124
  have h132 := pack_split h128 yfRow128
  have h136 := pack_split h132 yfRow132
  have h140 := pack_split h136 yfRow136
  have h144 := pack_split h140 yfRow140
  have h148 := pack_split h144 yfRow144
  have h152 := pack_split h148 yfRow148
  have h156 := pack_split h152 yfRow152
  have h160 := pack_split h156 yfRow156
  have h164 := pack_split h160 yfRow160
  have h168 := pack_split h164 yfRow164
  have h172 := pack_split h168 yfRow168
  have h176 := pack_split h172 yfRow172
  have h180 := pack_split h176 yfRow176
  have h184 := pack_split h180 yfRow180
  have h188 := pack_split h184 yfRow184
  have h192 := pack_split h188 yfRow188
  have h196 := pack_split h192 yfRow192
  have h200 := pack_split h196 yfRow196
  have h204 := pack_split h200 yfRow200
  have h208 := pack_split h204 yfRow204
  have h212 := pack_split h208 yfRow208
  have h216 := pack_split h212 yfRow212
  have h220 := pack_split h216 yfRow216
  have h224 := pack_split h220 yfRow220
  have h228 := pack_split h224 yfRow224
  have h232 := pack_split h228 yfRow228
  have h236 := pack_split h232 yfRow232
  have h240 := pack_split h236 yfRow236
  have h244 := pack_split h240 yfRow240
  have h248 := pack_split h244 yfRow244
  have h252 := pack_split h248 yfRow248
  have h256 := pack_split h252 yfRow252
  have h260 := pack_split h256 yfRow256
  have h264 := pack_split h260 yfRow260
  have h268 := pack_split h264 yfRow264
  have h272 := pack_split h268 yfRow268
  have h276 := pack_split h272 yfRow272
  have h280 := pack_split h276 yfRow276
  have h284 := pack_split h280 yfRow280
  have h288 := pack_split h284 yfRow284
  have h292 := pack_split h288 yfRow288
  have h296 := pack_split h292 yfRow292
  have h300 := pack_split h296 yfRow296
  have h304 := pack_split h300 yfRow300
  have h308 := pack_split h304 yfRow304
  exact h308

theorem blockAll : every 308 (factorTest) = true := by
  have h0 : every 0 (factorTest) = true := rfl
  have h12 := pack_split h0 block0
  have h24 := pack_split h12 block12
  have h36 := pack_split h24 block24
  have h48 := pack_split h36 block36
  have h60 := pack_split h48 block48
  have h72 := pack_split h60 block60
  have h84 := pack_split h72 block72
  have h96 := pack_split h84 block84
  have h108 := pack_split h96 block96
  have h120 := pack_split h108 block108
  have h132 := pack_split h120 block120
  have h144 := pack_split h132 block132
  have h156 := pack_split h144 block144
  have h168 := pack_split h156 block156
  have h180 := pack_split h168 block168
  have h192 := pack_split h180 block180
  have h204 := pack_split h192 block192
  have h216 := pack_split h204 block204
  have h228 := pack_split h216 block216
  have h240 := pack_split h228 block228
  have h252 := pack_split h240 block240
  have h264 := pack_split h252 block252
  have h276 := pack_split h264 block264
  have h288 := pack_split h276 block276
  have h300 := pack_split h288 block288
  have h308 := pack_split h300 block300
  exact h308

theorem errAll : every 10 (errRow) = true := by
  have h0 : every 0 (errRow) = true := rfl
  have h1 := pack_split h0 err0
  have h2 := pack_split h1 err1
  have h3 := pack_split h2 err2
  have h4 := pack_split h3 err3
  have h5 := pack_split h4 err4
  have h6 := pack_split h5 err5
  have h7 := pack_split h6 err6
  have h8 := pack_split h7 err7
  have h9 := pack_split h8 err8
  have h10 := pack_split h9 err9
  exact h10

end QCh
