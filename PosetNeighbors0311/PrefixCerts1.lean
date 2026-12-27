module

public import PosetNeighbors0311.PrefixCore

@[expose] public section

namespace PosetNeighbors0311

local notation "L" => PosTree.leaf
local notation "S" => PosTree.split
local notation "D" => OrderTree.done
local notation "B" => OrderTree.ofBranch

def row1P : List Nat := [0, 0, 0, 0]
def row1Z : List Nat := [969516, 1466621, 25426581, 36871515, 297061117, 390364244, 247840407, 0, 0, 0]
def row1Tree : OrderTree := (B [(B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])]), (B [(B [(D (S 2 L L))]), (B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])]), (B [(B [(D (S 1 L L))]), (B [(D L)])])]), (B [(B [(B [(D (S 2 L L))]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])])])
theorem row1_cert_ok : checkRowCert row1P RowMode.x (-1 : Int) row1Z row1Tree = true := rfl

def row2P : List Nat := [0, 0, 0, 1]
def row2Z : List Nat := [0, 7854935, 14228807, 30499228, 321771353, 340597061, 285048617, 0, 0, 0]
def row2Tree : OrderTree := (B [(B [(B [(B [(D (S 3 L L))]), (B [(D L)])]), (B [(B [(D (S 3 L L))]), (B [(D L)])]), (B [(B [(D (S 2 L L))]), (B [(D L)])])]), (B [(B [(B [(D (S 3 L L))]), (B [(D L)])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)])])])])
theorem row2_cert_ok : checkRowCert row2P RowMode.x (-1 : Int) row2Z row2Tree = true := rfl

def row3P : List Nat := [0, 0, 0, 2]
def row3Z : List Nat := [0, 0, 0, 83333, 833333, 0, 83333, 0, 0, 0]
def row3Tree : OrderTree := (B [(B [(B [(B [(D L)]), (B [(D (S 1 L L))])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])])])
theorem row3_cert_ok : checkRowCert row3P RowMode.x (-1 : Int) row3Z row3Tree = true := rfl

def row4P : List Nat := [0, 0, 0, 3]
def row4Z : List Nat := [0, 0, 0, 32328, 362069, 382184, 223420, 0, 0, 0]
def row4Tree : OrderTree := (B [(B [(B [(B [(D (S 1 L L))]), (B [(D (S 1 L L))])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)])]), (B [(B [(D L)])])])])
theorem row4_cert_ok : checkRowCert row4P RowMode.x (-1 : Int) row4Z row4Tree = true := rfl

def row5P : List Nat := [0, 1, 0, 0]
def row5Z : List Nat := [0, 0, 0, 40698, 0, 436047, 523256, 0, 0, 0]
def row5Tree : OrderTree := (B [(B [(B [(B [(D (S 3 L (S 2 L (S 3 L L))))]), (B [(D L)])]), (B [(B [(D (S 3 L L))]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D (S 3 L L))]), (B [(D L)])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)])])])])
theorem row5_cert_ok : checkRowCert row5P RowMode.x (-1 : Int) row5Z row5Tree = true := rfl

def row6P : List Nat := [0, 1, 0, 1]
def row6Z : List Nat := [0, 0, 0, 43509, 0, 495997, 460494, 0, 0, 0]
def row6Tree : OrderTree := (B [(B [(B [(B [(D (S 2 L (S 3 L L)))]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])])])])
theorem row6_cert_ok : checkRowCert row6P RowMode.x (-1 : Int) row6Z row6Tree = true := rfl

def row7P : List Nat := [0, 1, 0, 3]
def row7Z : List Nat := [0, 0, 0, 38462, 0, 576923, 384615, 0, 0, 0]
def row7Tree : OrderTree := (B [(B [(B [(B [(D (S 2 L (S 2 L L)))]), (B [(D (S 2 L L))])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)])])])])
theorem row7_cert_ok : checkRowCert row7P RowMode.x (-1 : Int) row7Z row7Tree = true := rfl

def row8P : List Nat := [0, 0, 1, 0]
def row8Z : List Nat := [0, 318274, 3266344, 36968210, 273065639, 304702440, 381679094, 0, 0, 0]
def row8Tree : OrderTree := (B [(B [(B [(B [(D (S 3 L (S 3 L (S 3 L L))))]), (B [(D L)])]), (B [(B [(D (S 3 L (S 3 L (S 3 L L))))]), (B [(D (S 2 L L))])]), (B [(B [(D (S 2 L (S 2 L (S 2 L (S 2 L (S 2 L L))))))]), (B [(D L)])])]), (B [(B [(B [(D (S 3 L (S 3 L (S 3 L L))))]), (B [(D L)])]), (B [(B [(D L)])])]), (B [(B [(B [(D (S 2 L (S 2 L (S 1 (S 2 L (S 2 L (S 2 L L))) (S 2 L (S 2 L (S 2 L L)))))))]), (B [(D L)])]), (B [(B [(D L)])])])])
theorem row8_cert_ok : checkRowCert row8P RowMode.x (-1 : Int) row8Z row8Tree = true := rfl

def row9P : List Nat := [0, 1, 1, 0]
def row9Z : List Nat := [0, 5652866, 5652866, 61923899, 0, 401546418, 525223951, 0, 0, 0]
def row9Tree : OrderTree := (B [(B [(B [(B [(D (S 2 (S 3 L (S 3 L L)) (S 3 L (S 3 L L))))]), (B [(D (S 2 L L))])]), (B [(B [(D (S 3 L (S 3 L L)))]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])])])])
theorem row9_cert_ok : checkRowCert row9P RowMode.x (-1 : Int) row9Z row9Tree = true := rfl

def row10P : List Nat := [0, 1, 3, 0]
def row10Z : List Nat := [0, 0, 0, 76923, 0, 0, 923077, 0, 0, 0]
def row10Tree : OrderTree := (B [(B [(B [(B [(D (S 3 L (S 3 L (S 3 L (S 3 L L)))))]), (B [(D L)])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)])])])])
theorem row10_cert_ok : checkRowCert row10P RowMode.x (-1 : Int) row10Z row10Tree = true := rfl

def row11P : List Nat := [0, 0, 1, 1]
def row11Z : List Nat := [0, 0, 0, 0, 0, 384000, 529600, 0, 0, 0, 86400]
def row11Tree : OrderTree := (B [(B [(B [(B [(D (S 3 L L))]), (B [(D L)])]), (B [(B [(D (S 3 L L))]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D (S 3 L L))]), (B [(D L)])])])])
theorem row11_cert_ok : checkRowCert row11P RowMode.m (-1 : Int) row11Z row11Tree = true := rfl

def row12P : List Nat := [0, 0, 1, 2]
def row12Z : List Nat := [0, 0, 0, 0, 0, 0, 0, 606061, 0, 0, 393939]
def row12Tree : OrderTree := (B [(B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)])])])])
theorem row12_cert_ok : checkRowCert row12P RowMode.m (-1 : Int) row12Z row12Tree = true := rfl

def row13P : List Nat := [0, 0, 1, 3]
def row13Z : List Nat := [0, 0, 0, 0, 0, 0, 0, 622222, 0, 0, 377778]
def row13Tree : OrderTree := (B [(B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])])])])
theorem row13_cert_ok : checkRowCert row13P RowMode.m (-1 : Int) row13Z row13Tree = true := rfl

def row14P : List Nat := [0, 1, 1, 1]
def row14Z : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 263158, 350877, 385965]
def row14Tree : OrderTree := (B [(B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])])])
theorem row14_cert_ok : checkRowCert row14P RowMode.m (-1 : Int) row14Z row14Tree = true := rfl

def row15P : List Nat := [0, 1, 1, 3]
def row15Z : List Nat := [0, 0, 0, 0, 0, 427686571, 494904156, 0, 0, 2668680, 74740594]
def row15Tree : OrderTree := (B [(B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)])])])])
theorem row15_cert_ok : checkRowCert row15P RowMode.m (-1 : Int) row15Z row15Tree = true := rfl

def row16P : List Nat := [0, 1, 3, 1]
def row16Z : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 468750, 531250]
def row16Tree : OrderTree := (B [(B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)])])])])
theorem row16_cert_ok : checkRowCert row16P RowMode.m (-1 : Int) row16Z row16Tree = true := rfl

def row17P : List Nat := [0, 1, 3, 3]
def row17Z : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 461538, 538462]
def row17Tree : OrderTree := (B [(B [(B [(B [(D L)]), (B [(D L)])])])])
theorem row17_cert_ok : checkRowCert row17P RowMode.m (-1 : Int) row17Z row17Tree = true := rfl

def row18P : List Nat := [0, 0, 1, 2]
def row18Z : List Nat := [0, 0, 0, 66667, 933333, 0, 0, 0, 0, 0]
def row18Tree : OrderTree := (B [(B [(B [(B [(D (S 0 L (S 0 L L)))]), (B [(D (S 0 L (S 0 L (S 0 L L))))])]), (B [(B [(D (S 0 (S 1 L (S 1 L L)) (S 0 (S 1 L L) L)))])])]), (B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)])])])])
theorem row18_cert_ok : checkRowCert row18P RowMode.x (0 : Int) row18Z row18Tree = true := rfl

def row19P : List Nat := [0, 0, 1, 3]
def row19Z : List Nat := [0, 0, 0, 0, 930233, 0, 0, 0, 0, 0, 69767]
def row19Tree : OrderTree := (B [(B [(B [(B [(D (S 0 L L))]), (B [(D (S 0 L (S 0 L L)))])]), (B [(B [(D (S 0 (S 1 L L) L))])])]), (B [(B [(B [(D L)]), (B [(D L)])])])])
theorem row19_cert_ok : checkRowCert row19P RowMode.h (0 : Int) row19Z row19Tree = true := rfl

def row20P : List Nat := [0, 0, 1, 5]
def row20Z : List Nat := [0, 0, 0, 26316, 505848, 467836, 0, 0, 0, 0]
def row20Tree : OrderTree := (B [(B [(B [(B [(D (S 1 L (S 0 L (S 1 L L))))])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D (S 1 L L))])])])])
theorem row20_cert_ok : checkRowCert row20P RowMode.x (0 : Int) row20Z row20Tree = true := rfl

def row21P : List Nat := [0, 0, 1, 7]
def row21Z : List Nat := [0, 0, 0, 0, 509259, 462963, 0, 0, 0, 0, 27778]
def row21Tree : OrderTree := (B [(B [(B [(B [(D (S 0 L L))])]), (B [(B [(D L)])])]), (B [(B [(B [(D L)])])])])
theorem row21_cert_ok : checkRowCert row21P RowMode.h (0 : Int) row21Z row21Tree = true := rfl

def row22P : List Nat := [0, 0, 1, 1, 1]
def row22Z : List Nat := [0, 306807, 2792471, 306807, 51758843, 0, 198011239, 264782891, 482040942, 0, 0, 0, 0]
def row22Tree : OrderTree := (B [(B [(B [(B [(B [(D (S 3 L (S 3 (S 2 L L) L)))]), (B [(D L)])]), (B [(B [(D (S 3 (S 2 L L) (S 3 L L)))]), (B [(D (S 2 L (S 2 L L)))])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D (S 3 L (S 3 (S 2 L L) L)))]), (B [(D L)])]), (B [(B [(D (S 3 L (S 3 L L)))]), (B [(D (S 2 L L))])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D (S 3 (S 2 L L) (S 3 L L)))]), (B [(D (S 2 (S 1 L (S 1 L L)) (S 1 (S 2 L L) L)))])]), (B [(B [(D (S 3 L (S 3 L L)))]), (B [(D (S 2 L L))])]), (B [(B [(D (S 1 L (S 1 L (S 2 L L))))]), (B [(D (S 1 L L))])])]), (B [(B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])])]), (B [(B [(B [(B [(D (S 3 L (S 3 (S 2 L L) L)))]), (B [(D L)])]), (B [(B [(D (S 3 (S 2 L L) (S 3 L L)))]), (B [(D (S 2 L (S 2 L L)))])]), (B [(B [(D L)]), (B [(D L)])])])])])
theorem row22_cert_ok : checkRowCert row22P RowMode.x (0 : Int) row22Z row22Tree = true := rfl

def row23P : List Nat := [0, 0, 1, 1, 2]
def row23Z : List Nat := [0, 0, 203236, 5378979, 17398957, 379795985, 238820222, 224526786, 133875835, 0, 0, 0, 0]
def row23Tree : OrderTree := (B [(B [(B [(B [(B [(D (S 0 (S 2 (S 3 L L) (S 2 (S 3 L (S 3 L L)) (S 3 L L))) (S 3 (S 2 L (S 2 L L)) (S 2 L L))))]), (B [(D (S 0 (S 2 L (S 2 L L)) (S 2 L (S 2 L L))))])]), (B [(B [(D (S 3 L L))]), (B [(D L)])]), (B [(B [(D (S 0 L (S 3 L (S 2 L (S 0 L L)))))]), (B [(D L)])])]), (B [(B [(B [(D (S 1 (S 3 (S 0 (S 2 L (S 2 L L)) (S 2 L (S 2 L L))) (S 2 L (S 2 (S 3 L L) L))) (S 3 L L)))]), (B [(D (S 1 (S 0 (S 2 L (S 2 L L)) (S 2 L (S 2 L L))) L))])]), (B [(B [(D (S 1 (S 3 (S 2 L L) L) (S 2 (S 3 L L) L)))])])]), (B [(B [(B [(D (S 3 L L))]), (B [(D (S 1 L (S 1 L (S 1 L (S 1 L L)))))])]), (B [(B [(D (S 3 (S 2 L L) L))])])])]), (B [(B [(B [(B [(D (S 2 (S 3 L L) (S 2 (S 3 L (S 3 L L)) (S 3 L L))))]), (B [(D (S 2 L (S 2 L L)))])]), (B [(B [(D (S 3 L L))]), (B [(D L)])]), (B [(B [(D L)]), (B [(D L)])])]), (B [(B [(B [(D L)]), (B [(D L)])])])])])
theorem row23_cert_ok : checkRowCert row23P RowMode.x (0 : Int) row23Z row23Tree = true := rfl

end PosetNeighbors0311
