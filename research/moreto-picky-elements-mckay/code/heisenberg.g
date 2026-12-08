# Heisenberg coordinates over F3 with the alternating determinant cocycle.
points := Tuples([0..2], 3);;
multiply := function(a,b)
    return [(a[1]+b[1]) mod 3, (a[2]+b[2]) mod 3,
            (a[3]+b[3]+2*(a[1]*b[2]-a[2]*b[1])) mod 3];
end;
translation := a -> PermList(List(points, b -> Position(points, multiply(b,a))));;
linear := m -> PermList(List(points, b -> Position(points,
    [(m[1][1]*b[1]+m[1][2]*b[2]) mod 3,
     (m[2][1]*b[1]+m[2][2]*b[2]) mod 3, b[3]])));;
ki := linear([[0,-1],[1,0]]);;
kj := linear([[1,1],[1,-1]]);;
q8 := Group(ki,kj);;
k := Group(translation([1,0,0]), translation([0,1,0]));;
g0 := ClosureGroup(k,q8);;
h0 := Normalizer(g0,q8);;
Assert(0, Size(k) = 27 and Size(q8) = 8 and Size(g0) = 216 and Size(h0) = 24);
Assert(0, IsNormal(g0,k) and Size(Centre(k)) = 3 and not IsAbelian(k));
cols := [ki^2,ki,kj,ki*kj];;
for x in Difference(AsList(q8), [One(q8)]) do
    Assert(0, Centralizer(k,x) = Centre(k));
od;
