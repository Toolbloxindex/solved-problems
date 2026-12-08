# Independent audit. Start from the SmallGroups library and assemble the
# central products as quotients of direct products with diagonal action.
# No input or routines from the draft's witness computation are used.
if LoadPackage("smallgrp") <> true then Error("SmallGrp is required"); fi;
SizeScreen([4096, 40]);;

FindQuaternionAction := function()
    local t, e, q, center, a, b, x, y;
    for t in AllSmallGroups(216) do
        e := SylowSubgroup(t, 3);
        if not IsNormal(t, e) then continue; fi;
        center := Centre(e);
        if Size(center) <> 3 or DerivedSubgroup(e) <> center
            or not ForAll(AsList(e), g -> g^3 = One(e)) then continue; fi;
        q := SylowSubgroup(t, 2);
        if Number(AsList(q), g -> Order(g) = 4) <> 6 then continue; fi;
        for a in Filtered(AsList(q), g -> Order(g) = 4) do
            for b in Filtered(AsList(q), g -> not g in Group(a)) do
                for x in Difference(AsList(e), AsList(center)) do
                    y := a*x*a^-1;
                    if Size(Group(x, y)) = 27 and
                        x*(a*y*a^-1) in center and
                        (x*y)^-1*(b*x*b^-1) in center and
                        (x*y^-1)^-1*(b*y*b^-1) in center then
                        return [t, e, center, a, b];
                    fi;
                od;
            od;
        od;
    od;
    Error("No quaternion matrix action found");
end;

BuildFactor := function(m, t, e, center, a, b)
    local d, embed, diagonal, c, centers, fiber, ker, proj, embE;
    if m = 1 then return [t, e, a, b]; fi;
    d := DirectProduct(List([1..m], _ -> t));
    embed := List([1..m], j -> Embedding(d, j));
    diagonal := List([a, b], x -> Product(List(embed, f -> Image(f, x))));
    c := First(AsList(center), x -> Order(x) = 3);
    centers := List(embed, f -> Image(f, c));
    embE := Group(Concatenation(List(embed, f -> List(GeneratorsOfGroup(e), x -> Image(f, x)))));
    fiber := Group(Concatenation(GeneratorsOfGroup(embE), diagonal));
    ker := Group(List([2..m], j -> centers[j]*centers[1]^-1));
    Assert(0, Size(ker) = 3^(m-1) and IsNormal(fiber, ker));
    proj := NaturalHomomorphismByNormalSubgroup(fiber, ker);
    return [Image(proj), Image(proj, embE), Image(proj, diagonal[1]), Image(proj, diagonal[2])];
end;

# Count exact supports of all ordered triples using the unnormalized character
# values. Correct for constant triples using Burnside's fixed-point term, then
# replace the one constant orbit with three extensions for each supported row.
SupportCounts := function(g, cols)
    local t, classes, pos, rows, exact, fixed, a, b, c, vals, mask, k, support, counts;
    t := CharacterTable(g);
    classes := ConjugacyClasses(t);
    pos := List(cols, x -> PositionProperty(classes, cls -> x in cls));
    Assert(0, not fail in pos and Length(Set(pos)) = 4);
    rows := List(Irr(t), r -> ValuesOfClassFunction(r){pos});
    Assert(0, Sum(Irr(t), r -> r[1]^2) = Size(g));
    exact := List([1..8], x -> 0);
    fixed := List([1..8], x -> 0);
    for a in rows do
        vals := List([2..4], k -> a[1]^2*a[k]);
        mask := Sum(Filtered([1..3], k -> vals[k] <> 0), k -> 2^(k-1));
        fixed[mask+1] := fixed[mask+1] + 1;
        for b in rows do
            for c in rows do
                vals := List([2..4], k -> a[k]*b[1]*c[1]+a[1]*b[k]*c[1]+a[1]*b[1]*c[k]);
                mask := Sum(Filtered([1..3], k -> vals[k] <> 0), k -> 2^(k-1));
                exact[mask+1] := exact[mask+1] + 1;
            od;
        od;
    od;
    exact := List([1..8], k -> (exact[k]-fixed[k])/3 + 3*fixed[k]);
    Assert(0, ForAll(exact, IsInt) and Sum(exact) = (Length(rows)^3-Length(rows))/3 + 3*Length(rows));
    support := mask -> Filtered([1..3], k -> RemInt(QuoInt(mask, 2^(k-1)), 2) = 1);
    counts := List([0..7], k -> Sum(Filtered([0..7], mask -> Intersection(support(k),support(mask)) <> []), mask -> exact[mask+1]));
    return [Length(rows), exact, counts];
end;

CheckFactor := function(m, base)
    local factor, t, e, a, b, q, cols, norm, globalCounts, localCounts, expected;
    factor := CallFuncList(BuildFactor, Concatenation([m], base));
    t := factor[1]; e := factor[2]; a := factor[3]; b := factor[4];
    q := Group(a,b); cols := [a^2, a, b, a*b];
    Assert(0, Size(e) = 3^(2*m+1) and Size(t) = 8*Size(e) and Size(q) = 8);
    Assert(0, Size(Centre(e)) = 3 and DerivedSubgroup(e) = Centre(e));
    Assert(0, ForAll(Difference(AsList(q), [One(q)]), u -> Centralizer(e,u) = Centre(e)));
    norm := Normalizer(t,q);
    Assert(0, norm = ClosureGroup(q,Centre(e)));
    globalCounts := SupportCounts(t, cols);
    localCounts := SupportCounts(norm, cols);
    Print("m=", m, " E=", Size(e), " T=", Size(t), " N=", Size(norm), " Sylows(T)=", Index(t,norm), "\n");
    Print("  G: ", globalCounts, "\n  H: ", localCounts, "\n");
    expected := [0,932,932,1040,932,1040,1040];
    Assert(0, localCounts[3] = Concatenation(expected,[1148]));
    if IsOddInt(m) then
        Assert(0, globalCounts[3] = Concatenation(expected,[1100]));
    else
        Assert(0, globalCounts[3] = localCounts[3]);
    fi;
end;

base := FindQuaternionAction();;
Print("SmallGroup(216) ID: ", IdGroup(base[1]), "\n");
for m in [1,2,3] do CheckFactor(m, base); od;
Print("COMPLETE independent character and parity check\n");
QUIT_GAP(0);
