Read("code/check.g");

TableSocle := function(g, p)
    local tbl, irr, top, values, exact, fast;
    tbl := CharacterTable(g);
    irr := Irr(tbl);
    top := Maximum(List(irr, DegreeOfCharacter));
    values := Filtered(irr, chi -> DegreeOfCharacter(chi) = top);
    exact := Intersection(List(values, KernelOfCharacter));
    fast := SocleScan(g,p);
    if Length(values) <> fast.top_count or top <> p^fast.e
       or 1 + Number(AsList(Intersection(Centre(g),exact)), z -> Order(z)=p) <> fast.socle_order then
        Error("table and quotient approaches disagree");
    fi;
    return [top, Length(values), Size(exact), fast.socle_order];
end;

for pair in [[64,8], [243,28], [2187,386], [15625,636]] do
    g := SmallGroup(pair);
    p := Factors(Size(g))[1];
    Print("table ", pair, " [degree, multiplicity, intersection order, central socle order]=",
          TableSocle(g, p), "\n");
od;

# Three exponent-3 extraspecial factors with their central generators mapped
# to w1, w1-w2, w1-2w2, respectively.
extra := SmallGroup(27,3);;
P := DirectProduct(extra,extra,extra);;
z := List([1..3], i -> Image(Embedding(P,i), GeneratorsOfGroup(Centre(extra))[1]));;
G := P / Subgroup(P,[z[3]*z[1]*z[2]^-2]);;
actual := TableSocle(G, 3);;
if actual <> [27,2,3,3] then Error("boundary example failed"); fi;
Print("boundary example [order,class,exponent]=", [Size(G), NilpotencyClassOfGroup(G), Exponent(G)],
      " [degree,multiplicity,intersection order,socle order]=", actual, "\n");
QUIT_GAP(0);
