if LoadPackage("smallgrp") <> true then Error("SmallGrp unavailable"); fi;
SizeScreen([4096, 40]);

TopDegrees := function(g)
    local degrees;
    degrees := CharacterDegrees(g);
    if Sum(degrees, row -> row[1]^2 * row[2]) <> Size(g) then
        Error("degree multiplicities do not sum to the group order");
    fi;
    return Maximum(degrees);
end;

# Compute the order of the order-p socle of the common kernel.
# Linear twists already separate central elements outside the derived group.
SocleScan := function(g, p)
    local before, top, e, c, remaining, z, line, quotient, after, bad, tested;
    before := Runtime();
    top := TopDegrees(g);
    e := LogInt(top[1], p);
    if p^e <> top[1] then Error("unexpected character degree"); fi;
    c := Intersection(Centre(g), DerivedSubgroup(g));
    remaining := Set(Filtered(AsList(c), x -> Order(x) = p));
    bad := [];
    tested := 0;
    while not IsEmpty(remaining) do
        z := remaining[1];
        line := Subgroup(g, [z]);
        remaining := Difference(remaining, Set(AsList(line)));
        quotient := g / line;
        after := TopDegrees(quotient);
        if after[1] > top[1] or (after[1] = top[1] and after[2] > top[2]) then
            Error("quotient degree counts disagree with inflation");
        fi;
        if after = top then Add(bad, z); fi;
        tested := tested + 1;
    od;
    return rec(e := e, top_count := top[2], socle_order := 1 + (p-1)*Length(bad),
        tested := tested, witnesses := bad, ms := Runtime() - before);
end;

CheckControls := function()
    local pair, g, p, k, table, irr, degrees, top, full, cnt, cols, sizes, i, j, expected;
    for pair in [[8,3], [27,3], [27,4], [125,3]] do
        g := SmallGroup(pair);
        p := Factors(Size(g))[1];
        table := CharacterTable(g);
        irr := Irr(table);
        degrees := List(irr, DegreeOfCharacter);
        top := Filtered(irr, x -> DegreeOfCharacter(x) = Maximum(degrees));
        cnt := List(top, x -> Size(KernelOfCharacter(x)));
        full := Intersection(List(top, KernelOfCharacter));
        k := SocleScan(g,p);
        cols := Length(irr);
        sizes := SizesConjugacyClasses(table);
        if Sum(degrees, d -> d^2) <> Size(g) then Error("degree sum"); fi;
        for i in [1..cols] do
            for j in [1..cols] do
                expected := 0;
                if i = j then expected := Size(g); fi;
                if Sum([1..cols], l -> sizes[l]*irr[i][l]*ComplexConjugate(irr[j][l]))
                   <> expected then Error("row orthogonality"); fi;
            od;
        od;
        if k.top_count <> Length(top) or k.socle_order < 1
           or ((k.socle_order = 1) <> (Size(full) = 1)) then
            Error("two kernel methods disagree");
        fi;
        if (k.e <> 1 or cnt <> List([1..p-1], i -> 1)) then
            Error("faithful maximal degree control failed");
        fi;
        Print("control=", pair, " group=", StructureDescription(g), " exponent=", Exponent(g),
              " degrees=", Collected(degrees), " kernel_orders=", cnt,
              " intersection=", Size(full), " socle_order=", k.socle_order,
              " class_sizes=", sizes, "\n");
        for i in [1..cols] do Print("character ", i, " ", ValuesOfClassFunction(irr[i]), "\n"); od;
    od;
end;

ScanOrders := function(p, orders)
    local n, total, i, g, k;
    Print("# GAP ", GAPInfo.Version, ", SmallGrp ", PackageInfo("smallgrp")[1].Version, "\n");
    Print("# p,n,id,exponent_of_top_degree,top_multiplicity,socle_order,lines_checked,class,cpu_ms\n");
    for n in orders do
        if not SmallGroupsAvailable(p^n) then Error("catalogue order unavailable"); fi;
        total := NumberSmallGroups(p^n);
        Print("# start ", p, " ", n, " ", total, "\n");
        for i in [1..total] do
            g := SmallGroup(p^n, i);
            k := SocleScan(g, p);
            Print(p, ",", n, ",", i, ",", k.e, ",", k.top_count, ",", k.socle_order,
                  ",", k.tested, ",", NilpotencyClassOfGroup(g), ",", k.ms, "\n");
            if k.e < p and k.socle_order > 1 then
                Print("# COUNTEREXAMPLE ", [p^n,i], " ", k.witnesses, "\n");
            fi;
        od;
        Print("# complete ", p, " ", n, " ", total, "\n");
    od;
end;
