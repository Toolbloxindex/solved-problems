# Exact arithmetic uses GAP's cyclotomic field operations.
if LoadPackage("smallgrp") <> true or LoadPackage("ctbllib") <> true then
    Error("This replay needs SmallGrp and CTblLib");
fi;
SizeScreen([4096, 32]);;

Print("VERSIONS\t", GAPInfo.Version, "\t",
      PackageInfo("smallgrp")[1].Version, "\t", PackageInfo("ctbllib")[1].Version, "\n");

AuditTable := function(table, rows, sizes)
    local n, k, i, j, expected;
    n := Size(table);
    k := Length(sizes);
    if Length(rows) <> k or sizes[1] <> 1 or Sum(sizes) <> n then
        Error("Invalid character table dimensions or class sizes");
    fi;
    for i in [1..k] do
        if not IsPosInt(rows[i][1]) or Length(rows[i]) <> k then
            Error("Invalid character row");
        fi;
        for j in [1..i] do
            expected := 0;
            if i = j then
                expected := n;
            fi;
            if Sum([1..k], c -> sizes[c] * rows[i][c] * ComplexConjugate(rows[j][c])) <> expected then
                Error("Row orthogonality failed");
            fi;
        od;
    od;
    for i in [1..k] do
        for j in [1..i] do
            if i = j then
                if Sum(rows, row -> row[i] * ComplexConjugate(row[j])) <> n / sizes[i] then
                    Error("Column norm failed");
                fi;
            elif Sum(rows, row -> row[i] * ComplexConjugate(row[j])) <> 0 then
                Error("Column orthogonality failed");
            fi;
        od;
    od;
end;;

# d < e, distinct degrees. Belonogov (2005), Proposition 1.2(6),
# Theorem 2.1, Theorem 3.1, plus degree and sum-of-squares constraints.
Admissible := function(n, d, e)
    local t, r, s;
    t := Gcd(d, e);
    if t = 1 or n mod 2 <> 0 or n mod d <> 0 or n mod e <> 0 or d^2 + e^2 >= n then
        return false;
    fi;
    r := d / t;
    s := e / t;
    return n mod (r^2 + s^2) = 0;
end;;

BadPrimes := function(d, e)
    local t, delta;
    t := Gcd(d, e);
    delta := (d / t)^2 + (e / t)^2;
    return Filtered(Set(FactorsInt(delta)), IsOddInt);
end;;

AdmissibleWithDefect := function(n, d, e)
    return Admissible(n, d, e) and ForAll(BadPrimes(d,e), p -> n mod p^2 = 0);
end;;

AllowedOrders := function(n, mode)
    local deg;
    if n mod 2 <> 0 or not ForAny(Set(FactorsInt(n)), p -> p mod 4 = 1) then
        return false;
    fi;
    deg := Filtered(DivisorsInt(n), d -> d > 1 and d^2 < n);
    if mode = "defect" then
        return ForAny(Combinations(deg, 2), pair -> AdmissibleWithDefect(n, pair[1], pair[2]));
    fi;
    return ForAny(Combinations(deg, 2), pair -> Admissible(n, pair[1], pair[2]));
end;;

EligiblePrimeSets := function(n)
    local deg, pairs;
    deg := Filtered(DivisorsInt(n), d -> d > 1 and d^2 < n);
    pairs := Filtered(Combinations(deg, 2), pair -> AdmissibleWithDefect(n, pair[1], pair[2]));
    return Set(List(pairs, pair -> BadPrimes(pair[1], pair[2])));
end;;

# Per-group pruning uses both local obstructions in RESULT.md.
AllowedGroup := function(g, primeSets)
    local bad, p, primes, h;
    bad := [];
    primes := Set(FactorsInt(Size(g)));
    for p in Union(primeSets) do
        if IsCyclic(SylowSubgroup(g, p)) then
            Add(bad, p);
        elif IsSolvableGroup(g) then
            h := HallSubgroup(g, Difference(primes, [p]));
            if h <> fail and IsNormal(g, h) then
                Add(bad, p);
            fi;
        fi;
    od;
    return ForAny(primeSets, candidates -> Intersection(candidates, bad) = []);
end;;

# Return the identity-side classes (omitting common zeros), or fail.
IdentitySide := function(a, b)
    local d, e, c, plus;
    d := a[1]; e := b[1];
    plus := [];
    for c in [1..Length(a)] do
        if a[c] = 0 and b[c] = 0 then
            continue;
        elif e * a[c] = d * b[c] then
            Add(plus, c);
        elif d * a[c] <> -e * b[c] then
            return fail;
        fi;
    od;
    return plus;
end;;

CheckPair := function(a, b, plus, sizes, n)
    local quotients, alpha, beta, mass, c;
    quotients := [];
    for c in [1..Length(a)] do
        if (a[c] = 0) <> (b[c] = 0) then
            Error("Unequal support");
        elif b[c] <> 0 then
            AddSet(quotients, a[c] / b[c]);
        fi;
    od;
    alpha := a[1] / b[1];
    beta := -1 / alpha;
    mass := Sum(plus, c -> sizes[c] * b[c] * ComplexConjugate(b[c])) / n;
    if quotients <> Set([alpha, beta]) or alpha * ComplexConjugate(beta) <> -1
       or mass <> 1 / (1 + alpha^2) then
        Error("Pair failed independent quotient or mass check");
    fi;
    return mass;
end;;

Scan := function(table, label, mode)
    local rows, sizes, n, degrees, buckets, pair, jobs, a, b, i, j, plus, mass,
          comparisons, hits, audited, reference, c, ratios, rowDegrees;
    n := Size(table);
    rows := List(Irr(table), ValuesOfClassFunction);
    sizes := SizesConjugacyClasses(table);
    if Length(rows) <> Length(sizes) or Sum(sizes) <> n or sizes[1] <> 1
       or not ForAll(rows, row -> Length(row) = Length(sizes) and IsPosInt(row[1])) then
        Error("Invalid table shape");
    fi;
    comparisons := 0;
    hits := 0;
    audited := mode = "control";
    if audited then
        AuditTable(table, rows, sizes);
        Print("CONTROL\t", label, "\t", n, "\t", sizes, "\t", List(rows, row -> row[1]), "\n");
        for i in [1..Length(rows)] do
            Print("ROW\t", label, "\t", i, "\t", rows[i], "\n");
        od;
    fi;
    rowDegrees := List(rows, row -> row[1]);
    degrees := Set(rowDegrees);
    buckets := List(degrees, d -> Positions(rowDegrees, d));
    jobs := [];
    for pair in Combinations([1..Length(degrees)], 2) do
        if (mode = "filtered" and Admissible(n, degrees[pair[1]], degrees[pair[2]]))
           or (mode = "defect" and AdmissibleWithDefect(n, degrees[pair[1]], degrees[pair[2]]))
           or mode in ["unfiltered", "control"] then
            Add(jobs, [pair[1], pair[2]]);
        fi;
    od;
    if mode = "control" then
        Append(jobs, List([1..Length(degrees)], j -> [j,j]));
    fi;
    for pair in jobs do
        for i in buckets[pair[1]] do
            for j in buckets[pair[2]] do
                if pair[1] = pair[2] and i >= j then
                    continue;
                fi;
                comparisons := comparisons + 1;
                a := rows[i]; b := rows[j];
                plus := IdentitySide(a, b);
                if mode = "control" then
                    # An independent definition-level oracle on every pair.
                    reference := ForAll([1..Length(a)], c -> (a[c]=0)=(b[c]=0));
                    if reference then
                        ratios := Set(List(Filtered([1..Length(a)], c -> b[c] <> 0), c -> a[c]/b[c]));
                        reference := Length(ratios) = 2;
                    fi;
                    if reference <> (plus <> fail) then
                        Error("Disagreement with definition-level control");
                    fi;
                fi;
                if plus = fail then
                    continue;
                fi;
                if not audited then
                    AuditTable(table, rows, sizes);
                    audited := true;
                fi;
                mass := CheckPair(a, b, plus, sizes, n);
                hits := hits + 1;
                Print("HIT\t", label, "\t", i, "\t", j, "\t", a[1], "\t", b[1],
                      "\t", plus, "\t", mass, "\n");
                if mode <> "control" then
                    Print("WITNESS\t", label, "\t", sizes, "\t", a, "\t", b, "\n");
                fi;
            od;
        od;
    od;
    return [Length(sizes), comparisons, hits];
end;;

RunControls := function()
    local items, item, result;
    items := [
        ["S4", SymmetricGroup(4)], ["S5", SymmetricGroup(5)],
        ["PSL2(7)", PSL(2,7)], ["A6", AlternatingGroup(6)], ["SL2(3)", SL(2,3)],
        ["S4-library", "S4"], ["S5-library", "S5"], ["PSL2(7)-library", "L2(7)"],
        ["A6-library", "A6"], ["SL2(3)-library", "2.L2(3)"]
    ];
    for item in items do
        result := Scan(CharacterTable(item[2]), item[1], "control");
        Print("CONTROL_TOTAL\t", item[1], "\t", result[1], "\t", result[2], "\t", result[3], "\n");
    od;
end;;

SmallTable := function(g, label)
    local table, attempt, breakSetting;
    table := CharacterTable(g);
    breakSetting := BreakOnError;
    BreakOnError := false;
    attempt := CALL_WITH_CATCH(Irr, [table]);
    BreakOnError := breakSetting;
    if not attempt[1] then
        Print("DIXON\t", label, "\n");
        SetIrr(table, IrrDixonSchneider(g));
        AuditTable(table, List(Irr(table), ValuesOfClassFunction), SizesConjugacyClasses(table));
    fi;
    return table;
end;;

ScanGroupBatch := function(n, first, last, mode)
    local tick, totals, skipped, primeSets, i, label, g, result;
    tick := Runtime();
    totals := [0,0,0,0];
    skipped := 0;
    if mode = "defect" then
        primeSets := EligiblePrimeSets(n);
    fi;
    for i in [first..last] do
        label := Concatenation(String(n),".",String(i));
        g := SmallGroup(n,i);
        if mode = "defect" and not AllowedGroup(g, primeSets) then
            skipped := skipped + 1;
            continue;
        fi;
        result := Scan(SmallTable(g, label), label, mode);
        totals := [totals[1]+result[1], totals[2]+result[2], totals[3]+result[3],
                   Maximum(totals[4],result[1])];
    od;
    return Concatenation(totals, [Runtime()-tick, skipped]);
end;;

RunSmallPart := function(n, first, last)
    local r;
    if not AllowedOrders(n, "defect") or first < 1 or first > last
       or last > NumberSmallGroups(n) then
        Error("Invalid SmallGroups part");
    fi;
    r := ScanGroupBatch(n, first, last, "defect");
    Print("SMALL_PART\t", n, "\t", first, "\t", last, "\t", r[1], "\t", r[2],
          "\t", r[3], "\t", r[4], "\t", r[5], "\t", r[6], "\n");
end;;

RunSmall := function(lo, hi, mode, limit)
    local n, count, totals;
    for n in [lo..hi] do
        if mode in ["filtered", "defect"] and not AllowedOrders(n, mode) then
            count := -1;
            if SmallGroupsAvailable(n) then
                count := NumberSmallGroups(n);
            fi;
            Print("SMALL_SKIP\t", n, "\t", count, "\n");
            continue;
        fi;
        if not SmallGroupsAvailable(n) then
            Print("SMALL_UNAVAILABLE\t", n, "\n");
            continue;
        fi;
        count := NumberSmallGroups(n);
        if limit > 0 then
            count := Minimum(count, limit);
        fi;
        totals := ScanGroupBatch(n, 1, count, mode);
        Print("SMALL\t", n, "\t", count, "\t", totals[1], "\t", totals[2],
              "\t", totals[3], "\t", totals[4], "\t", totals[5], "\t", totals[6], "\n");
    od;
end;;

RunLibrary := function()
    local names, name, table, result, tick;
    names := Set(AllCharacterTableNames());
    Print("LIBRARY_TOTAL\t", Length(names), "\n");
    for name in names do
        tick := Runtime();
        table := CharacterTable(name);
        if table = fail then
            Error("Listed character table unavailable: ", name);
        fi;
        result := Scan(table, name, "filtered");
        Print("LIBRARY\t", name, "\t", Size(table), "\t", result[1], "\t",
              result[2], "\t", result[3], "\t", Runtime()-tick, "\n");
    od;
end;;
