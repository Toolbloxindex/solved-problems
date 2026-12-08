# GAP exact character-support probe for Moretó, Conjectures 2.4 and 2.5(1),(3).
# Start from the campaign directory. See REPORT.md for the two counting identities.

if LoadPackage("transgrp") <> true then Error("TransGrp is required"); fi;
PickyTrace := function(fields)
    Print("TRACE ");
    Print(JoinStringsWithSeparator(List(fields, String), "\t"), "\n");
end;

PPart := function(n, p)
    local part;
    part := 1;
    while n mod p = 0 do
        n := n / p;
        part := part * p;
    od;
    return part;
end;

PickySupport := function(irr, positions, p)
    return List(irr, chi -> [List(positions, i -> chi[i] <> 0), PPart(chi[1], p)]);
end;

PickyNonzero := signature -> true in signature[1];

PickyCheck := function(label, g, p, logCase, direct, skipKnown)
    local syl, h, hclasses, candidate, buckets, bucket, i, x, hits, count,
          posH, reps, centralizers, gclasses, posG, rowsG, rowsH, masksG, masksH,
          checks, mode, sylows, passed, passedDegree, union, sample, colsG, colsH;
    syl := SylowSubgroup(g, p);
    if skipKnown and IsNormal(g, syl) then return ["normal", 0, true, true]; fi;
    if skipKnown and IsAbelian(syl) then return ["abelian", 0, true, true]; fi;
    h := Normalizer(g, syl);
    hclasses := ConjugacyClasses(h);
    candidate := Filtered([1..Length(hclasses)], i -> Representative(hclasses[i]) in syl);
    buckets := [];
    for i in candidate do
        x := Representative(hclasses[i]);
        bucket := First(buckets, b -> IsConjugate(g, b[1], x));
        if bucket = fail then
            Add(buckets, [x, [i], Size(hclasses[i])]);
        else
            Add(bucket[2], i);
            bucket[3] := bucket[3] + Size(hclasses[i]);
        fi;
    od;
    posH := [];
    centralizers := [];
    hits := [];
    if direct then sylows := AsList(ConjugacyClassSubgroups(g, syl)); fi;
    for bucket in buckets do
        x := bucket[1];
        count := Size(Centralizer(g, x)) * bucket[3] / Size(h);
        if not IsPosInt(count) then Error("invalid Sylow incidence count"); fi;
        if direct and count <> Number(sylows, q -> x in q) then
            Error("Sylow incidence formula does not match explicit enumeration");
        fi;
        if count = 1 then
            if Length(bucket[2]) <> 1 then Error("picky fusion failure"); fi;
            Add(posH, bucket[2][1]);
            Add(centralizers, Size(Centralizer(g, x)));
            Add(hits, bucket[3]);
        fi;
    od;
    reps := List(posH, i -> Representative(hclasses[i]));
    checks := 2^Length(reps);
    masksG := [];
    masksH := [];
    passed := true;
    passedDegree := true;
    sample := [0, 0];
    mode := "empty";
    if not IsEmpty(reps) then
        gclasses := ConjugacyClasses(g);
        posG := List(reps, x -> PositionProperty(gclasses, c -> x in c));
        if fail in posG then Error("missing ambient class"); fi;
        rowsG := Filtered(PickySupport(Irr(g), posG, p), PickyNonzero);
        rowsH := Filtered(PickySupport(Irr(h), posH, p), PickyNonzero);
        masksG := Collected(List(rowsG, row -> row[1]));
        masksH := Collected(List(rowsH, row -> row[1]));
        passed := masksG = masksH;
        passedDegree := Collected(rowsG) = Collected(rowsH);
        sample := [Length(rowsG), Length(rowsH)];
        mode := "support";
        if direct or not passed then
            # Independent subset loop for controls, and explicit witness for a mismatch.
            colsG := List(posG, i -> Set(Filtered([1..Length(Irr(g))], j -> Irr(g)[j][i] <> 0)));
            colsH := List(posH, i -> Set(Filtered([1..Length(Irr(h))], j -> Irr(h)[j][i] <> 0)));
            for union in Combinations([1..Length(reps)]) do
                if Size(Union(colsG{union})) <> Size(Union(colsH{union})) then
                    if passed then Error("subset loop and signatures disagree"); fi;
                    PickyTrace(["COUNTEREXAMPLE", label, p, union, reps{union},
                              Size(Union(colsG{union})), Size(Union(colsH{union}))]);
                    break;
                fi;
            od;
            if not passed and Size(Union(colsG{union})) = Size(Union(colsH{union})) then
                Error("signature mismatch yielded no subset witness");
            fi;
        fi;
    fi;
    if logCase or not passed or not passedDegree then
        PickyTrace(["CASE", label, Size(g), p, Size(syl), Size(h), Size(g)/Size(h),
            Sum(hits), checks, hits, centralizers, sample, passed, passedDegree, mode]);
        PickyTrace(["SUPPORT", label, p, masksG, masksH]);
        if direct and not IsEmpty(reps) then
            PickyTrace(["CONTROL", label, p, reps, Collected(rowsG), Collected(rowsH),
                List(Irr(g), chi -> [chi[1], chi{posG}]), List(Irr(h), chi -> [chi[1], chi{posH}])]);
        fi;
    fi;
    return [mode, checks, passed, passedDegree];
end;

PickyGroup := function(label, g, logCase, skipKnown)
    return List(Set(FactorsInt(Size(g))), p -> PickyCheck(label, g, p, logCase, false, skipKnown));
end;

PickySmallOrder := function(n, first, last)
    local before, counts, id, result, statuses, kind, i;
    before := Runtime();
    statuses := ["normal", "abelian", "empty", "support"];
    counts := [0, 0, 0, 0, 0, 0, 0];
    for id in [first..last] do
        for result in PickyGroup(Concatenation("SmallGroup", String([n,id])), SmallGroup(n,id), false, true) do
            kind := Position(statuses, result[1]);
            counts[kind] := counts[kind] + 1;
            counts[5] := counts[5] + result[2];
            for i in [3,4] do
                if not result[i] then counts[i+3] := counts[i+3] + 1; fi;
            od;
        od;
    od;
    PickyTrace(["ORDER", n, first, last, counts, Runtime()-before]);
end;

# Normal and abelian Sylow cases can be discharged without a character table.
PickySymAlt := function(lo, hi)
    local n, before;
    for n in [lo..hi] do
        before := Runtime();
        PickyGroup(Concatenation("S", String(n)), SymmetricGroup(n), true, false);
        PickyGroup(Concatenation("A", String(n)), AlternatingGroup(n), true, false);
        PickyTrace(["DEGREE_MS", n, Runtime()-before]);
    od;
end;
