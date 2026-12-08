# Cross-check using GAP's built-in wreath tables for J wr S_3 and index-two Clifford theory.
Read("code/scan.g");;
Read("code/heisenberg.g");;
SizeScreen([4096, 40]);;

SymmetricWreathCounts := function(g, named)
    local tbl, classes, pos, params, targets, odd, rows, counts, subset, selected, f;
    tbl := CharacterTable(g);
    classes := ConjugacyClasses(g);
    pos := List(named, x -> PositionProperty(classes, c -> x in c));
    Assert(0, Length(Set(pos)) = 4 and not fail in pos);
    params := PartitionTuples(3, Length(classes));
    targets := List(pos{[2..4]}, i -> List([1..Length(classes)], function(j)
        if j = pos[1] then return [1,1]; fi;
        if j = i then return [1]; fi;
        return [];
    end));
    targets := List(targets, t -> Position(params,t));
    Assert(0, Length(Set(targets)) = 3 and not fail in targets);
    odd := Filtered([1..Length(params)], i -> IsEvenInt(Sum(params[i], Length)));
    rows := MatCharsWreathSymmetric(tbl,3);
    Assert(0, Length(rows) = Length(params) and Sum(rows, chi -> chi[1]^2) = 6*Size(g)^3);
    counts := [];
    for subset in [[1],[2],[3],[1,2],[1,3],[2,3],[1,2,3]] do
        selected := Filtered(rows, chi -> ForAny(targets{subset}, i -> chi[i] <> 0));
        # Sign-fixed irreducibles restrict to two. The others restrict in pairs.
        # The target columns do not split because the repeated z entries can be swapped.
        f := Number(selected, chi -> ForAll(odd, i -> chi[i] = 0));
        Add(counts, [Length(selected), f, (Length(selected)+3*f)/2]);
    od;
    PickyTrace(["S3_WREATH", Size(g), Length(rows), targets, counts, Runtime()]);
    return List(counts, c -> c[3]);
end;

expected := [932,932,932,1040,1040,1040];;
Assert(0, SymmetricWreathCounts(g0, cols) = Concatenation(expected,[1100]));
Assert(0, SymmetricWreathCounts(h0, cols) = Concatenation(expected,[1148]));
PickyTrace(["COMPLETE", "symmetric-wreath cross-check"]);
QUIT_GAP(0);
