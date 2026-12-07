SizeScreen([4096, 40]);;
# GAP conventions here use row actions. The semidirect product is written
# (q,v) = q v, and t^-1 (q,v) t = (sigma(q),v*T).
Read(".scratch/fixtures.g");;

NormCount := function(group, phi, n)
    local x, y, product, exponent, count;
    count := 0;
    for x in group do
        y := x;
        product := One(group);
        for exponent in [1..n] do
            product := product * y;
            y := phi(y);
        od;
        if product = One(group) then count := count + 1; fi;
    od;
    return count;
end;;

Run := function(case)
    local name, n, p, m, mats, t, perm, direct, d, one, powers, start, q,
          qlist, norm, action, j, qpower, sigma, row, denom, count, rank,
          hist, startDirect, vectors, v, w, exponent, uq, uv, nextq, qmat,
          directCount, indices, expected, fibreCounts, fibreIndex;
    name := case[1]; n := case[2]; p := case[3]; m := case[4];
    mats := List(case[5], mat -> mat * One(GF(p)));
    t := case[6] * One(GF(p)); perm := case[7]; direct := case[8];
    if Length(case) = 9 then
        mats := List([1..Length(mats)], j -> mats[j]^case[9][j]);
        t := t^case[9][Length(case[9])];
    fi;
    d := Length(t); one := IdentityMat(d, GF(p));
    indices := [1..Length(mats)];
    if t^n <> one or ForAny(indices,
        j -> mats[j]^m <> one or t^-1 * mats[j] * t <> mats[perm[j]])
        or PermList(perm)^n <> ()
        or ForAny(mats, a -> ForAny(mats, b -> a * b <> b * a)) then
        Error("invalid action in ", name);
    fi;
    powers := List(mats, g -> List([0..m-1], j -> g^j));
    sigma := function(q)
        local result, j;
        result := 0 * q;
        for j in indices do result[perm[j]] := q[j]; od;
        return result;
    end;
    qmat := q -> Product(List(indices, j -> powers[j][q[j]+1]));
    start := Runtime();
    qlist := Tuples([0..m-1], Length(mats));
    denom := Length(qlist) * p^d;
    count := 0;
    hist := List([0..d+1], j -> 0);
    fibreCounts := [];
    for q in qlist do
        qpower := 0 * q;
        nextq := q;
        for j in [1..n] do
            qpower := qpower + nextq;
            nextq := sigma(nextq);
        od;
        expected := 0;
        if ForAny(qpower, k -> k mod m <> 0) then
            hist[d+2] := hist[d+2] + 1;
        else
            # Right conjugation by q*t^-1 on V is rho(q)*T^-1.
            action := qmat(q) * t^-1;
            norm := Sum([0..n-1], j -> action^j);
            rank := RankMat(norm);
            expected := p^(d-rank);
            count := count + expected;
            hist[rank+1] := hist[rank+1] + 1;
        fi;
        Add(fibreCounts, expected);
    od;
    Print("rank,", name, ",", n, ",", p, ",", d, ",", Length(qlist),
          ",", denom, ",", count, ",", Runtime()-start, ",",
          JoinStringsWithSeparator(List(hist, String), ":"), "\n");
    if direct = 2 then
        # Independent direct norm loop. Multiply all n images, without the
        # conjugation-power shortcut or rank. Check each quotient fibre.
        startDirect := Runtime();
        vectors := Tuples(AsList(GF(p)), d);
        directCount := 0;
        for fibreIndex in [1..Length(qlist)] do
            q := qlist[fibreIndex];
            row := 0;
            for v in vectors do
                uq := 0*q; uv := 0*v; nextq := q; w := v;
                for exponent in [1..n] do
                    uv := uv * qmat(nextq) + w;
                    uq := List(uq + nextq, k -> k mod m);
                    nextq := sigma(nextq);
                    w := w * t;
                od;
                if uq=0*q and uv=0*v then row := row+1; fi;
            od;
            directCount := directCount + row;
            if row <> fibreCounts[fibreIndex] then
                Error("direct fibre mismatch in ", name, ":", q);
            fi;
        od;
        if directCount <> count then
            Error("aggregate mismatch in ", name, ":", directCount, " vs ", count);
        fi;
        Print("direct,", name, ",", denom, ",", directCount, ",",
              Runtime()-startDirect, "\n");
    fi;
end;;

Print("GAP,", GAPInfo.Version, "\n");;
for fixture in fixtures do Run(fixture); od;

s4 := SymmetricGroup(4);;
v4 := DerivedSubgroup(DerivedSubgroup(s4));;
q4 := FactorGroup(s4,v4);;
Print("obstruction,S4,", Size(s4), ",", NormCount(s4, x->x, 6), ",",
      Size(v4), ",", NormCount(v4,x->x,6), ",", Size(q4), ",",
      NormCount(q4,x->x,6), "\n");;
QUIT_GAP(0);
