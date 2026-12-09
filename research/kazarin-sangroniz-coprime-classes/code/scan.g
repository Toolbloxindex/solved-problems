# Replay via gap -q -b -A --quitonbreak code/scan.g <driver>
if LoadPackage("smallgrp") <> true then Error("SmallGrp is required"); fi;
SizeScreen([4096, 24]);
Print("VERSION,", GAPInfo.Version, ",", PackageInfo("smallgrp")[1].Version, "\n");

K := G -> NrConjugacyClasses(G);
Reset(GlobalMersenneTwister, 1444);
Reset(GlobalRandomSource, 1444);

FittingHeight := function(G)
    local height;
    height := 0;
    while Size(G) > 1 do
        G := FactorGroup(G, FittingSubgroup(G));
        height := height + 1;
    od;
    return height;
end;


# Reid's Theorem A applies if one factor's image in the quotient by
# the product of the two cores is normal. For the other pairs, compare
# exact character increments above each minimal normal subgroup.
LiftChecks := function(n, i, G, A, B, kG, kA, kB)
    local core, normals, N, side, partner, kSide, kPartner, left, right, failures;
    core := ClosureGroup(Core(G,A), Core(G,B));
    if IsNormal(G,ClosureGroup(core,A)) or IsNormal(G,ClosureGroup(core,B)) then
        return [0,0,0];
    fi;
    normals := MinimalNormalSubgroups(G);
    failures := 0;
    for N in normals do
        if IsSubgroup(A,N) then
            side := A; partner := B; kSide := kA; kPartner := kB;
        elif IsSubgroup(B,N) then
            side := B; partner := A; kSide := kB; kPartner := kA;
        else
            Error("minimal normal subgroup must be in one factor");
        fi;
        left := kG-K(FactorGroup(G,N));
        right := (kSide-K(FactorGroup(side,N)))*kPartner;
        if left > right then
            failures := failures+1;
            Print("LIFT_VIOLATION,",n,",",i,",",Size(side),",",Size(partner),",",
                  Size(N),",",Length(normals),",",left,",",right,"\n");
        fi;
    od;
    return [1,Length(normals),failures];
end;

# For each nontrivial coprime split, test one pair of Hall representatives.
# Hall conjugacy for soluble groups makes this exhaustive for the inequality.
ScanOrder := function(n)
    local start, total, splits, parts, primes, i, G, h, count, tested,
          equal, strict, best, bestId, kg, A, B, kA, kB, p, q, mine, lifting, bestSurvivor;
    start := Runtime();
    if not SmallGroupsAvailable(n) then
        Print("UNAVAILABLE,", n, "\n");
        return;
    fi;
    total := NumberSmallGroups(n);
    primes := Set(FactorsInt(n));
    splits := Filtered(Combinations(primes), p ->
        primes[1] in p and Length(p) < Length(primes));
    if IsEmpty(splits) then Error("scan requires an order with at least two primes"); fi;
    parts := List(splits, p -> [p, Difference(primes, p)]);
    count := 0; tested := 0; equal := 0; strict := 0;
    best := 0; bestId := 0; lifting := [0,0,0]; bestSurvivor := 0;
    for i in [1..total] do
        G := SmallGroup(n, i);
        if IsSolvableGroup(G) then
            h := FittingHeight(G);
            if h >= 3 then
                count := count + 1;
                kg := K(G);
                for mine in parts do
                    p := mine[1]; q := mine[2];
                    A := HallSubgroup(G, p); B := HallSubgroup(G, q);
                    if Size(A) * Size(B) <> n or Gcd(Size(A), Size(B)) <> 1 then
                        Error("invalid Hall pair");
                    fi;
                    if not IsNormal(G, A) and not IsNormal(G, B) then
                        tested := tested + 1;
                        kA := K(A); kB := K(B);
                        if not IsAbelian(A) and not IsAbelian(B) then
                            mine := LiftChecks(n,i,G,A,B,kg,kA,kB);
                            lifting := lifting+mine;
                            if mine[1] = 1 and kg/(kA*kB) > bestSurvivor then
                                bestSurvivor := kg/(kA*kB);
                                Print("SURVIVOR_RECORD,",n,",",i,",",p,",",h,",",Size(A),",",
                                      Size(B),",",kg,",",kA,",",kB,"\n");
                            fi;
                        fi;
                        if kg = kA * kB then equal := equal + 1; fi;
                        if kg > kA * kB then
                            strict := strict + 1;
                            Print("VIOLATION,", n, ",", i, ",", p, ",", kg, ",", kA, ",", kB, "\n");
                        fi;
                        if kg / (kA * kB) > best then
                            best := kg / (kA * kB); bestId := i;
                            Print("RECORD,", n, ",", i, ",", p, ",", h, ",", Size(A), ",",
                                Size(B), ",", kg, ",", kA, ",", kB, "\n");
                        fi;
                    fi;
                od;
            fi;
        fi;
    od;
    Print("ORDER,", n, ",", total, ",", count, ",", tested, ",", equal, ",",
          strict, ",", best, ",", bestId, ",", lifting[1], ",", lifting[2], ",",
          lifting[3], ",", bestSurvivor, ",", Runtime() - start, "\n");
end;

CheckPair := function(label, G, A, B)
    local start, classes;
    start := Runtime();
    if not IsSubgroup(G, A) or not IsSubgroup(G, B) or
        Gcd(Size(A), Size(B)) <> 1 or Size(A) * Size(B) <> Size(G) then
        Error("invalid coprime factorization");
    fi;
    classes := List([G, A, B], K);
    Print("PAIR,", label, ",", Size(G), ",", Size(A), ",", Size(B), ",",
          classes[1], ",", classes[2], ",", classes[3], ",", Runtime()-start, "\n");
end;

CommutingCentralizers := function(H)
    return SortedList(List(AsList(H), x ->
        Number(AsList(H), y -> x*y = y*x)));
end;

KFromProducts := function(H)
    return Sum(CommutingCentralizers(H))/Size(H);
end;

Reproduce := function(label, G, A, B, expected)
    local pair, classes;
    CheckPair(label, G, A, B);
    pair := Set(Cartesian(AsList(A), AsList(B)), ab -> ab[1]*ab[2]);
    if pair <> Set(AsList(G)) then Error("multiplication fails to give G"); fi;
    classes := List([G, A, B], KFromProducts);
    if classes <> expected or classes <> List([G, A, B], K) then
        Error("class count mismatch");
    fi;
    Print("DIRECT,", label, ",", classes, "\n");
end;
