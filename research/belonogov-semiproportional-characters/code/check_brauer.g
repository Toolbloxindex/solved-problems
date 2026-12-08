# Replay small modular fixtures and time decomposition matrix extraction.
CheckBrauerFixture := function(name, p, expected)
    local tick, ordinary, brauer, rows, modular, degrees, fusion, d, i, j, c,
          compared, hits, largest, differences, plus;
    tick := Runtime();
    ordinary := CharacterTable(name);
    brauer := BrauerTable(ordinary, p);
    if brauer = fail then
        Error("Missing Brauer fixture ", name, " in characteristic ", p);
    fi;
    rows := List(Irr(ordinary), ValuesOfClassFunction);
    modular := List(Irr(brauer), ValuesOfClassFunction);
    degrees := List(rows, row -> row[1]);
    fusion := GetFusionMap(brauer, ordinary);
    d := DecompositionMatrix(brauer);
    if Length(d) <> Length(rows) or Length(fusion) <> Length(modular[1]) then
        Error("Unexpected decomposition matrix or fusion shape");
    fi;
    for i in [1..Length(rows)] do
        for c in [1..Length(fusion)] do
            if rows[i][fusion[c]] <> Sum([1..Length(modular)], j -> d[i][j]*modular[j][c]) then
                Error("Brauer expansion failed");
            fi;
        od;
    od;
    largest := Maximum(List(d, Maximum));
    if Size(ordinary) mod p^2 <> 0 and largest <> 1 then
        Error("Cyclic-defect fixture has an entry outside {0,1}");
    fi;
    compared := 0;
    hits := 0;
    for i in [1..Length(rows)] do
        for j in [i+1..Length(rows)] do
            plus := IdentitySide(rows[i], rows[j]);
            if plus = fail then
                continue;
            fi;
            hits := hits + 1;
            if degrees[i] <> degrees[j] then
                Error("Fixture contains a counterexample");
            fi;
            if p = 2 then
                differences := d[i] - d[j];
                if not ForAll(differences, x -> x mod 2 = 0) then
                    Error("Positive fixture fails the decomposition congruence");
                fi;
                compared := compared + 1;
            fi;
        od;
    od;
    if expected >= 0 and hits <> expected then
        Error("Incorrect Brauer fixture count");
    fi;
    Print("BRAUER\t", name, "\t", p, "\t", Length(rows), "\t", Length(modular),
          "\t", largest, "\t", hits, "\t", compared, "\t", Runtime()-tick, "\n");
end;;

CheckBrauerFixture("S4", 2, 2);
CheckBrauerFixture("S5", 2, 3);
CheckBrauerFixture("A6", 5, 0);
CheckBrauerFixture("A10", 5, 0);
QUIT;
