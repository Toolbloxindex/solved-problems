# Explicit projective-line permutations, with the point at infinity last.
ProjectivePerm := function(field, f)
    local points;
    points := Concatenation(AsList(field), [infinity]);
    return PermList(List(points, x -> Position(points, f(x))));
end;

RunRankTwo := function(q)
    local field, alpha, p, translation, scale, frobenius, inversion,
          pgl, G, A, B, expected;
    field := GF(q);
    alpha := Z(q);
    p := Characteristic(field);
    translation := ProjectivePerm(field, function(x)
        if x=infinity then return infinity; fi;
        return x+One(field);
    end);
    scale := ProjectivePerm(field, function(x)
        if x=infinity then return infinity; fi;
        return x*alpha;
    end);
    frobenius := ProjectivePerm(field, function(x)
        if x=infinity then return infinity; fi;
        return x^p;
    end);
    inversion := ProjectivePerm(field, function(x)
        if x=infinity then return Zero(field); fi;
        if IsZero(x) then return infinity; fi;
        return Inverse(x);
    end);
    pgl := Group(translation,scale,inversion);
    G := Group(translation,scale,inversion,frobenius);
    if q=8 then
        A := SylowSubgroup(G,3);
        B := Stabilizer(pgl, q+1);
        expected := [1512,27,56];
    else
        A := Normalizer(pgl, SylowSubgroup(pgl,7));
        B := Group(translation,scale^2,frobenius);
        expected := [58968,56,1053];
    fi;
    if List([G,A,B],Size) <> expected then Error("wrong rank-two orders"); fi;
    CheckPair(Concatenation("PGammaL2-",String(q)),G,A,B);
end;

RunRankTwo(8);
RunRankTwo(27);
Print("DONE,rank-two\n");
QUIT;
