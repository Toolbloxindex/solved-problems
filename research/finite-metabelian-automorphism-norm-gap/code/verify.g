SizeScreen([4096, 40]);;
# Check the proof identities on ordinary permutation and pc groups.
Prefix := function(x, phi, n)
    local length, product, values;
    values := [x^0]; product := x^0;
    for length in [1..n] do
        product := product*x;
        Add(values, product);
        x := phi(x);
    od;
    return values;
end;;

Verify := function(name, group, phi, n)
    local derived, xs, norm, x, y, j, i, terms, continued,
          derivative, actual, yj, xj, transported, expected, counter,
          minSupport, support, yt, simple, yWitness, values, steps, h,
          action, difference, k, previous, index;
    derived := DerivedSubgroup(group);
    if not IsAbelian(derived) then Error("expected metabelian group"); fi;
    xs := Elements(group);
    norm := x -> Prefix(x, phi, n)[n+1];
    if ForAny(xs, x -> not (norm(x) in derived)) then
        Error("quotient norm fails in test case ", name);
    fi;
    for x in xs do
        continued := x;
        for j in [1..n] do continued := phi(continued); od;
        if continued <> x then Error("phi^n fails in test case ", name); fi;
    od;
    minSupport := Size(group)+1;
    counter := 0;
    for y in xs do
        yt := List([1..n], i -> y);
        for i in [2..n] do yt[i] := phi(yt[i-1]); od;
        support := 0;
        for x in xs do
            derivative := norm(y*x) * norm(x)^-1;
            expected := norm(y);
            xj := x;
            for j in [1..n-1] do
                terms := One(group);
                for i in [j+1..n] do
                    yj := yt[i];
                    # Text uses [a,b]=aba^-1b^-1, not GAP's Comm convention.
                    transported := xj*yj*xj^-1*yj^-1;
                    terms := terms * transported^((Prefix(y, phi, i-1)[i])^-1);
                od;
                expected := expected * terms^(Prefix(x, phi, j-1)[j]^-1);
                xj := phi(xj);
            od;
            if expected <> derivative then Error("shift identity fails in ", name); fi;
            if derivative <> One(group) then support := support + 1; fi;
            counter := counter + 1;
        od;
        if support > 0 then minSupport := Minimum(minSupport,support); fi;
    od;
    simple := Number(xs, x -> norm(x)=One(group));
    yWitness := First(xs, y -> norm(y) <> One(group));
    if yWitness = fail then Error("expected a nontrivial norm"); fi;
    values := List(xs, x -> norm(yWitness*x) * norm(x)^-1);
    steps := 0;
    index := Position(xs, One(group));
    for k in [0..n-2] do
        previous := Number(values, v -> v <> One(group));
        difference := fail;
        for h in xs do
            action := Prefix(h, phi, k)[k+1]^-1;
            difference := List([1..Size(group)], j ->
                values[Position(xs, xs[j]*h)] * (values[j]^action)^-1);
            if ForAny(difference, v -> v <> One(group)) then break; fi;
            difference := fail;
        od;
        if difference = fail then
            if previous <> Size(group) then Error("support is not full"); fi;
            break;
        fi;
        if Number(difference, v -> v <> One(group)) > 2*previous then
            Error("support step fails");
        fi;
        values := difference;
        steps := steps+1;
    od;
    if steps = n-1 and ForAny([1..Size(group)], j ->
        values[j] <> values[index]^(Prefix(xs[j], phi, n-1)[n]^-1)) then
        Error("triangular elimination fails in ", name);
    fi;
    Print("identity,", name, ",", n, ",", Size(group), ",", Size(derived),
          ",", simple, ",", counter, ",", minSupport, ",", steps, "\n");
end;;

Print("GAP,", GAPInfo.Version, "\n");;
q8 := QuaternionGroup(8);;
d8 := DihedralGroup(IsPermGroup,8);;
a4 := AlternatingGroup(4);;
f55 := Group((1,2,3,4,5,6,7,8,9,10,11), (2,4,10,6,5)(3,7,8,11,9));;
# The second generator is multiplication by 3 on F_11 in the labelling x+1.
if Size(f55) <> 55 then Error("unexpected Frobenius fixture order"); fi;
Verify("Q8-identity", q8, x->x, 2);
Verify("Q8-inner", q8, x->x^GeneratorsOfGroup(q8)[1], 2);
Verify("Q8-identity-6", q8, x->x, 6);
Verify("D8-identity-6", d8, x->x, 6);
Verify("A4-external-6", a4, x->x^(1,2), 6);
Verify("F55-identity", f55, x->x, 5);
Verify("F55-inner", f55, x->x^(2,4,10,6,5)(3,7,8,11,9), 5);
QUIT_GAP(0);
