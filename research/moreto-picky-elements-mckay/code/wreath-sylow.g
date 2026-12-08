# Direct enumeration of Sylow subgroups of the full permutation group.
Read("code/scan.g");;
if LoadPackage("smallgrp") <> true then Error("SmallGrp is required"); fi;
SizeScreen([4096, 40]);;
MakeWreath := function(base, a, b)
    local w, embed, z, group, pc, q, n, x, from;
    w := WreathProduct(base, Group((1,2,3)));
    embed := List([1..3], i -> Embedding(w,i));
    z := a^2;
    group := Group(Concatenation(List(embed, e -> [Image(e,a), Image(e,b)])));
    # Place a quaternion subgroup independently in each base factor.
    x := List([a,b,a*b], v -> Image(embed[1],z)*Image(embed[2],z)*Image(embed[3],v));
    pc := IsomorphismPcGroup(w);
    from := Image(pc);
    q := Image(pc,group);
    n := Normalizer(from,q);
    return [from,q,n,List(x, y -> Image(pc,y))];
end;

Read("code/heisenberg.g");;
result := MakeWreath(g0,ki,kj);;
w := result[1];;
p := result[2];;
h := result[3];;
x := result[4];;
Assert(0, Size(w) = 30233088 and Size(p) = 512 and Size(h) = 41472);
Assert(0, Size(w)/Size(h) = 729);
# Check the definition directly over all 729 Sylow 2-subgroups.
sylows := AsList(ConjugacyClassSubgroups(w,p));;
Assert(0, Length(sylows) = 729);
incidences := List(x, a -> Number(sylows, s -> a in s));;
Assert(0, incidences = [1,1,1]);
PickyTrace(["SYLOW", Size(w), Size(p), Size(h), Length(sylows), incidences]);
PickyTrace(["COMPLETE", "direct Sylow verification"]);
QUIT_GAP(0);
