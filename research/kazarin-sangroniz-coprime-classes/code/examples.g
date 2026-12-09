if LoadPackage("transgrp") <> true then Error("TransGrp is required"); fi;

G := SymmetricGroup(4);;
Reproduce("S4", G, Group((1,2,3,4),(1,3)), Group((1,2,3)), [5,5,3]);
G := AlternatingGroup(5);;
Reproduce("A5", G, Stabilizer(G,5), Group((1,2,3,4,5)), [5,4,5]);
G := PSL(3,2);;
Reproduce("PSL2(7)=PSL3(2)", G, Stabilizer(G,1), SylowSubgroup(G,7), [6,5,7]);

for n in [7,11] do
    G := AlternatingGroup(n);
    CheckPair(Concatenation("A",String(n)), G, Stabilizer(G,1), SylowSubgroup(G,n));
od;
for n in [11,23] do
    G := MathieuGroup(n);
    CheckPair(Concatenation("M",String(n)), G, Stabilizer(G,1), SylowSubgroup(G,n));
od;

# Both factors are nonabelian. Construct dihedral torus normalizers as
# pair stabilizers on the quadratic extension only when needed. For the
# chosen Mersenne primes the Sylow 2 subgroup itself is that normalizer.
for q in [7,31,127] do
    G := PSL(2,q);
    CheckPair(Concatenation("PSL2-",String(q)), G, SylowSubgroup(G,2), Stabilizer(G,1));
od;

for parameters in [[3,3,13],[3,5,31],[3,8,73],[5,2,31]] do
    G := PSL(parameters[1],parameters[2]);
    A := Stabilizer(G,1);
    B := SylowSubgroup(G,parameters[3]);
    CheckPair(Concatenation("PSL",String(parameters[1]),"-",String(parameters[2])), G, A, B);
od;

# In the classified symplectic template the index and orthogonal factor
# share the defining prime. This test reproduces the order obstruction.
for q in [2,4] do
    G := Sp(6,q); A := Omega(-1,6,q);
    Print("NONCOPRIME,Sp6-", q, ",", Size(G), ",", Size(A), ",",
          Size(G)/Size(A), ",", Gcd(Size(G)/Size(A),Size(A)), "\n");
od;
Print("DONE,examples\n");
QUIT;
