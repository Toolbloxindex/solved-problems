if LoadPackage("transgrp") <> true then Error("TransGrp is required"); fi;

# Top S x C2 acts on L^2 by diagonal conjugation and coordinate swap.
# Embed L^2 : top in (S wr C2) x top by keeping the top coordinate.
TwistedPair := function(label,S,L,baseA,baseB,topA,topB,orders)
    local C,W,T,P,e1,e2,e3,s,c,w,t,diagonal,swap,base,G,A,B;
    C := Group((1,2));
    W := WreathProduct(S,C);
    T := DirectProduct(S,C);
    P := DirectProduct(W,T);
    e1 := Embedding(W,1); e2 := Embedding(W,2); e3 := Embedding(W,3);
    s := Embedding(T,1); c := Embedding(T,2);
    w := Embedding(P,1); t := Embedding(P,2);
    diagonal := x -> Image(w,Image(e1,x)*Image(e2,x))*Image(t,Image(s,x));
    swap := Image(w,Image(e3,(1,2)))*Image(t,Image(c,(1,2)));
    base := H -> Concatenation(
        List(GeneratorsOfGroup(H), x -> Image(w, Image(e1,x))),
        List(GeneratorsOfGroup(H), x -> Image(w, Image(e2,x))));
    G := Group(Concatenation(base(L),List(GeneratorsOfGroup(S),diagonal),[swap]));
    A := Group(Concatenation(base(baseA),List(GeneratorsOfGroup(topA),diagonal),[swap]));
    B := Group(Concatenation(base(baseB),List(GeneratorsOfGroup(topB),diagonal)));
    if List([G,A,B],Size) <> orders then Error("wrong sizes"); fi;
    CheckPair(label,G,A,B);
    Print("NONABELIAN,",label,",",not IsAbelian(A),",",not IsAbelian(B),"\n");
end;

S := SymmetricGroup(5);;
C5 := Group((1,2,3,4,5));;
TwistedPair("A5^2:(S5xC2)",S,AlternatingGroup(5),AlternatingGroup(4),
            C5,Stabilizer(S,5),C5,[864000,6912,125]);

S := PGL(2,7);;
L := DerivedSubgroup(S);;
topA := SylowSubgroup(S,2);;
baseA := Intersection(topA,L);;
baseB := Stabilizer(L,1);;
TwistedPair("PSL2(7)^2:(PGL2(7)xC2)",S,L,baseA,baseB,topA,baseB,
            [18966528,2048,9261]);
Print("DONE,twisted\n");
QUIT;
