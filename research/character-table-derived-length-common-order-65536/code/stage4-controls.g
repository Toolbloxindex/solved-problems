# Finite checks for the written proof. Run from the campaign root.
SetPrintFormattingStatus("*stdout*", false);
Print("GAP ", GAPInfo.Version, "\n");

Bracket := function(left, right)
  return left * right - right * left;
end;

ShiftMatrix := function(coefficients, field)
  local result, i;
  result := NullMat(Length(coefficients)+1, Length(coefficients)+1, field);
  for i in [1..Length(coefficients)] do
    result[i][i+1] := coefficients[i] * One(field);
  od;
  return result;
end;

CheckCyclicCoefficients := function(p)
  local field, one, x, y, z, u, v, r, s;
  field := GF(p);
  one := One(field);
  x := ShiftMatrix([0,0,0,1,0], field);
  y := ShiftMatrix([1,1,0,0,0], field);
  z := ShiftMatrix([0,0,1,0,1], field);
  u := Bracket(y,z);
  v := Bracket(x,z);
  r := Bracket(u,y);
  s := Bracket(u,x);
  if [[u[2][4],u[4][6]],[v[2][4],v[4][6]]] <> IdentityMat(2,field) then
    Error("degree-two coefficients");
  fi;
  if [[r[1][4],r[2][5]],[s[1][4],s[2][5]]] <> [[-one,0*one],[0*one,one]] then
    Error("degree-three coefficients");
  fi;
  if Bracket(r,x)[1][5] <> -one then Error("degree-four coefficient"); fi;
  Print("p=",p,": independent degree-two and degree-three pairs; degree-four coefficient -1\n");
end;

CheckCyclicOrbitControl := function(p)
  local field, g, h, one, sector, orbits, restrictionSizes;
  field := GF(p);
  one := One(field);
  # Relative a2=a3 and a4 independent. The four-dimensional representation
  # deliberately violates the orbit-size conclusion of the proof.
  g := IdentityMat(4,field) + ShiftMatrix([1,1,0],field);
  h := IdentityMat(4,field) + ShiftMatrix([0,0,1],field);
  sector := List(Tuples(AsList(field),3), v -> Concatenation(v,[one]));
  orbits := Orbits(Group(TransposedMat(g),TransposedMat(h)), sector, OnRight);
  restrictionSizes := List(orbits, o -> Length(Set(List(o,v->v{[2,3,4]}))));
  if Set(restrictionSizes) <> [p^2] or Maximum(List(orbits,Length)) <= p^2 then
    Error("tail transitivity or failure to lift injectively");
  fi;
  Print("p=",p,": forced-tail orbit ",p^2,", control orbits upstairs ",Collected(List(orbits,Length)),"\n");
end;

CheckSylowExample := function()
  local h,d,e,m,tail,next,lower,ct,classes,rows,coefficients,orbitAction,
        ambient,ambientClasses,detectingRows,cols,ratios;
  h := SylowSubgroup(SymmetricGroup(16),2);
  d := DerivedSubgroup(h);
  e := DerivedSubgroup(d);
  m := DerivedSubgroup(e);
  tail := [e];
  while Size(Last(tail)) > 1 do
    next := CommutatorSubgroup(Last(tail),h);
    Add(tail,next);
  od;
  if List(tail,Size) <> [64,16,8,4,2,1] or Centre(e) <> tail[2] or Size(m) <> 2 then
    Error("noncyclic relative series");
  fi;
  lower := LowerCentralSeriesOfGroup(h);
  if lower[4] <> e or AbelianInvariants(FactorGroup(d,lower[3])) <> [2,2,2]
     or AbelianInvariants(FactorGroup(lower[3],e)) <> [2,2] then
    Error("second and third graded dimensions");
  fi;
  ct := CharacterTable(Centre(e));
  classes := List(ConjugacyClasses(ct),Representative);
  rows := List(Irr(ct),ValuesOfClassFunction);
  detectingRows := Filtered([1..Length(rows)],
    i -> rows[i][Position(classes,First(Elements(m),x -> x <> One(m)))] <> 1);
  orbitAction := Group(List(GeneratorsOfGroup(h),g -> PermList(List(rows,row ->
    Position(rows,List(classes,x -> row[Position(classes,x^g)]))))));
  coefficients := Collected(List(Orbits(orbitAction,detectingRows),Length));
  if coefficients <> [[4,2]] then Error("detecting central-character orbits"); fi;
  ambient := CharacterTable(h);
  ambientClasses := ConjugacyClasses(ambient);
  detectingRows := Filtered(Irr(ambient), row ->
    row[PositionProperty(ambientClasses, c -> Representative(c) in m and Size(c)=1
      and Representative(c) <> One(h))] <> row[1]);
  cols := Filtered([1..Length(ambientClasses)], j -> Representative(ambientClasses[j]) in d);
  ratios := Collected(List(detectingRows,row -> row[1]^2*Size(d) /
    Sum(cols,j -> Size(ambientClasses[j])*row[j]*ComplexConjugate(row[j]))));
  if ratios <> [[32,32],[64,24],[512,8]] then Error("derived-subgroup norm ratios"); fi;
  Print("Sylow_2(S_16): derived orders ",List(DerivedSeriesOfGroup(h),Size),
    "; relative orders ",List(tail,Size),"\n");
  Print("Sylow_2(S_16): graded dimensions (3,2); central-character orbits ",coefficients,
    "; detecting row ratios ",ratios,"\n");
end;

for prime in [2,3,5,7] do
  CheckCyclicCoefficients(prime);
  CheckCyclicOrbitControl(prime);
od;
CheckSylowExample();
Print("STAGE4_CONTROLS_OK\n");
QUIT_GAP(0);
