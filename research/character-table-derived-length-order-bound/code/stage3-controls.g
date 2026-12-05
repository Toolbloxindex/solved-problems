# Exact finite sanity checks of the orbit-degree lemma; not a proof premise.
SetPrintFormattingStatus("*stdout*", false);
if LoadPackage("smallgrp") <> true then Error("SmallGrp needed"); fi;
Print("GAP ",GAPInfo.Version,"; SmallGrp ",PackageInfo("smallgrp")[1].Version,"\n");

CheckOrbits := function(h,p,label,checkambient)
  local series,d,z,td,id,cl,reps,da,perms,act,orbits,rows,o,v,nonkill,dx,
        th,ah,hc,hreps,cols,r,ix,val,
        level,brows,mind,minratio;
  series:=DerivedSeriesOfGroup(h);
  d:=series[2];
  td:=CharacterTable(d); id:=List(Irr(td),ValuesOfClassFunction);
  cl:=ConjugacyClasses(td); reps:=List(cl,Representative); da:=[1..Length(reps)];
  # Direct class permutation from conjugation by each ambient generator.
  perms:=List(GeneratorsOfGroup(h),x->List(reps,r->PositionProperty(cl,c->r^x in c)));
  if ForAny(perms,q->Set(q)<>da) then Error("bad class action"); fi;
  # Pulling back a row by the class permutation permutes the irreducibles.
  act:=Group(List(perms,q->PermList(List(id,v->Position(id,v{q})))));
  orbits:=Orbits(act,[1..Length(id)]);
  Print(label, ": derived series orders=",List(series,Size),
    "; D has ",Length(id)," irreducibles\n");
  for level in [2..Length(series)-2] do
    z:=series[level+1];
    nonkill:=Filtered(da,j->reps[j] in z);
    brows:=[];
    for o in orbits do
      v:=id[o[1]];
      if ForAny(nonkill,j->v[j]<>v[1]) then
        if Length(o)*v[1] < p^level then Error("orbit-degree lower bound"); fi;
        Add(brows,[Length(o),v[1],Length(o)*v[1]^2]);
      fi;
    od;
    if IsEmpty(brows) then Error("missing testing sector"); fi;
    Print("  j=",level,": [orbit size,degree,ratio], #orbits = ",Collected(brows),"\n");
    mind:=Minimum(List(brows,x->x[1]*x[2])); minratio:=Minimum(List(brows,x->x[3]));
    Print("  minimum orbit degree=",mind,"; minimum ratio=",minratio,"\n");
  od;
  if checkambient then
    # Compare exactly, for every ambient row, with its ambient-column norm.
    th:=CharacterTable(h); ah:=List(Irr(th),ValuesOfClassFunction);
    hc:=ConjugacyClasses(th); hreps:=List(hc,Representative);
    cols:=Filtered([1..Length(hc)],j->hreps[j] in d);
    dx:=List(reps,x->PositionProperty(hc,c->x in c));
    rows:=List(orbits,o->List(da,j->Sum(o,i->id[i][j])/(Length(o)*id[o[1]][1])));
    if Length(Set(rows))<>Length(orbits) then Error("duplicate normalized orbit rows"); fi;
    for v in ah do
      ix:=Position(rows,List(dx,j->v[j]/v[1]));
      if ix=fail then Error("restriction-orbit matching"); fi;
      val:=Length(orbits[ix])*id[orbits[ix][1]][1]^2;
      r:=v[1]^2*Size(d)/Sum(cols,j->Size(hc[j])*v[j]*ComplexConjugate(v[j]));
      if val<>r then Error("restriction norm mismatch"); fi;
    od;
    Print("  exact ordinary-table norm cross-check on ",Length(ah)," ambient rows\n");
  fi;
end;

CheckOrbits(SmallGroup(512,46929),2,"CGS 2/3 long side [512,46929]",true);
CheckOrbits(SylowSubgroup(SymmetricGroup(16),2),2,"Sylow_2(S_16)",true);
MakeUT5 := function()
  local gens,i,m;
  gens:=[];
  for i in [1..4] do
    m:=IdentityMat(5,GF(3)); m[i][i+1]:=One(GF(3)); Add(gens,m);
  od;
  return Image(IsomorphismPcGroup(Group(gens)));
end;
CheckOrbits(MakeUT5(),3,"UT_5(3)",false);
Print("STAGE3_CONTROLS_OK\n");
QUIT_GAP(0);
