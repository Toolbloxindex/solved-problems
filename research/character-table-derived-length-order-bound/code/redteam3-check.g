# Independent controls. Encode a monomial action on coordinate/phase pairs.
SetPrintFormattingStatus("*stdout*", false);
Require := function(ok, message)
  if not ok then Error(message); fi;
end;

CheckNoncentralLift := function()
  local shifts, liftPerm, top, u, d, m, md, kernelGens, ambient, first, second,
        cover, kernel, project, sectionD, preimageD, blockTrace, classes,
        reps, weights, left, right, inner;
  # The signed permutation group C2 wr Sylow_2(S4), with four coordinates.
  shifts := List([1..4], i -> PermList(List([1..32], function(k)
    if QuoInt(k - 1, 8) + 1 = i then
      return 8 * (i - 1) + 1 + (k mod 8);
    fi;
    return k;
  end)));
  liftPerm := g -> PermList(List([1..32], k ->
    8 * ((QuoInt(k - 1, 8) + 1)^g - 1) + 1 + ((k - 1) mod 8)));
  top := List([(1,2), (3,4), (1,3)(2,4)], liftPerm);
  u := Group(Concatenation([shifts[1]^4], top));
  d := DerivedSubgroup(u);
  m := Exponent(d);
  md := 2 * m;
  Require(Size(u) = 128 and Size(d) = 16 and md = 8, "signed group parameters");

  blockTrace := function(g, block)
    local points;
    points := List(block, i -> 8 * (i - 1) + 1);
    return Sum(Filtered(points, k -> QuoInt(k^g - 1, 8) = QuoInt(k - 1, 8)),
      k -> E(8)^((k^g - 1) mod 8));
  end;
  classes := ConjugacyClasses(d);
  reps := List(classes, Representative);
  weights := List(classes, Size);
  left := List(reps, g -> blockTrace(g, [1,2]));
  right := List(reps, g -> blockTrace(g, [3,4]));
  inner := function(a,b)
    return Sum([1..Length(reps)], i -> weights[i]*a[i]*ComplexConjugate(b[i])) / Size(d);
  end;
  Require(inner(left,left) = 1 and inner(right,right) = 1 and inner(left,right) = 0,
    "block characters must be inequivalent and irreducible");
  Require(ForAll(GeneratorsOfGroup(d), g -> (1^g <= 16) and (9^g <= 16))
    and 1^top[3] > 16, "D fixes the blocks while U switches them");
  Require(ForAny(GeneratorsOfGroup(DerivedSubgroup(d)), g -> blockTrace(g, [1,2]) <> 2),
    "must detect U'' at the t*d = 4 boundary");

  # Since the signed representation already exists on U, a fiber consists
  # of its signed action times independent scalar multiples of the two blocks.
  kernelGens := [shifts[1]*shifts[2], shifts[3]*shifts[4]];
  ambient := DirectProduct(u, Group(Concatenation(GeneratorsOfGroup(u), kernelGens)));
  first := Embedding(ambient, 1);
  second := Embedding(ambient, 2);
  kernel := Group(List(kernelGens, g -> Image(second, g)));
  sectionD := Group(List(GeneratorsOfGroup(d), g -> Image(first, g)*Image(second, g)));
  cover := Group(Concatenation(List(GeneratorsOfGroup(u), g -> Image(first, g)*Image(second, g)),
    GeneratorsOfGroup(kernel)));
  project := RestrictedMapping(Projection(ambient, 1), cover);
  preimageD := PreImages(project, d);
  Require(Size(kernel) = md^2 and Size(cover) = Size(u)*Size(kernel)
    and Kernel(project) = kernel and Image(project) = u, "lift sizes/projection");
  Require(not IsSubgroup(Centre(cover), kernel), "kernel must be noncentral in E");
  Require(IsSubgroup(Centre(preimageD), kernel), "kernel must centralize the preimage of D");
  Require(DerivedSubgroup(cover) <> sectionD, "degree r term should differ in this control");
  Require(DerivedSubgroup(DerivedSubgroup(cover)) = DerivedSubgroup(sectionD)
    and Size(DerivedSubgroup(sectionD)) = 2, "degree r+1 must be precisely the canonical copy");
  Print("Noncentral lift: |U|=",Size(u),", |K|=",Size(kernel),", |E|=",Size(cover),
    ", |E''|=",Size(DerivedSubgroup(sectionD)),", (t,d)=(2,2)\n");
end;

CheckQuaternionBoundary := function()
  local u, d, z, c, e, one, two, graph;
  u := QuaternionGroup(8);
  d := DerivedSubgroup(u);
  z := First(Elements(d), x -> not IsOne(x));
  c := CyclicGroup(2);
  e := DirectProduct(u, c);
  one := Embedding(e, 1);
  two := Embedding(e, 2);
  # The nontrivial character of D is invariant and cannot extend to U.
  # Its canonical copy inside the scalar lift is its graph.
  graph := Group(Image(one, z)*Image(two, GeneratorsOfGroup(c)[1]));
  Require(Size(graph) = 2 and DerivedSubgroup(e) <> graph
    and DerivedSubgroup(DerivedSubgroup(e)) = DerivedSubgroup(graph), "Q8 strict j>r boundary");
  Print("Q8: t*d=1 detects U' (j=r=1), and the lift preserves the next term\n");
end;

CheckComplementBoundary := function()
  local field, primitive, unit, scale, basis, i, j, v, bracket, q5, q7;
  field := GF(11);
  primitive := Z(11)^2;
  Require(Order(primitive) = 5, "order-five scalar");
  unit := function(i,j)
    local a;
    a := NullMat(5, 5, field);
    a[i][j] := One(field);
    return a;
  end;
  scale := DiagonalMat(List([0..4], i -> primitive^i));
  basis := [];
  for i in [1..4] do
    for j in [i+1..5] do
      v := unit(i,j);
      Require(scale^-1*v*scale = primitive^(j-i)*v and primitive^(j-i) <> One(field),
        "nontrivial eigenvalue on each strictly upper triangular coordinate");
      Add(basis, v);
    od;
  od;
  bracket := function(a,b) return a*b-b*a; end;
  Require(Length(basis) = 10 and
    bracket(bracket(unit(1,2),unit(2,3)),bracket(unit(3,4),unit(4,5))) = unit(1,5),
    "class four and nonzero second derived Lie algebra");
  q5 := 5 * 2^(4*OrderMod(2,5)+4);
  q7 := 7 * 2^(4*OrderMod(2,7)+4);
  Require(q5 = 5242880 and q7 = 458752 and 7*2^12 = 28672, "mixed-order endpoints");
  Print("Mixed-order edge: fixed-point-free C5 on UT5(F11)'s Lie algebra, with nonzero second derived term\n");
  Print("Arithmetic: p=2, q=5 gives ",q5,", q=7 gives ",q7," (before norm factor: 28672 at q=7)\n");
end;

CheckNoncentralLift();
CheckQuaternionBoundary();
CheckComplementBoundary();
Print("REDTEAM3_CHECK_OK\n");
QUIT_GAP(0);
