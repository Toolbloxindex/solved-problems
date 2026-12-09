if LoadPackage("SpinSym", false) <> true then
  Error("SpinSym is required");
fi;
SizeScreen([4096, 24]);;

AuditTable := function(t, p, label, n, centre)
  local b, ordinary, brauer, d, degrees, orders, z, zBrauer, central,
        target, regular;
  b := t mod p;
  if b = fail then
    Print("MISSING ", label, " ", n, " ", p, "\n");
    return;
  fi;
  ordinary := Irr(t);
  brauer := Irr(b);
  orders := OrdersClassRepresentatives(t);
  regular := Filtered([1..Length(orders)], i -> orders[i] mod p <> 0);
  degrees := List(brauer, chi -> chi[1]);
  if Length(degrees) <> Length(regular) or
     OrdersClassRepresentatives(b) <> orders{regular} then
    Error("p-regular class mismatch", label, n, p);
  fi;
  d := DecompositionMatrix(b);
  if not ForAll(Flat(d), x -> IsInt(x) and x >= 0) or
     d * degrees <> List(ordinary, chi -> chi[1]) or
     d * List(brauer, chi -> ValuesOfClassFunction(chi)) <>
        List(ordinary, chi -> ValuesOfClassFunction(chi){regular}) then
    Error("decomposition matrix mismatch", label, n, p);
  fi;
  central := degrees;
  if centre = 2 then
    z := Position(SizesCentralizers(t), Size(t), 1);
    if z = fail or orders[z] <> 2 then
      Error("central involution not found", label, n, p);
    fi;
    zBrauer := Position(regular, z);
    if not ForAll(brauer, chi -> IsInt(chi[zBrauer]) and AbsInt(chi[zBrauer]) = chi[1]) then
      Error("invalid central value", label, n, p);
    fi;
    central := List(Filtered(brauer, chi -> chi[zBrauer] = -chi[1]), chi -> chi[1]);
    Print("INFLATED ", n, " ", p, " ",
          SortedList(List(Filtered(brauer, chi -> chi[zBrauer] = chi[1]), chi -> chi[1])), "\n");
  fi;
  target := (Size(t)/centre) / p^Valuation(Size(t)/centre,p);
  Print("ROW ", label, " ", n, " ", p, " ", Length(regular), " ", target,
        " ", Sum(central, x -> x^2), " ", SortedList(central), "\n");
end;;

Print("VERSION ", GAPInfo.Version, " ", PackageInfo("ctbllib")[1].Version,
      " ", PackageInfo("spinsym")[1].Version, "\n");
for n in [5..18] do
  for p in [3,5,7] do
    AuditTable(CharacterTable(Concatenation("Alt(", String(n), ")")), p, "A", n, 1);
    AuditTable(CharacterTable(Concatenation("2.Alt(", String(n), ")")), p, "2.A", n, 2);
  od;
od;
AuditTable(CharacterTable("A5"), 2, "A", 5, 1);
QUIT;
