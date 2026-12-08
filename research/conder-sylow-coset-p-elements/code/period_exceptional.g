# Direct finite-field check using the two traces, without the period sieve.
SizeScreen([4096, 24]);
AuditTracePairs := function(n, ell)
  local modulus, degree, generator, zeta, omega, weights, a, b, sa, sb,
        field, factor, extension, p,
        allowed, j, s, t, z, k, seed, second, third, x, y, nextPair,
        pos, rejected, survivors, depth, row, count, candidateCount;
  modulus := n;
  if ell <> 3 then modulus := 3 * n; fi;
  degree := OrderMod(ell, modulus);
  field := GF(ell);
  factor := Factors(CyclotomicPolynomial(field, modulus))[1];
  if Degree(factor) <> degree then Error("unexpected factor degree"); fi;
  extension := AlgebraicExtension(field, factor);
  generator := RootOfDefiningPolynomial(extension);
  zeta := generator ^ (modulus / n);
  omega := One(zeta);
  if ell <> 3 then omega := generator ^ (modulus / 3); fi;
  p := FactorsInt(n)[1];
  if zeta^n <> One(zeta) or zeta^(n/p) = One(zeta) or
     (ell <> 3 and (omega^3 <> One(omega) or omega = One(omega))) then
    Error("root orders");
  fi;
  a := First([2..n-1], j -> (j*j+j+1) mod n = 0);
  weights := [1, a, (a*a) mod n];
  sa := Sum(weights, j -> zeta ^ j);
  sb := Sum(weights, j -> zeta ^ (-j));
  allowed := [];
  for j in [1..n-1] do
    s := Sum(weights, k -> zeta ^ (k*j));
    t := Sum(weights, k -> zeta ^ (-k*j));
    for k in [0..Order(omega)-1] do
      z := omega ^ k;
      Add(allowed, [z*s, z^(-1)*t]);
    od;
  od;
  allowed := Set(allowed);
  # The p-power-order lift can be chosen at position zero, so its scalar is 1.
  seed := Set(List([1..n-1], j -> [Sum(weights, k -> zeta ^ (k*j)),
                                  Sum(weights, k -> zeta ^ (-k*j))]));
  rejected := List([1..n], k -> 0);
  survivors := 0;
  for b in seed do
    for second in allowed do
      for third in allowed do
        x := b;
        y := second;
        nextPair := third;
        count := 0;
        for pos in [4..n] do
          row := [x[1] - sb*y[1] + sa*nextPair[1],
                  x[2] - sa*y[2] + sb*nextPair[2]];
          if not row in allowed then
            count := pos;
            break;
          fi;
          x := y;
          y := nextPair;
          nextPair := row;
        od;
        if count = 0 then
          survivors := survivors + 1;
          if survivors = 1 then
            Print("first-surviving triple ", [b, second, third], "\n");
          fi;
        else
          rejected[count] := rejected[count] + 1;
        fi;
      od;
    od;
  od;
  candidateCount := Length(seed) * Length(allowed)^2;
  if Sum(rejected)+survivors <> candidateCount then Error("incomplete scan"); fi;
  depth := Filtered([1..n], i -> rejected[i] > 0);
  Print("order=", n, " char=", ell, " degree=", degree,
        " allowed=", Length(allowed), " initial=", candidateCount,
        " rejected=", List(depth, i -> [i, rejected[i]]),
        " survivors=", survivors, "\n");
  return survivors;
end;
