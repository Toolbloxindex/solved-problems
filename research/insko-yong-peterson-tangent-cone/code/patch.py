#!/usr/bin/env python3
"""Generate Singular input for tangent cones of type-A Peterson patches."""

import argparse
import itertools
from pathlib import Path


def composition(n, mask):
    cuts = [0] + [i for i in range(1, n) if not mask & (1 << (i - 1))] + [n]
    return [b - a for a, b in itertools.pairwise(cuts)]


def patch(n, mask, cell_seed, alternate):
    """Emit the chart, with origin translated to an optional point of its cell."""
    w, blocks = [], []
    for length in composition(n, mask):
        a = len(w) + 1
        w.extend(range(a + length - 1, a - 1, -1))
        blocks.extend([a] * length)
    position = {row: j for j, row in enumerate(w, 1)}
    print(f'print("POINT n={n} mask={mask} w={",".join(map(str, w))} seed={cell_seed}");')
    print("matrix Z[" + str(n) + "][" + str(n) + "];")
    for j in range(1, n + 1):
        for row in range(1, n + 1):
            if position[row] == j:
                print(f"Z[{row},{j}]=1;")
            elif position[row] > j:
                shift = 0
                pivot = w[j - 1]
                if cell_seed and blocks[row - 1] == blocks[pivot - 1]:
                    distance = pivot - row
                    shift = 1 + (cell_seed * (distance + 2) * blocks[row - 1]) % 7
                print(f"Z[{row},{j}]=z{row}x{j}+{shift};")
    print(f"matrix NZ[{n}][{n}];")
    for row in range(1, n):
        for j in range(1, n + 1):
            print(f"NZ[{row},{j}]=Z[{row+1},{j}];")
    if alternate:
        # In permutation row order, L is lower unitriangular. Its inverse
        # is the finite geometric series in identity minus L.
        print(f"matrix L[{n}][{n}]; matrix W[{n}][{n}];")
        for i, row in enumerate(w, 1):
            for j in range(1, n + 1):
                print(f"L[{i},{j}]=Z[{row},{j}]; W[{i},{j}]=NZ[{row},{j}];")
        print(f"matrix identity[{n}][{n}];")
        print(f"for(int d=1;d<={n};d++){{identity[d,d]=1;}} matrix negative=identity-L;")
        print(f"matrix invL=identity; for(int k=1;k<{n};k++){{invL=identity+negative*invL;}}")
        print("matrix coords=invL*W;")
    print("ideal I;")
    count = 0
    equations = {}
    for j in range(1, n - 1):
        if not alternate:
            for i, row in enumerate(w[:j + 1], 1):
                earlier = "".join(f"-a{j}x{k}*Z[{row},{k}]" for k in range(1, i))
                print(f"poly a{j}x{i}=NZ[{row},{j}]{earlier};")
        for row in range(1, n + 1):
            if position[row] <= j + 1:
                continue
            count += 1
            equations[row, j] = count
            terms = "".join(f"+a{j}x{i}*Z[{row},{i}]" for i in range(1, j + 2))
            equation = f"-NZ[{row},{j}]{terms}"
            if alternate:
                equation = f"coords[{position[row]},{j}]"
            print(f"I[{count}]={equation};")
            print(f'if (jet(I[{count}],0)!=0) {{ERROR("point off Peterson patch");}}')
            if not cell_seed:
                degree = row + 1 - w[j - 1]
                print(f'if (!weightcheck(I[{count}],sw,{degree})) {{ERROR("inhomogeneous S-weight");}}')
    return equations


def quantum(n):
    """Tridiagonal characteristic coefficients, eliminating trace and one q."""
    diag = [f"d{j}" for j in range(1, n)]
    subdiag = [f"q{j}" for j in range(1, n - 1)]
    print(f"poly dlast=-({'+'.join(diag)});")
    diagonal = diag + ["dlast"]
    # Each coefficient of det(u-Trid) comes from the continuant recurrence.
    # The second coefficient is sum(d_i*d_j) - sum(q_i).
    products = "+".join(f"{a}*{b}" for a, b in itertools.combinations(diagonal, 2))
    print(f"poly qlast={products}-({'+'.join(subdiag)});")
    q = subdiag + ["qlast"]
    print(f"matrix F[{n+1}][{n+1}];")
    print("F[1,1]=1; F[2,1]=1; F[2,2]=-d1;")
    for k in range(2, n + 1):
        for j in range(k + 1):
            expr = f"F[{k},{j+1}]"
            if j:
                expr += f"-{diagonal[k-1]}*F[{k},{j}]"
            if j >= 2:
                expr += f"-{q[k-2]}*F[{k-1},{j-1}]"
            print(f"F[{k+1},{j+1}]={expr};")
    print(f"ideal I=F[{n+1},4..{n+1}];")
    print(f'print("PATCHSIZE {((n - 1) * (n - 2)) // 2}");')
    print('print("TRIANGULAR " + string(size(I)));')


HEADER = """
proc weightcheck(poly p,intvec weights,int targetWeight)
{
  intvec powers;
  int i, total;
  while(p!=0)
  {
    powers=leadexp(p);
    total=0;
    for (i=1;i<=size(weights);i++) {total=total+powers[i]*weights[i];}
    if (total!=targetWeight) {return(0);}
    p=p-lead(p);
  }
  return(1);
}
proc lowest(poly p)
{
  int k;
  if (p==0) {return(p);}
  while (jet(p,k)==0) {k++;}
  return(jet(p,k));
}
option(redSB);
"""

ANALYSIS = """
ideal G=std(C);
print("CONESIZE " + string(size(G)));
print("DIMENSION " + string(dim(G)));
print("H " + string(hilb(G,2)));
ideal M=lead(G);
int squarefree=1;
int i,j;
intvec exponents;
for (i=1;i<=size(M);i++)
{
  exponents=leadexp(M[i]);
  for (j=1;j<=nvars(basering);j++)
  {
    if(exponents[j]>1){squarefree=0;}
  }
}
print("SQUAREFREE_DP " + string(squarefree));
"""

PARAMETERS = """
// A fixed sequence of linear forms, tried as a homogeneous system of parameters.
ideal parameters;
for(i=1;i<=TARGETDIM;i++)
{
  parameters[i]=0;
  for(j=1;j<=nvars(basering);j++)
  {
    parameters[i]=parameters[i]+(((i+37)*(j+23)*(i+j+13)*(i+2*j+5))%97-48)*var(j);
  }
}
ideal A=std(G+parameters);
print("PARAMDIM " + string(dim(A)));
print("PARAMH " + string(hilb(A,2)));
"""

RESOLUTION = """
int oldVars=nvars(basering);
intvec removed=0:oldVars;
int li, lj, lpivot;
ideal remainingEquations;
for (li=1;li<=size(G);li++)
{
  if (deg(G[li])==1)
  {
    for(lj=1;lj<=oldVars;lj++)
    {
      if(leadexp(G[li])[lj]==1){lpivot=lj;}
    }
    removed[lpivot]=1;
    for(lj=1;lj<=size(G);lj++)
    {
      if(lj!=li && diff(G[lj],var(lpivot))!=0)
      {ERROR("linear pivot not eliminated in reduced standard basis");}
    }
  }
  else
  {
    remainingEquations[size(remainingEquations)+1]=G[li];
  }
}
string compactNames;
for (li=1;li<=oldVars;li++)
{
  if (!removed[li])
  {
    if (size(compactNames)>0){compactNames=compactNames+",";}
    compactNames=compactNames+string(var(li));
  }
}
def resolutionSource=basering;
execute("ring resolutionRing="+string(char(basering))+",("+compactNames+"),dp;");
ideal RInput=imap(resolutionSource,remainingEquations);
resolution R=mres(RInput,0);
intmat B=betti(R);
int pd=ncols(B)-1;
print("PD " + string(pd + oldVars - nvars(basering)));
print("COMPACT_PD " + string(pd));
print("DEPTH " + string(nvars(basering)-pd));
print("BETTI");
print(B);
"""



def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--mask", type=int, default=0,
                        help="subset of simple reflections, using bit i-1 for reflection i")
    parser.add_argument("--prime", type=int, default=0, help="0 means rational arithmetic")
    parser.add_argument("--route", choices=("local", "homogenized", "weighted", "rees"), default="local")
    parser.add_argument("--cell-seed", type=int, default=0)
    parser.add_argument("--resolution", action="store_true")
    parser.add_argument("--basis", action="store_true")
    parser.add_argument("--unreduced-id", action="store_true")
    parser.add_argument("--no-linear-elimination", action="store_true")
    parser.add_argument("--slim", action="store_true")
    parser.add_argument("--hilbert-driven", action="store_true")
    parser.add_argument("--quantum", action="store_true")
    parser.add_argument("--q-first", action="store_true")
    parser.add_argument("--fast", action="store_true")
    parser.add_argument("--jet-bound", type=int, default=0)
    parser.add_argument("--inverse-equations", action="store_true")
    args = parser.parse_args()
    if args.n < 3 or not 0 <= args.mask < 2 ** (args.n - 1):
        parser.error("require n>=3 and a valid simple-reflection subset")
    if args.route == "weighted" and (args.mask or args.cell_seed or args.unreduced_id):
        parser.error("the positive weighted order requires the compact identity patch")
    n, mask = args.n, args.mask
    w, start = [], 0
    for size in composition(n, mask):
        w.extend(range(start + size, start, -1))
        start += size
    names, weights = [], []
    for j in range(1, n):
        for row in range(1, n + 1):
            if w.index(row) >= j:
                names.append(f"z{row}x{j}")
                weights.append(str(row - w[j - 1]))
    if args.quantum:
        if mask or args.route not in ("weighted", "rees") or args.cell_seed:
            parser.error("quantum presentation supports weighted and rees identity routes")
        diagonals = [f"d{j}" for j in range(1, n)]
        subdiags = [f"q{j}" for j in range(1, n - 1)]
        names = subdiags + diagonals if args.q_first else diagonals + subdiags
        weights = ["1" if name.startswith("d") else "2" for name in names]
    z = ",".join(names)
    weighted = args.route == "weighted"
    rees = args.route == "rees"
    local = args.route != "homogenized"
    if args.quantum and weighted:
        print(f'ring source={args.prime},({z}),(a({",".join(str(int(w)-1) for w in weights)}),dp);')
    elif local:
        print(f"ring source={args.prime},({z}),ds;")
    else:
        print(f"ring source={args.prime},(t,{z}),(lp(1),dp);")
        weights.insert(0, "0")
    print(HEADER)
    print(f"intvec sw={','.join(weights)};")
    inverse_equations = not local or args.inverse_equations
    if args.quantum:
        quantum(n)
    else:
        equations = patch(n, mask, args.cell_seed, inverse_equations)
        print('print("PATCHSIZE " + string(size(I)));')
    if not mask and not args.unreduced_id and not args.quantum:
        # In row r and column j, the sole higher-row occurrence is z[r+1,j].
        # All other terms are quadratic or higher after earlier substitutions.
        for r in range(3, n):
            for j in range(1, r - 1):
                k = equations[r, j]
                name = f"z{r + 1}x{j}"
                sign = "-" if inverse_equations else "+"
                print(f"poly solved={name}{sign}I[{k}];")
                print(f'if (jet(solved,1)!=0 || subst(solved,{name},0)!=solved)'
                      ' {ERROR("invalid triangular elimination");}')
                print(f"I=subst(I,{name},solved);")
        retained = [
            name for name in names
            if int(name[1:].split("x")[0]) - int(name.split("x")[1]) <= 2
        ]
        print('print("TRIANGULAR " + string(size(I)));')
        compact = ",".join(retained) if local else "t," + ",".join(retained)
        order = "ds" if local else "(lp(1),dp)"
        if weighted:
            heights = ",".join(weights[names.index(name)] for name in retained)
            q_priority = ",".join(str(int(h)-1) for h in heights.split(","))
            order = f"(a({q_priority}),dp)" if args.slim or args.hilbert_driven else f"(a({heights}),ds)"
        print(f"ring compact={args.prime},({compact}),{order};")
        print("ideal I=simplify(imap(source,I),2);")
        z = ",".join(retained)
    std_ring = "compact" if not mask and not args.unreduced_id and not args.quantum else "source"
    automatic = mask and not args.no_linear_elimination
    if automatic:
        print(Path(__file__).with_name("eliminate.sing").read_text())
        print(f"list reduced=eliminateLinear(I,{1 if local else 2});")
        print('print("ELIMINATED " + string(reduced[3]));')
        print("I=reduced[1]; string keptVariables=reduced[2];")
        order = "ds" if local else "(lp(1),dp)"
        print('string retainedNames=keptVariables;' if local else
              'string retainedNames=keptVariables[3,size(keptVariables)-2];')
        print(f'execute("ring reducedRing={args.prime},("+keptVariables+"),{order};");')
        print("ideal I=imap(source,I);")
        std_ring = "reducedRing"
    if args.jet_bound:
        if not local or weighted or not args.no_linear_elimination:
            parser.error("--jet-bound uses local/rees with --no-linear-elimination")
        print(Path(__file__).with_name("jet.sing").read_text())
        print(f"ideal J=implicitCone(I,{args.jet_bound});")
        print(f"ring graded={args.prime},({z}),dp;")
        print(f"ideal C=imap({std_ring},J); ideal JG=std(C);")
        print('print("JETDIM " + string(dim(JG)));')
        print(f'if (dim(JG)=={n-1}) {{')
        print('print("INITIAL_CI 1");')
        print(ANALYSIS)
        if args.basis:
            print('print("G_BEGIN"); print(G); print("G_END");')
        print(PARAMETERS.replace("TARGETDIM", str(n - 1)))
        if args.resolution:
            print(RESOLUTION)
        print('print("DONE");')
        print("}")
        print("quit;")
        return
    if args.fast:
        if not local or weighted:
            parser.error("--fast requires a local or rees route")
        if automatic:
            print("string initialNames=retainedNames;")
        else:
            print(f'string initialNames="{z}";')
        print("ideal L; for (int k=1;k<=size(I);k++){L[k]=lowest(I[k]);}")
        print(f'execute("ring initialRing={args.prime},("+initialNames+"),dp;");')
        print(f"ideal C=imap({std_ring},L);")
        print(f'if (dim(std(C))=={n-1}) {{')
        print('print("INITIAL_CI 1");')
        print(ANALYSIS)
        if args.basis:
            print('print("G_BEGIN"); print(G); print("G_END");')
        print(PARAMETERS.replace("TARGETDIM", str(n - 1)))
        if args.resolution:
            print(RESOLUTION)
        print('print("DONE"); quit;')
        print("}")
        print(f"setring {std_ring};")
    engine = "slimgb" if args.slim else "std"
    if args.hilbert_driven:
        if not weighted:
            parser.error("--hilbert-driven requires weighted identity route")
        if args.quantum:
            retained = names
        weights_by_var = [int(weights[names.index(name)]) for name in retained]
        numerator = [1]
        for k in range(3, n + 1):
            numerator += [0] * k
            for i in range(len(numerator) - 1, k - 1, -1):
                numerator[i] -= numerator[i - k]
        print("bigintvec targetH=" + ",".join(map(str, numerator+[0])) + ";")
        print("intvec targetW=" + ",".join(map(str, weights_by_var)) + ";")
        print("ideal S=std(I,targetH,targetW);")
        print('if (string(hilb(S,1,targetW))!=string(targetH)) {ERROR("weighted Hilbert mismatch");}')
        engine = None
    if rees:
        print('LIB "customstd.lib";')
        if automatic:
            print("string reesNames=retainedNames;")
        else:
            print(f'string reesNames="{z}";')
        positive = not mask and not args.unreduced_id
        if positive:
            weighted_rees = ",".join("1" if (v.startswith("d") or
                (v.startswith("z") and int(v[1:].split("x")[0])-int(v.split("x")[1])==1)) else "3"
                for v in z.split(","))
            print(f'execute("ring reesRing={args.prime},("+reesNames+",t),wp({weighted_rees},1);");')
        else:
            print(f'execute("ring reesRing={args.prime},("+reesNames+",s,t),dp;");')
        print(f"ideal original=imap({std_ring},I);")
        print("""
ideal homogenized;
int v,w;
int nd=nvars(basering)-1-PAD;
poly term,p,scaled;
for (v=1;v<=size(original);v++)
{
  p=original[v];
  for (w=1;w<=nd;w++){p=subst(p,var(w),var(w)*t);}
  scaled=p;
  while (scaled!=0 && subst(scaled,t,0)==0) {scaled=scaled/t;}
  homogenized[v]=HOM;
}
ideal S=satstd(homogenized,ideal(t));
for (v=1;v<=size(S);v++)
{
  if (leadexp(S[v])[nvars(basering)]!=0) {ERROR("saturation not certified");}
}
print("STDSIZE " + string(size(S)));
ideal low=SPECIALIZE;
""".replace("PAD", "0" if positive else "1")
   .replace("HOM", "scaled" if positive else "homog(scaled,s)")
   .replace("SPECIALIZE", "subst(S,t,0)" if positive else "subst(subst(S,t,0),s,1)"))
        std_ring = "reesRing"
    else:
        if local:
            if engine:
                print(f"ideal S={engine}(I);")
        else:
            print(f"ideal homogenized=homog(I,t); ideal S={engine}(homogenized);")
            print("S=subst(S,t,1);")
        print('print("STDSIZE " + string(size(S)));')
        print("ideal low; for(int b=1;b<=size(S);b++){low[b]=lowest(S[b]);}")
    if automatic:
        print(f'execute("ring graded={args.prime},("+retainedNames+"),dp;");')
    else:
        print(f"ring graded={args.prime},({z}),dp;")
    print(f"ideal C=imap({std_ring},low);")
    print(ANALYSIS)
    if args.basis:
        print('print("G_BEGIN"); print(G); print("G_END");')
    print(PARAMETERS.replace("TARGETDIM", str(n - 1)))
    if args.resolution:
        print(RESOLUTION)
    print('print("DONE"); quit;')


if __name__ == "__main__":
    main()
