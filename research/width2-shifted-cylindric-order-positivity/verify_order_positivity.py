"""Independent exact checks for PROOF.md. Python 3 standard library only."""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, lcm
from random import Random


def require(result, context):
    if not result:
        raise ArithmeticError(context)


def linear_from_values(values):
    n = len(values) - 1
    return sum(Fraction((-1)**(t-1) * comb(n, t) * values[t], t)
               for t in range(1, n+1))


def scaled_polynomial(values, shift):
    """Newton interpolation. Return n! times the polynomial at t + shift."""
    n = len(values) - 1
    out = [0] * (n+1)
    row = list(values)
    basis = [1]
    for i in range(n+1):
        a = row[0] * (factorial(n) // factorial(i))
        for j, v in enumerate(basis):
            out[j] += v*a
        basis = [v*(shift-i)+w for v, w in zip(basis+[0], [0]+basis)]
        row = [y-x for x, y in zip(row, row[1:])]
    return out


def width_values(lo, hi, k):
    """Count multichains by rectangular prefix sums on the allowed ideals."""
    m = len(lo)
    require(len(hi) == m and all(0 <= a <= b <= k for a,b in zip(lo,hi))
            and sorted(lo) == lo and sorted(hi) == hi, "bad board")
    intervals = list(zip([0]+lo, hi+[k]))
    a = [[0]*(k+1) for _ in intervals]
    a[0][0] = 1
    values = [0]
    for _ in range(m+k):
        sums = [0]*(k+1)
        for row, (lower, upper) in zip(a, intervals):
            s = 0
            for j in range(k+1):
                s += row[j]
                sums[j] += s
                row[j] = sums[j] if lower <= j <= upper else 0
        values.append(a[-1][-1])
    return values


def corner_counts(lo, hi, k):
    counts = [[0]*(min(len(lo), k)+1) for _ in range(k+1)]
    counts[0][0] = 1
    for a,b in zip(lo,hi):
        for j in range(b,a,-1):
            for d in range(1,len(counts[0])):
                counts[j][d] += sum(counts[i][d-1] for i in range(j))
    return list(map(sum,zip(*counts)))


def width_example():
    lo, hi, k = [0]*15+[1]+[15]*5, [22]*21, 22
    values = width_values(lo,hi,k)
    n = len(values)-1
    h = corner_counts(lo,hi,k)
    for t,v in enumerate(values):
        require(v == sum(x*comb(t+n-d-1,n) for d,x in enumerate(h)),
                ("corner count",t))
    c = linear_from_values(values)
    require(c == Fraction(-3005753,608359048206), c)
    order = scaled_polynomial(values,0)
    ehr = scaled_polynomial(values,1)
    require(order[0] == 0 and order[1] == c*factorial(n) and min(order[2:]) > 0,
            "order coefficients")
    require(min(ehr) > 0 and ehr[0] == factorial(n), "Ehrhart coefficients")
    print("Width two, 43 points, c1 =", c)
    print("Corner counts", *h)
    print("Only degree 1 negative. All 44 Ehrhart coefficients positive.")


def packed_score(m,k):
    """Integer n! c1 with a separate carry-free radix for each size."""
    n = m+k
    weights = [(-1)**d * factorial(d)*factorial(n-1-d) for d in range(min(m,k)+1)]
    shift = n+1
    mask = (1 << shift)-1

    def score(lo,hi):
        columns = [0]*(k+1)
        for a,b in zip(lo,hi):
            prefix = 1+sum(columns[1:a+1])
            for j in range(a+1,b+1):
                old = columns[j]
                columns[j] += prefix << shift
                prefix += old
        poly = 1+sum(columns)
        result = 0
        for w in weights:
            result += (poly & mask)*w
            poly >>= shift
        return result
    return score


def explore(m,k,seed,steps):
    """Minimize the nonzero linear term with random restarts and block moves."""
    rng = Random(seed)
    score = packed_score(m,k)
    best = factorial(m+k)
    best_board = None

    def evaluate(lo,hi):
        nonlocal best,best_board
        val = score(lo,hi)
        if val and val < best:
            best = val
            best_board = (lo,hi)
        return val

    for r in range(1,m+1):
        for q in range(1,k+1):
            evaluate([0]*(m-r)+[q]*r,[k]*m)
    for a in range(k+1):
        for b in range(k+1):
            evaluate([max(0,i*k//m-a) for i in range(m)],
                     [min(k,(i+1)*k//m+b) for i in range(m)])
    for step in range(steps):
        if step % 250 == 0:
            x = sorted(rng.randrange(k+1) for _ in range(m))
            y = sorted(rng.randrange(k+1) for _ in range(m))
            lo = list(map(min,x,y)) if rng.randrange(2) else [0]*m
            hi = list(map(max,x,y)) if rng.randrange(2) else [k]*m
            val = evaluate(lo,hi)
        a,b = lo[:],hi[:]
        upper = rng.randrange(2)
        row = b if upper else a
        i = rng.randrange(m)
        j = i if rng.randrange(2) else rng.randrange(i,m)
        level = rng.randrange(k+1)
        left = row[i-1] if i else 0
        right = row[j+1] if j+1 < m else k
        for t in range(i,j+1):
            row[t] = max(left,a[t] if upper else 0,
                         min(right,level,k if upper else b[t]))
        candidate = evaluate(a,b)
        if candidate and (not val or candidate <= val
                          or rng.randrange(5000) < 250-step%250):
            lo,hi,val = a,b,candidate
    result = Fraction(best,factorial(m+k))
    require(result == linear_from_values(width_values(*best_board,k)), best_board)
    return result,best_board


BITS = 43
Z = 1 << BITS
MASK = Z-1


@lru_cache(None)
def rectangle(a,b):
    return sum((comb(a,d)*comb(b,d)) << (d*BITS) for d in range(min(a,b)+1))


@lru_cache(None)
def strip(a,b):
    return sum(rectangle(a,j) for j in range(b))


@lru_cache(None)
def cut(p,r,k,q):
    """p complete rows, r rows missing the first q columns."""
    if not r:
        return rectangle(p,k)
    if k == q:
        return rectangle(p,k)
    return (cut(p,r-1,k,q) + cut(p,r,k-1,q)
            + (Z-1)*cut(p,r-1,k-1,q))


def test_function(n):
    mult = lcm(*range(1,n+1))
    w = [(-1)**d * (mult // (n*comb(n-1,d))) for d in range(n//2+1)]
    require(all(abs(a)*n*comb(n-1,d) == mult for d,a in enumerate(w)), n)

    # For the small exhaustive check, one product extracts the signed sum.
    if 2 <= n <= 17:
        require(mult*(1<<n) < Z//4, n)
        mid = (n//2)*BITS
        kernel = sum(a << (mid-i*BITS) for i,a in enumerate(w))
        rounding = 1 << (mid-1)

        def quick(value):
            if ((value*kernel + rounding) >> mid) & (Z>>1):
                raise ArithmeticError(("negative at size",n))
        return quick

    def test(value):
        s = 0
        d = 0
        while value:
            s += (value & MASK)*w[d]
            value >>= BITS
            d += 1
        if s < 0:
            raise ArithmeticError(("negative at size",n,s))
    return test


def two_edges(limit):
    require(4 <= limit <= 42, "packed radix range")
    same = opposite = 0
    for n in range(4,limit+1):
        test = test_function(n)
        for m in range(2,n//2+1):
            k = n-m
            for r in range(1,m):
                for q in range(2,k+1):
                    base = cut(m-r,r,k,q)
                    for b in range(1,q):
                        value = base
                        for a in range(1,m-r+1):
                            v = cut(a-1,r,k-b,q-b)
                            value -= Z * strip(m-r-a,b) * v
                            test(value)
                            same += 1
        for m in range(2,n):
            k = n-m
            for s in range(1,m):
                for q in range(1,k):
                    base = cut(s-1,m-s+1,k,q)
                    for v in range(q+1,k+1):
                        value = base + cut(m-s+1,s-1,k,k-v+1) - rectangle(m,k)
                        for u in range(s,m+1):
                            value -= Z * cut(s-1,u-s,v-1,q) * strip(m-u,k-v+1)
                            test(value)
                            opposite += 1
    expected = sum(comb(m,2)*comb(n-m,2)
                   for n in range(4,limit+1) for m in range(2,n//2+1))
    require(same == expected, same)
    require(opposite == sum((comb(m,2)+m-1)*comb(n-m,2)
                             for n in range(4,limit+1) for m in range(2,n)), opposite)
    print("Two generating edges through",limit,"points, tested",same,opposite)
    cut.cache_clear()


def indecomposable_values(m,k):
    """Connected incomparability graph with m rows, k columns."""
    column = [0]*(k+1)

    def visit(i,lo,hi,total):
        # The final row must end at k. Reuse its prefix sums for all starts.
        if i+1 == m:
            prefix = 1+sum(column[1:lo+1])
            s = prefix
            delta = 0
            for b in range(lo+1,k+1):
                delta += s
                s += column[b]
            for a in range(lo,hi):
                yield total + (delta << BITS)
                delta -= prefix
                prefix += column[a+1]
            return
        for a in range(lo,hi):
            s = 1+sum(column[1:a+1])
            delta = 0
            saved = column[a+1:]
            for b in range(a+1,k+1):
                old = column[b]
                column[b] += Z*s
                delta += Z*s
                s += old
                if b >= hi:
                    yield from visit(i+1,a,b,total+delta)
            column[a+1:] = saved
    yield from visit(0,0,1,1)


def all_small(limit):
    """Stream large connected components and test smaller ordinal sums."""
    require(14 <= limit <= 17, "streaming range")
    store = 14
    possible = [{1},{1}]
    checks = [None]+[test_function(n) for n in range(1,limit+1)]
    for n in range(2,limit+1):
        pool = set()
        test = checks[n]
        bigger = [(factor,checks[n+j]) for j in range(1,limit-n+1)
                  for factor in possible[j]] if n > store else []
        boards = 0
        for m in range(1,n//2+1):
            count = 0
            for value in indecomposable_values(m,n-m):
                if n <= store:
                    pool.add(value)
                else:
                    test(value)
                    for factor,check in bigger:
                        check(value*factor)
                count += 1
            require(count*(n-1) == comb(n-1,m)*comb(n-1,m-1), (n,m,count))
            boards += count
        for i in range(max(1,n-store),n//2+1):
            if n <= store:
                pool.update(a*b for a in possible[i] for b in possible[n-i])
            else:
                for a in possible[i]:
                    for b in possible[n-i]:
                        test(a*b)
        if n <= store:
            for value in pool:
                test(value)
            possible.append(pool)
        else:
            print("Size",n,"streamed connected boards",boards)
    print("All widths at most two through",limit,"points, stored H counts",
          *map(len,possible[1:]))


def beta(a,b):
    return Fraction(factorial(a-1)*factorial(b-1),factorial(a+b-1))


def bridge(m,k,r,q):
    return comb(k-1,q-1)*comb(m-1,r-1)*beta(q+r,m+k-q-r+1)


def family_checks():
    for m in range(1,7):
        for k in range(1,7):
            for r in range(1,m+1):
                for q in range(1,k+1):
                    data = width_values([0]*(m-r)+[q]*r,[k]*m,k)
                    require(linear_from_values(data) == bridge(m,k,r,q), (m,k,r,q))
    for h in (11,25,40,100):
        n = 2*h
        s = h-10
        delta = (1-Fraction(4*s,n-2)+Fraction(3*s*(s-1),(n-2)*(n-3)))
        val = bridge(h,h,2,10) + delta*Fraction(1,n*(n-1))
        require(val == linear_from_values(width_values([0]*(h-3)+[1,10,10],
                                                      [h]*h,h)), h)
    upper = sum(21*comb(9,a)*comb(2,b)*comb(a+b,a)*Fraction(10,19)**(1+a+b)
                for a in range(10) for b in range(3))
    require(upper < 4225 and 110*Fraction(50,99)**12 < Fraction(1,25), upper)
    print("Bridge and infinite-family checks passed")


def ideal_values(points,edges):
    """Generic zeta transform. Edges run from earlier to later cells."""
    n = len(points)
    ids = {x:i for i,x in enumerate(points)}
    require(n == len(ids), "duplicate cell")
    pred = [0]*n
    for u,v in edges:
        pred[ids[v]] |= 1 << ids[u]
    order = []
    used = 0
    ideals = {0:0}
    while len(order) < n:
        for i,p in enumerate(pred):
            bit = 1 << i
            if not (used & bit) and used & p == p:
                order.append(i)
                used |= bit
                for a in list(ideals):
                    if a & p == p:
                        ideals[a | bit] = len(ideals)
                break
        else:
            raise ArithmeticError("directed cycle")
    steps = []
    for i in order:
        bit = 1 << i
        steps.extend((ideals[a ^ bit],v) for a,v in ideals.items()
                     if a & bit and a ^ bit in ideals)
    w = [1]+[0]*(len(ideals)-1)
    vals = [0]
    for _ in range(n):
        for a,b in steps:
            w[b] += w[a]
        vals.append(w[ideals[used]])
    return vals


def cell_values(outer,inner,period=None,printed=False):
    ell = len(outer)
    mu = list(inner)+[0]*(ell-len(inner))
    points = [(i,j+(i if period is None else 0))
              for i,l in enumerate(outer) for j in range(mu[i]+1,l+1)]
    cells = set(points)
    edges = []
    for i,j in points:
        down = (i+1,j)
        if i+1 == ell and period is not None and not printed:
            down = (0,j+period)
        for v in ((i,j+1),down):
            if v in cells:
                edges.append(((i,j),v))
    if printed:
        for k in range(1,min(outer[0]-period,mu[-1])+1):
            edges.append(((0,mu[0]+period+k),(ell-1,mu[-1]+k)))
    return ideal_values(points,edges)


def cylinder_examples():
    for outer,inner,d,printed,target in (
            ([6,6,2,2,2],[5,3,1,1,0],4,False,Fraction(-1,840)),
            ([10,8,7],[4,4,1],3,True,Fraction(-1,3003))):
        vals = cell_values(outer,inner,d,printed)
        require(linear_from_values(vals) == target, (outer,vals))
        print("Cylinder", "printed" if printed else "weak", "c1 =",target)
        print("Values", *vals)
        print("Scaled coefficients", *scaled_polynomial(vals,0))


def shifted_formula(outer,inner):
    h = len(outer)-1
    p = len(inner)
    L = outer[0]
    if p == h+1:
        return beta(L-inner[-1]-h,h+1)
    val = beta(L-h,h+1)
    w = [0]*(h+1)
    for i in range(h,0,-1):
        u = inner[i-1] if i <= p else 1
        w[i] = int(i>p)-sum((-1)**(j-i)*w[j]*comb(outer[j]-u+j-i,j-i)
                             for j in range(i+1,h+1) if outer[j] >= u)
        require(w[i] >= 0,"negative path count")
        x = outer[i]
        val -= w[i]*Fraction(x+2*i-L,x+L)*beta(L-i,x+i)
    require(val >= (1 << (L-1))*beta(L,L), (outer,inner,val))
    return val


def periodic_formula(outer,inner,d):
    """Expand products with just one forward entry, retaining all signs."""
    ell = len(outer)
    n = sum(outer)-sum(inner)
    result = 0
    for i in range(ell):
        def lam(j):
            return outer[(i+j)%ell] - ((i+j)//ell)*d

        def mu(j):
            return inner[(i+j)%ell] - ((i+j)//ell)*d

        back = []
        for r in range(1,ell):
            row = []
            j = r-1
            while lam(r)-mu(j) >= r-j:
                row.append((j,comb(lam(r)-mu(j)-1,r-j-1)))
                j -= 1
            back.append(row)
        counts = {}
        for choice in product(*back):
            a = sum(r-j for r,(j,_) in enumerate(choice,1))
            perm = [a%ell]+[j%ell for j,_ in choice]
            if len(set(perm)) < ell:
                continue
            require(a <= n,"forward jump")
            w = (-1)**(a+sum(u>v for r,u in enumerate(perm) for v in perm[r+1:]))
            for _,count in choice:
                w *= count
            counts[a] = counts.get(a,0)+w
        for a,w in counts.items():
            require(w >= 0,(outer,inner,d,i,a,w))
            result += w*beta(lam(0)-mu(a),a+1)
    return result


def compare_shapes():
    rng = Random(737103)
    shifted = periodic = 0
    for _ in range(400):
        ell = rng.randint(1,7)
        outer = sorted(rng.sample(range(1,12),ell),reverse=True)
        p = rng.randint(0,ell)
        inner = [0]*p
        for i in reversed(range(p)):
            low = 1+inner[i+1] if i+1 < p else 1
            high = min(outer[i]-1,outer[i+1]) if i+1 < ell else outer[i]-1
            if low > high:
                break
            inner[i] = rng.randint(low,high)
        else:
            x = linear_from_values(cell_values(outer,inner))
            require(x == shifted_formula(outer,inner), (outer,inner,x))
            shifted += 1
        ell = rng.randint(1,4)
        d = rng.randint(1,5)
        inner = sorted(rng.choices(range(d+1),k=ell-1),reverse=True)+[0]
        outer = sorted(rng.choices(range(d+1),k=ell),reverse=True)
        shift = rng.randint(1,d+2)
        outer = [x+shift for x in outer]
        if any(a <= b for a,b in zip(outer,inner)):
            continue
        x = linear_from_values(cell_values(outer,inner,d))
        require(x == periodic_formula(outer,inner,d), (outer,inner,d,x))
        periodic += 1
    print("Direct comparisons, shifted and periodic",shifted,periodic)


def pair_checks():
    """Calculate the moving-column pair derivative separately from Section 7.3."""
    checked = 0
    for L in range(1,13):
        for p in range(L):
            for y in range(L):
                for x in range(max(1,p-y+1),L-y+1):
                    fsum = gsum = total = 0
                    vals = [0]
                    for k in range(L+x):
                        f = comb(L-1+k-p,L-1)
                        g = comb(x-1+y+k-p,x-1)
                        total += f*gsum-g*fsum
                        vals.append(total)
                        fsum += f
                        gsum += g
                    derivative = linear_from_values(vals)
                    predicted = ((-1)**y*Fraction(x+2*y-L,x+L)*beta(L-y,x+y))
                    for j in range(p+1,y+1):
                        diff = beta(L-j,j+1)-beta(L-j+1,j)
                        predicted += (-1)**(j-1)*comb(x-1+y-j,y-j)*diff
                    require(predicted == derivative,(L,p,y,x))
                    checked += 1
        require(shifted_formula(list(range(L,0,-1)),[]) ==
                (1 << (L-1))*beta(L,L), ("staircase",L))
    print("Pair derivatives tested",checked)


def paper_examples():
    outer,inner = [7,5,2,1],[3,1]
    require(shifted_formula(outer,inner) ==
            linear_from_values(cell_values(outer,inner)) ==
            Fraction(19,2520),"FMP Figure 9")
    outer,inner = [7,6,4,4],[3,1,1,0]
    require(periodic_formula(outer,inner,4) ==
            linear_from_values(cell_values(outer,inner,4)) ==
            Fraction(193,30030),"FMP Figure 7")
    require(cell_values([8,7,7,3,1],[6,6,6,0,0],6) ==
            cell_values([6,6,2,2,2],[5,3,1,1,0],4),"dual weak examples")
    print("FMP Figures 7 and 9 and the second weak example checked")


def main():
    width_example()
    for m,k in ((15,15),(15,30),(20,23),(28,18),(30,30)):
        minimum,board = explore(m,k,4,2000)
        print("Heuristic",m,k,"best nonzero c1 =",minimum)
        if minimum < 0:
            print("  Bounds", *board)
    family_checks()
    cylinder_examples()
    paper_examples()
    pair_checks()
    compare_shapes()
    two_edges(42)
    all_small(17)
    print("Verified")


if __name__ == "__main__":
    main()
