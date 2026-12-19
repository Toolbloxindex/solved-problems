"""Integer certificates for convex covers of unit arcs, with signed support sums."""
from fractions import Fraction as F
from math import gcd, isqrt
from io import BytesIO
import lzma
import os
from pathlib import Path
import traceback

GRID = 10**10
UNIT = 10**60


def check(ok):
    if not ok:
        raise ValueError("certificate check failed")


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def shape(sides):
    """Check all side intersections and generate every positive triple."""
    n = len(sides)
    verts = []
    for i, a in enumerate(sides):
        b = sides[(i + 1) % n]
        d = det(a, b)
        check(d > 0)
        x = F(a[2]*b[1] - a[1]*b[2], d)
        y = F(a[0]*b[2] - a[2]*b[0], d)
        for j, (u, v, h) in enumerate(sides):
            if j in (i, (i + 1) % n):
                check(x*u + y*v == h)
            else:
                check(x*u + y*v < h)
        verts.append((x, y))
    check(any((x-u)**2 + (y-v)**2 >= 1
              for x, y in verts for u, v in verts))
    area = sum(det(verts[i-1], verts[i]) for i in range(n))/2
    check(area > 0)
    triples = []
    for i, a in enumerate(sides):
        for j in range(i+1, n):
            b = sides[j]
            check(det(a, b) != 0)
            for c in sides[j+1:]:
                t, u, v = det(b, c), det(c, a), det(a, b)
                if t*u > 0 and t*v > 0:
                    weights = abs(t), abs(u), abs(v)
                    h = 0
                    vec = []
                    for w, (x, y, z) in zip(weights, (a, b, c)):
                        vec.append((w*x, w*y))
                        h += w*z
                    check(h > 0 and sum(x for x, y in vec) == 0
                          and sum(y for x, y in vec) == 0)
                    triples.append((h, vec))
    check(triples)
    return area, triples


SINE = 10**30


def slope_key(a, b):
    """Use a sorting hint, then check every adjacent pair exactly in chain."""
    g = gcd(a, b)
    a, b = a//g, b//g
    step = isqrt((SINE*a)**2 // (a*a+b*b))
    return (a*SINE//b, a, b, -step if a < 0 else step)


def placed(triple, a, b, sign):
    """Clear the common positive denominator of the transformed inequality."""
    d, p, q = b*b + a*a, b*b - a*a, 2*a*b
    check(d > 0 and p*p + q*q == d*d)
    check((sign*p)*p - (-sign*q)*q == sign*d*d)
    h, vec = triple
    terms = []
    for x, y in vec:
        u, v = sign*(p*x - q*y), q*x + p*y
        side = int(u < 0)
        slope = slope_key(v, abs(u)) if u else None
        terms.append((side, slope, abs(u), v))
    return d*h, terms


def chain(rays, bottom, box, D, budget):
    """Lower bound for the minimum of adjusted ordinate plus depth."""
    # Leave space for rounding when proposing integer depths.
    B = budget - 8
    low, high = box
    for s in box:
        if s is not None:
            rays.setdefault(s, (0, 0))
    if high is None:
        D = max(D, sum(x for x, y in rays.values()))
    order = sorted(rays)
    for a, b in zip(order, order[1:]):
        check(a[1]*b[2] < b[1]*a[2])
    increments = [rays[s] for s in order]
    n = len(order)
    k = order.index(low) + 1 if low is not None else 0
    m = order.index(high) if high is not None else n
    check(0 <= k <= m <= n and 0 <= D < B)
    C = isqrt(B*B - D*D)
    delta = isqrt(3*(B*B - D*D))
    bounds = [max(0, min(D, (D + delta)//2)), max(0, (D - delta)//2)]
    steps = [B*s[3]//SINE for s in order]

    # Candidate choice only. Feasibility is checked at each index below.
    def preferred(i, outer, inner):
        t = steps[i]
        if not outer:
            return t
        mid = bounds[inner]
        if t < 0:
            return max(0, min(D+t, mid))
        return min(D, max(t, mid))

    U, V = 0, bottom
    outer_vectors = []
    limit = budget*budget
    best = None
    for j in range(n+1):
        inner, outer = j >= k, j <= m
        x = 0
        if j:
            left = preferred(j-1, outer, inner)
            right = preferred(j, outer, inner) if j < n else B
            if j == n and outer:
                right = D
            x = max(left, min(U, right))
        check(abs(x) <= B)
        y = V
        # Use the preceding contact for an increase, the next for a decrease.
        if x != U:
            i = j-1 if x > U else j
            check(0 <= i < n)
            s = order[i]
            y += ((x-U)*s[1])//s[2]
        d = isqrt(B*B - x*x)
        if outer:
            check(0 <= x <= D)
            d = min(d if inner else 2*C+d, C+isqrt(B*B - (D-x)**2))
        # Test every required norm directly for the proposed vector (x, -d).
        if inner:
            check(x*x + d*d <= limit)
        if outer:
            for a, b in outer_vectors:
                dx, dy = x-a, d-b
                check(dx*dx + dy*dy <= limit)
            outer_vectors.append((x, d))
        if best is None or y+d < best:
            best = y+d
        if j < n:
            dx, dy = increments[j]
            U += dx
            V += dy
    return best


def leaf(data, path, boxes, boost):
    exponent, *data = data
    check(3 <= exponent <= 10)
    unit = UNIT * 10**(10-exponent)
    check(len(data) >= 4 and len(data) % 2 == 0 and min(data[:2]) >= 0)
    B = bottom = 0
    rays = [{}, {}]
    for i, w in zip(data[2::2], data[3::2]):
        index, other = divmod(i, 16)
        check(0 <= index < len(path) and w > 0)
        menu, selected = path[index]
        check(other <= len(menu))
        h, terms = menu[selected]
        # On this branch the selected normalized support sum is maximal.
        # Subtraction is allowed if the net right side stays positive.
        c = boost if other else 0
        mult = (1+c)*w*unit//h
        part = mult*h
        blocks = [(mult, terms)]
        if other:
            k, alternative = menu[other-1]
            sub = c*w*unit//k
            part -= sub*k
            blocks.append((-sub, alternative))
        check(mult > 0 and part > 0)
        B += part
        for factor, block in blocks:
            for side, s, x, y in block:
                if s is None:
                    if y < 0:
                        bottom += factor*y
                else:
                    a, b = rays[side].get(s, (0, 0))
                    rays[side][s] = (a+factor*x, b+factor*y)
    # Assign contacts by the original direction, even for negative factors.
    R = chain(rays[0], bottom, boxes[0], data[0]*unit, B)
    L = chain(rays[1], 0, boxes[1], data[1]*unit, B)
    check(R + L >= 0)


def records(file):
    """Read exactly one XZ stream. Reject truncation and any trailing bytes."""
    decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ)
    pending = b""
    while not decoder.eof:
        chunk = file.read(32768)
        check(chunk)
        lines = (pending + decoder.decompress(chunk)).split(b"\n")
        pending = lines.pop()
        yield from lines
    check(not pending and not decoder.unused_data and not file.read(1))


def verify(f, triples, direct, boost, residue=0, modulus=1):
    """Traverse one complete tree in preorder with local path and order state."""
    path = []
    boxes = [(None, None), (None, None)]
    check(0 <= residue < modulus)
    count = [0, 0, 0, 0]
    checked = 0

    def visit():
        nonlocal checked
        op, *fields = next(f).split()
        vals = list(map(int, fields))
        if op == b'A':
            a, b, sign = vals
            check(sign == 1 or (not direct and sign == -1))
            count[0] += 1
            count[3] += int(sign < 0)
            menu = [placed(triple, a, b, sign) for triple in triples]
            for i in range(len(menu)):
                path.append((menu, i))
                visit()
                path.pop()
        elif op == b'S':
            side, num = vals
            check(side in (0, 1))
            lo, hi = boxes[side]
            s = slope_key(num, GRID)
            check(lo is None or lo[1]*s[2] < s[1]*lo[2])
            check(hi is None or s[1]*hi[2] < hi[1]*s[2])
            count[1] += 1
            boxes[side] = lo, s
            visit()
            boxes[side] = s, hi
            visit()
            boxes[side] = lo, hi
        else:
            check(op == b'L')
            if count[2] % modulus == residue:
                leaf(vals, path, boxes, boost)
                checked += 1
            count[2] += 1

    visit()
    check(not path and boxes == [(None, None), (None, None)])
    check(next(f, None) is None)
    check(count[2] == 1 + count[1] + (len(triples)-1)*count[0])
    check(checked == len(range(residue, count[2], modulus)))
    return tuple(count)


E_SIDES = (
    (-9863871084, -1644398750, 0),
    (-677858970, -9976998908, -149980980),
    (0, -10000000000, 0),
    (7527631592, 6582914447, 5593803954),
    (6801810519, 7330441573, 5166013110),
    (4431730526, 8964360799, 4550885018),
)

S_SIDES = (
    (-9877594695, -1559847120, 0),
    (-8917819243, -4524654677, -465320774),
    (0, -10000000000, 0),
    (7494113298, 6621047188, 5064821967),
    (6690947811, 7431770811, 4772743583),
    (5198858039, 8542357701, 5061238490),
)


def earlier(parameters, offsets, expected):
    """Recompute a comparison area from rational unit normals and offsets."""
    sides = []
    for (a, b), (h, k) in zip(parameters, offsets):
        sides.append(((b*b-a*a)*k, 2*a*b*k, h*(b*b+a*a)))
    area, _ = shape(sides)
    check(area == expected)
    return area


def job(label, sides, bound, expected, boost, old, lower, percent, previous):
    check(label in ("E", "S") and boost >= 0)
    area, triples = shape(sides)
    target = F(bound, 10**6)
    check(area < target < previous < old)
    check(100*(old-target) > percent*(old-lower))
    print("Checking M_" + label, "with area", area, flush=True)
    data = Path(label + ".xz").read_bytes()
    return label, target, bound, expected, triples, boost, data


def part(task, residue, modulus):
    label, _, _, expected, triples, boost, data = task
    with BytesIO(data) as file:
        counts = verify(records(file), triples, label == "S", boost, residue, modulus)
    check(counts == expected)


def replay(full, proper):
    # All four processes see the same immutable compressed bytes.
    children = []
    statuses = []
    try:
        for args in [(proper, 0, 1), (full, 1, 3), (full, 2, 3)]:
            pid = os.fork()
            if pid == 0:
                try:
                    part(*args)
                except BaseException:
                    traceback.print_exc()
                    os._exit(1)
                os._exit(0)
            children.append(pid)
        part(full, 0, 3)
    finally:
        for pid in children:
            statuses.append(os.waitpid(pid, 0)[1])
    check(statuses == [0, 0, 0])
    for label, target, bound, counts, _, _, _ in (full, proper):
        print("Placements, splits, leaves, reflected placements", *counts)
        print(f"Verified M_{label} < {target} = 0.{bound:06d}", flush=True)


if __name__ == "__main__":
    keller = earlier(
        [(-631, 58), (-1, 1), (7, 16), (37, 56)],
        [(0, 1), (0, 1), (130783, 250000), (446199, 1000000)],
        F(7170601298323360123534337, 29109471743520000000000000))
    blanco = earlier(
        [(-28076, 1851), (-1, 1), (856, 1997), (337, 635)],
        [(0, 1), (0, 1), (98801, 200000), (493577, 1000000)],
        F(317782408562042256759696368212683994370699,
          1237950246312769767926301266911000000000000))
    full = job("E", E_SIDES, 243900, (132423, 61212, 723328, 74544), 10,
        keller, F(239, 1000), 33, F(4899, 20000))
    proper = job("S", S_SIDES, 248490, (25973, 12919, 142785, 0), 8,
        blanco, F(1207, 5000), 53, F(1017, 4000))
    replay(full, proper)
