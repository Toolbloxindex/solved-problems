"""Verification of both activity intervals by signed envelope inequalities."""
from array import array
from bisect import bisect_right
from hashlib import sha256
from lzma import decompress
from pathlib import Path
import sys
import os

from words import deletion_rows

Q = 10**17
ERR = 2000
SLOPES = (-870, -370, -140, 0, 115, 220, 300, 370, 450, 540, 650, 790, 1000)
TABLES = (
    (13, 27, 10, 3908, SLOPES[3:], "lower.xz",
     "d5601ad6e720472d0424d5febe7e565845686cfad6d5c3aff319ab42118c579c"),
    (19, 139, 50, 344592, SLOPES, "upper.xz",
     "ac674589c1e5ac78cce3405074605477f80c81535a74b70cf99f40a852018fd8"),
)


def log_lower(a, b):
    """For a >= b > 0 return a lower bound for Q times log(a/b)."""
    shift = 0
    while a >= 2*b:
        b *= 2
        shift += 1
    return shift*LOG2 + series(a-b, a+b)


def series(a, b):
    x = a*Q//b
    step = x*x//Q
    t = x
    total = 0
    for j in range(1, 48, 2):
        total += t//j
        t = t*step//Q
    return 2*total


LOG2 = series(1, 3)


def decode(name, digest, n, k):
    data = decompress(Path(name).read_bytes())
    assert len(data) == 4*n*(k+1) and sha256(data).hexdigest() == digest
    ordered = bytearray(len(data))
    for j in range(4):
        ordered[j::4] = data[j*n*(k+1):(j+1)*n*(k+1)]
    values = array("i")
    assert values.itemsize == 4
    values.frombytes(ordered)
    if sys.byteorder == "big":
        values.byteswap()
    for i in range(n):
        pos = n+i*k
        values[pos] += 2*values[i]
        values[pos+1] += values[pos]
        for j in range(pos+2, pos+k):
            values[j] += 2*values[j-1]-values[j-2]
    assert min(values) > 0
    return values


def hull(w, intercepts, slopes, shift):
    starts = []
    lines = []
    for r, a in zip(slopes, intercepts):
        c = r*w
        a = a*(1000*Q) + max(c, 0)*ERR - min(c, 0)*(shift+ERR)
        while lines:
            x, y = lines[-1]
            cut = (a-x)//(c-y)
            if not starts or cut > starts[-1]:
                starts.append(cut)
                break
            starts.pop()
            lines.pop()
        lines.append((a, c))
    return starts, lines


def check(rows, values, n, slopes, shift, D, end, m, s, begin, finish):
    k = len(slopes)
    zero = slopes.index(0)
    unit = D*Q*1000
    worst = 0
    tests = 0
    limit = m[end]+ERR
    cache = {}
    for t in range(begin, finish):
        w = values[t]
        assert 4*min(values[n+t*k:n+(t+1)*k]) >= w
        totals = [0]*k
        for child in rows[t]:
            pos = n+child*k
            if child not in cache:
                if len(cache) > 18000:
                    cache.clear()
                cache[child] = hull(values[child], values[pos:pos+k], slopes, shift)
            starts, lines = cache[child]
            tests += k
            for j, r in enumerate(slopes):
                b = r*w
                db = D*b
                base = -db*limit if b < 0 else 0
                extra = ERR if b < 0 else 0
                lo = 0
                hi = end
                right = 0
                # Save the two endpoint bounds using the lines that passed.
                # A boundary left at its initial value needs no tail test.
                while hi-lo > 1:
                    i = (hi+lo)//2
                    a, c = lines[bisect_right(starts, -s[i])]
                    h = a+c*s[i]
                    x = db*(m[i]+extra)
                    y = max(i*h, base+x)
                    if (D-i)*y >= i*(D*Q)*(b+c):
                        lo = i
                        left = y-x
                        slope = c
                        height = h
                    else:
                        hi = i
                        right = y-x
                if lo:
                    middle = hi*max(0, height-min(0, slope)*(s[lo]+ERR-s[hi]))
                    middle -= db*(m[lo] if b >= 0 else m[hi]+ERR)
                    bound = max(left, right, middle)
                else:
                    middle = values[pos+zero]*(1000*Q)-min(0, db)*(m[1]+ERR)
                    bound = max(middle, right)
                totals[j] += max(base, bound) + 32*D*abs(db)*ERR
        for j, total in enumerate(totals):
            a = values[n+t*k+j]*unit
            worst = max(worst, (total*10**9+a-1)//a)
            assert total*10000 <= 9999*a, (t, j, worst, total, a, w)
    print("Rows", begin, finish, "tests", tests, "max ppb", worst, flush=True)


def run(depth, a, b, n, slopes, name, digest):
    rows = deletion_rows(depth)
    assert len(rows) == n
    values = decode(name, digest, n, len(slopes))
    mult = 1200 if depth == 19 else 2000
    D, end = (a+b)*mult, a*mult
    m = [log_lower(D, D-i) for i in range(end+1)]
    s = [0]+[log_lower(a*(D-i), b*i) for i in range(1, end+1)]
    shift = log_lower(10*a, 27*b)
    workers = 3 if depth == 19 else 1
    children = []
    for i in range(workers):
        pid = os.fork()
        if pid == 0:
            try:
                check(rows, values, n, slopes, shift, D, end, m, s,
                      n*i//workers, n*(i+1)//workers)
            except BaseException:
                sys.excepthook(*sys.exc_info())
                os._exit(1)
            os._exit(0)
        children.append(pid)
    statuses = [os.waitpid(child, 0)[1] for child in children]
    assert not any(statuses)


if __name__ == "__main__":
    for table in TABLES:
        run(*table)
