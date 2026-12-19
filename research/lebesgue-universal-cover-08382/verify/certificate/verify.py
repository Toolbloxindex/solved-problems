"""Check an area certificate for the planar universal covering problem."""
from functools import lru_cache
from math import isqrt, factorial
from pathlib import Path
import lzma
import struct
from multiprocessing import Pool

BITS = 64
S = 1 << BITS
S2 = S * S
S4 = S2 * S2
T = 1 << 160
M = 6
TARGET = 838200
NS = (0, 3, 5, 7, 9, 11)
K = 64
ND = 1536
D = 3*M-4
RESERVE = 1 << (4*BITS-39)
X = tuple(3*i-3 for i in range(M))
Y = tuple(3*i-2 for i in range(M))
A = tuple(3*i-4 for i in range(M))
ROOT = [7, 7, 0, 15, 15, 0, 10, 10, 0, 9, 9, 0, 9, 9][:D]
ANG = (0, 0, 30, 7, 9, 11)


def require(ok):
    if not ok:
        raise ValueError("certificate check failed")


def atan_inv(d):
    return sum((-1)**i * (T // ((2*i+1)*d**(2*i+1))) for i in range(40))


PI = 16*atan_inv(5) - 4*atan_inv(239)
require(31415*T//10000 + (1 << 36) < PI < 22*T//7)
require(7**96 * T < factorial(96))
require(5**81 > T)


def unit(n, d):
    """Approximate the unit vector at n*pi/d in units of 1/T."""
    z = ((n+d) % (2*d) - d) * PI // d
    u, v, p = T, 0, T
    for j in range(1, 96):
        p = p*z//(j*T)
        if j & 1:
            v += p if j % 4 == 1 else -p
        else:
            u += p if j % 4 == 0 else -p
    return u, v


def grid(n):
    if n == 0:
        return [(u//(2*T//S), v//(2*T//S)) for u, v in
                (unit(2*j, ND) for j in range(ND))]
    co = unit(1, 2*n)[0]
    require(co > 4*T//5)
    pts = []
    for i in range(n):
        cx, cy = unit(2*i+1, n)
        for j in range(K):
            u, v = unit(2*K*(2*i+1)-K+2*j, 2*K*n)
            pts.append(((u-cx*T//(2*co))//(T//S),
                        (v-cy*T//(2*co))//(T//S)))
    return pts


def prefix(g):
    a = [0]
    for j, (x, y) in enumerate(g):
        u, v = g[(j+1) % len(g)]
        a.append(a[-1]+x*v-y*u)
    return a


def pentagon(m):
    """Integer vertices, mirrored exactly. Validate them as a finite test set."""
    c = m*T//1000
    d = c - T//2
    h = isqrt(T*T-c*c)
    g = isqrt(T*T-d*d)
    p = (2*h-4*g)//5
    axes = [(d, -g), (c, -h), (T, 0), (c, h), (d, g), (-d, g)]
    centers = [(-d, p+g), (-T//2, p+g-h), (0, p)]
    pts = []
    for j in range(161):
        i, k = divmod(j, K)
        a, b = axes[2*i]
        r, s = axes[2*i+1]
        x, y = (K-k)*a+k*r, (K-k)*b+k*s
        length = isqrt(x*x+y*y)
        u, v = centers[i]
        xx = (S-4096)*(u+x*T//length)//T
        yy = (S-4096)*(v+y*T//length)//T
        pts.append((0 if j in (0, 160) else xx, yy))
    pts += [(-x, y) for x, y in pts[159:0:-1]]
    require(sum(y < 0 <= v for (_, y), (_, v)
                in zip(pts, pts[1:]+pts[:1])) == 1)
    for (x, y), (u, v) in zip(pts, pts[1:]+pts[:1]):
        require((x*x+y*y)*10000**2 < 5399**2*S2)
        require(all((x-r)**2+(y-s)**2 <= S2 for r, s in pts))
        det = x*v-y*u
        require(det > S2//10000)
        require(det**2*100**2 > 46**2*S2*((x-u)**2+(y-v)**2))
    return pts


REGULAR = tuple(grid(n) for n in NS)
PENTS = pentagon(770), pentagon(850)
# Normalized intervals in thirty-seconds of the full coordinate range.
FULL = ((0, 32),)*D
C, E, Q, H = (8, 24), (12, 20), (20, 28), (12, 16)
REGIONS = (
    (C, C, (0, 16), (18, 20), E, Q, E, E),
    (E, E, (16, 32), (16, 20), H, Q, E, H),
    (C, C, (0, 16), (18, 20), E, (4, 12), E, E),
    (E, E, (0, 16), (17, 18), (14, 16), Q, (16, 18), H),
    (E, (8, 12), (16, 32), (16, 20), H, Q, E, H),
    (E, E, (16, 32), (16, 20), H, (28, 32), E, H),
)
GUARD = S2 >> 42
RADIUS = (0, 0, 474, 487, 492, 494)


def prelim():
    """Prove the translation cutoffs before traversing the finite boxes."""
    for i in range(2, M):
        n = NS[i]
        c = unit(1, 2*n)[0] - (1 << 36)
        r = RADIUS[i]
        require(2*c*(1000-r) >= 1000*T)
        require(1000*T < 2*527*c)
        require(31415*r*r+200000*r*ROOT[X[i]] > TARGET*10000)
    require(31415*460**2+200000*460*20 > TARGET*10000)
    disk = REGULAR[0][::4]
    tri = REGULAR[1]
    for k in range(2049):
        a, b = unit(k, 6144)
        x, y = 7*S*a//(100*T), 7*S*b//(100*T)
        # A greedy selection of witnesses, checked by the signs below.
        pts = disk+[(x+u, y+v) for u, v in tri]
        pts.sort()
        poly = []
        for seq in (pts, reversed(pts)):
            j = len(poly)
            for u, v in seq:
                while len(poly) >= j+2:
                    p, q = poly[-2]
                    h, l = poly[-1]
                    if (h-p)*(v-q) > (l-q)*(u-p):
                        break
                    poly.pop()
                poly.append((u, v))
            poly.pop()
        require(all(p*v-q*u > 0 for (p, q), (u, v)
                    in zip(poly, poly[1:]+poly[:1])))
        require(sum(q < 0 <= v for (_, q), (_, v)
                    in zip(poly, poly[1:]+poly[:1])) == 1)
        require(prefix(poly)[-1]*10**6*25000**2 > 2*TARGET*S2*25001**2)


@lru_cache(None)
def axis(j, k, b):
    l, r = REGION[j]
    center = 2*b*l + (r-l)*(2*k+1)
    z = 32*b
    if j % 3 == 2:
        t = z*ANGLES[(j+4)//3]
        c, s = unit(center, t)
        return c//(T//S), s//(T//S), PI*S*(r-l)//(T*t)
    return LIMITS[j]*(center-z)*S//(100*z), LIMITS[j]*(r-l)*S//(100*z)


@lru_cache(120000)
def radial(i, j, c, s):
    x, y = GRID[i][j]
    u, v = (c*x-s*y) >> BITS, (s*x+c*y) >> BITS
    return u, v, isqrt(u*u+v*v)+1


def coordinates(box):
    """Return center poses and half widths, with translation units of 1/S."""
    tab = [(0, 0, S, 0, 0, 0, 0, 0)]
    widths = []
    for i in range(1, M):
        j = X[i]
        x, h = axis(j, *box[j])
        y, k = axis(j+1, *box[j+1])
        if i >= 2:
            c, s, w = axis(j-1, *box[j-1])
            widths.append(w)
        else:
            c, s, w = S, 0, 0
        tab.append((x, y, c, s, h, k, w, isqrt(h*h+k*k)+1))
        widths.extend((h, k))
    return tab, widths


def positive(c, g, h, active, rows=None, bound=None):
    """Minimize over signs, eliminating a variable of fixed slope when possible."""
    if rows is None:
        rows = [sum(map(abs, row)) for row in h]
        bound = sum(rows)//2
    while active:
        if c <= 0:
            return False
        high = score = -1
        fixed = other = -1
        total = bound
        for i in active:
            a = abs(g[i])
            total += a
            if a >= rows[i]:
                if a > high:
                    high, fixed = a, i
            elif rows[i] > score:
                score, other = rows[i], i
        if c > total:
            return True
        i = fixed if fixed >= 0 else other
        active.remove(i)
        bound -= rows[i]
        sign = -1 if g[i] >= 0 else 1
        for j in active:
            v = h[i][j]
            if v:
                rows[j] -= abs(v)
                g[j] += sign*v
        if fixed < 0:
            alt = g.copy()
            for j in active:
                alt[j] -= 2*sign*h[i][j]
            if not positive(c+abs(g[i]), alt, h, active.copy(), rows.copy(), bound):
                return False
        c -= abs(g[i])
    return c > 0


def fan(runs, tab, weight, grad, hess):
    """Validate one turn, add the weighted terms and return the constant."""
    e = []
    wraps = 0
    base = 0
    for code, stop in runs:
        i, start = divmod(code, 2048)
        require(i < M and start < SIZE[i] and stop < SIZE[i])
        x, y, c, s, h, k, w, radius = tab[i]
        l, m, q = radial(i, start, c, s)
        u, v, p = radial(i, stop, c, s)
        path = SUM[i]
        base += path[stop]-path[start] + (path[-1] if stop < start else 0)
        base += x*(v-m)-y*(u-l)
        # Each run spans less than one full turn around the origin.
        if start != stop:
            lo, hi = y+m, y+v
            first = lo < 0 or (lo == 0 and x+l < 0)
            last = hi < 0 or (hi == 0 and x+u < 0)
            if first != last:
                wraps += first
            else:
                wraps += (x+l)*hi < (x+u)*lo
        e.append((i, x, y, h, k, w, radius, u, v, p, l, m, q))
    ax = [0]*D
    cur = [0]*M
    rem = 0
    i, x, y, h, k, w, r, u, v, p, l, m, q = e[-1]
    for nxt in e:
        j, a, b, H, K0, W, R, U, V, P, L, B, Q = nxt
        require(i != j)
        xv, yv, xw, yw = x+u, y+v, a+L, b+B
        det = xv*yw-yv*xw
        base += det
        # The rotating vectors at this join are (u,v) and (L,B).
        loss = h*abs(yw)+k*abs(xw)+H*abs(yv)+K0*abs(xv)
        loss += (w*abs(u*xw+v*yw)+W*abs(L*xv+B*yv)) >> BITS
        loss += (27*(w*w*(isqrt(xw*xw+yw*yw)+1)
                     + W*W*(isqrt(xv*xv+yv*yv)+1)))//(100*S)
        loss += (r+((w*p) >> BITS))*(R+((W*Q) >> BITS))
        require(det > loss+GUARD)
        wraps += (yv < 0 or (yv == 0 and xv < 0)) and (yw > 0 or (yw == 0 and xw > 0))
        # Translation terms of (2) and mixed terms of (2) and (4).
        if i:
            ix, iy = X[i], Y[i]
            ax[ix] += v-m+yw
            ax[iy] += l-u-xw
        if j:
            jx, jy = X[j], Y[j]
            ax[jx] -= yv
            ax[jy] += xv
        if i and j:
            hess[ix][jy] += weight
            hess[jx][iy] -= weight
            rem += 27*(w*w*(H+K0)+W*W*(h+k))*S
            rem += 15*w*W*(w+W)*S
            if i >= 2:
                hess[A[i]][jx] -= weight*u
                hess[A[i]][jy] -= weight*v
            if j >= 2:
                hess[A[j]][ix] += weight*L
                hess[A[j]][iy] += weight*B
            if i >= 2 and j >= 2:
                hess[A[i]][A[j]] += weight*(u*B-v*L)
        # Account for the internal edges and the outgoing join together.
        if i >= 2:
            t = A[i]
            ax[t] += u*(x-xw)+v*(y-yw)-l*x-m*y
            cur[i] += u*(yw-y)-v*(xw-x)+l*y-m*x
            hess[t][ix] += weight*(u-l)
            hess[t][iy] += weight*(v-m)
            rem += 51*w*w*(h*abs(v-m)+k*abs(u-l))
            rem += (100*w**3*(h*abs(u-l)+k*abs(v-m)))//(6*S)
        if j >= 2:
            ax[A[j]] += L*xv+B*yv
            cur[j] += xv*B-yv*L
        i, x, y, h, k, w, r, u, v, p, l, m, q = nxt
    require(wraps == 1)
    # Apply (3) after collecting sine and cosine coefficients by body.
    for i in range(2, M):
        w = tab[i][6]
        rem += max(0, cur[i])*w*w*50 + 100*abs(ax[A[i]])*w**3//(6*S)
    for j in range(D):
        grad[j] += weight*ax[j]
    return (base*S2-rem//100-RESERVE)*weight


def certify(data, offset, n, box):
    """Combine the lower polynomials and prove (6) on a leaf."""
    tab, w = coordinates(box)
    h = [[0]*D for _ in range(D)]
    g = [0]*D
    c = 0
    total = 0
    for _ in range(n):
        k = data[offset]
        offset += 1
        require(2 <= k <= 64)
        weight = 1
        if n > 1:
            weight, = struct.unpack_from('<I', data, offset)
            offset += 4
        require(weight > 0)
        total += weight
        end = offset+4*k
        c += fan(struct.iter_unpack('<HH', data[offset:end]), tab, weight, g, h)
        offset = end
    c -= (2*S4*total*TARGET+999999)//1000000
    # Change every variable to the interval [-1,1] and scale to S**4.
    for i in range(D):
        require(h[i][i] == 0)
        g[i] *= w[i]*(S2 if i % 3 != 2 else S)
        for j in range(i):
            v = h[i][j]+h[j][i]
            if v:
                v *= w[i]*w[j]
                if i % 3 != 2:
                    v *= S
                if j % 3 != 2:
                    v *= S
            h[i][j] = h[j][i] = v
    require(positive(c, g, h, list(range(D))))
    return offset


def check(part):
    global GRID, SUM, SIZE, REGION, ANGLES, LIMITS
    index, data = part
    axis.cache_clear()
    radial.cache_clear()
    stack = [[(0, 1)]*D]
    if index < 4:
        GRID = REGULAR
        REGION = FULL
        ANGLES = ANG
        LIMITS = ROOT
        stack[0][:2] = [(index & 1, 2), (index >> 1, 2)]
    else:
        GRID = REGULAR[:4]+(PENTS[int(index in (5, 8, 9))], REGULAR[4])
        REGION = REGIONS[index-4]+FULL[8:]
        ANGLES = (0, 0, 30, 7, 1, 9)
        LIMITS = ROOT[:9]+[20, 20, 0, 9, 9]
    SUM = tuple(prefix(g) for g in GRID)
    SIZE = tuple(map(len, GRID))
    pos = count = fans = depth = links = 0
    while stack:
        box = stack.pop()
        token = data[pos]
        pos += 1
        if token < D:
            k, b = box[token]
            require(b < (1 << 32))
            right = box.copy()
            right[token] = 2*k+1, 2*b
            box[token] = 2*k, 2*b
            stack.extend((right, box))
        elif token in (31, 29, 27, 25, 23, 21):
            require(index < 4)
            for (l, r), (k, b) in zip(REGIONS[(31-token)//2], box):
                require(l*b <= 32*k and 32*(k+1) <= r*b)
            links += 1
        else:
            require(32 < token <= 96)
            count += 1
            fans += token-32
            depth = max(depth, sum(b.bit_length()-1 for _, b in box))
            try:
                pos = certify(data, pos, token-32, box)
            except Exception:
                print("failure in block", index, "at leaf", count, "offset", pos, "box", box)
                raise
    require(pos == len(data))
    return count, fans, links, depth


POSES = (
        (-2301541420, -1301259476,
         10181779556, 25439318467, -4163523966,
         226905805862, 3776836860, -12524669373,
         112718900, 643908665, 363193754,
         156671841735, -3351115402, -4268475335),
        (-3082170637, -1131781384,
         10925039707, 25033993016, -4614028317,
         227906280836, 3874418371, -12455554620,
         414757926, 571059041, 228833969,
         157056011759, -3349086679, -4211632827,
         75555753077, 3721528063, -465839336),
        (1820310955, -3501310741,
         15459176622, 25552868959, -5241734846,
         233520035146, 5274538001, -12201354314,
         111108078754, 542286075, -1043787915,
         44956055032, 301955860, 5096925463,
         799993636757, 315367758, -607343470),
        (-2448616398, -1227439682,
         9789202283, 25426754497, -4024867088,
         226363257176, 3611871394, -12551874241,
         130104582, 679714842, 336297860,
         157348624555, -3423096172, -4195136021,
         102914749056, 1480249009, 1707924408),
        (-3339442666, -913758371,
         9608038741, 25105940242, -4131863154,
         226177720274, 3378185018, -12547396265,
         484724657, 722399385, 144186584,
         157604322956, -3235036781, -4130753892,
         75327697645, 3749724229, -466223142,
         67064181208, 482895863, 99901170,
         114561386942, 2083962664, 560128218),
        (3858381013, -9148612354,
         56539546675, 15078281830, -17698866110,
         232143913017, 5326309234, -12553159880,
         -59862530, -1100994354, 2620099200,
         129119725795, 327155328, -4346212600,
         164439980030, 12959657761, -21574029894),
        (-2301523969, -1301246875,
         10181811828, 25439354068, -4163537228,
         226905650785, 3776816849, -12524670545,
         112659288, 643922259, 363214371,
         156671742730, -3351105458, -4268476501,
         495906385888, 21814449291, 2255890065),
        (-7798240051, 2904935361,
         36762286785, 19696639615, -13436392375,
         224195669525, 2682548670, -10345156968,
         -3924244536, 553825906, 208874309,
         152771636245, -3404754239, -4155440227,
         159104196235, 12190806212, -20257498937,
         510581059933, 18430720602, -5267571219),
)

EXTRAS = ((), (13,), (15,), (17,), (13, 15, 17), (770,), (850,), (770, 850))
FINE = 4096


def fine_points(n, pose):
    """Integer approximations for a specified placement, only for diagnostics."""
    if not n:
        x, y = T, 0
        a, b = unit(1, 12*FINE)
        for _ in range(24*FINE):
            yield x//(2*T//S), y//(2*T//S)
            x, y = (x*a-y*b)//T, (x*b+y*a)//T
        return
    den = 10**12
    theta, dx, dy = pose
    dx, dy = dx*T//den, dy*T//den
    if n in (770, 850):
        a, b = unit(theta, den)
        for x, y in PENTS[int(n == 850)]:
            yield (a*x-b*y+S*dx)//T, (a*y+b*x+S*dy)//T
        return
    co = unit(1, 2*n)[0]
    a, b = unit(1, n*FINE)
    for i in range(n):
        pos = (2*i+1)*den+theta*n
        u, v = unit(pos, n*den)
        h, k = dx-u*T//(2*co), dy-v*T//(2*co)
        x, y = unit(2*pos-den, 2*n*den)
        for _ in range(FINE):
            yield (h+x)//(T//S), (k+y)//(T//S)
            x, y = (x*a-y*b)//T, (x*b+y*a)//T


def turn(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def asymmetric_extension(points):
    """Verify a larger polygon with two distinct, uniquely shortest edges."""
    a, b = points[:2]
    z = ((a[0]+b[0])//2, (a[1]+b[1])//2-(S >> 20))
    poly = [a, z]+points[1:]
    require(len(set(poly)) == 321)
    lengths = []
    for u, v in zip(poly, poly[1:]+poly[:1]):
        require(all(turn(u, v, p) > 0 for p in poly if p != u and p != v))
        lengths.append((u[0]-v[0])**2+(u[1]-v[1])**2)
    require(lengths[0] < lengths[1] < min(lengths[2:]))
    diameter2 = max((x-u)**2+(y-v)**2 for x, y in poly for u, v in poly)
    require((10**14-1)**2*S2 < 10**28*diameter2 <= 10**28*S2)


def one_turn(points):
    require(all(x*v > y*u for (x, y), (u, v)
                in zip(points, points[1:]+points[:1])))
    require(sum(y < 0 <= v for (_, y), (_, v)
                in zip(points, points[1:]+points[:1])) == 1)


def diagnostic(item):
    """Enclose the true hull area at one explicit pose. No optimality assumption."""
    j, params = item
    orders = NS+EXTRAS[j]
    require(len(params) == 3*len(orders)-4)
    points = list(fine_points(0, ()))
    for i, n in enumerate(orders[1:], 1):
        p = (0, *params[:2]) if i == 1 else params[3*i-4:3*i-1]
        points.extend(fine_points(n, p))
    points.sort()
    poly = []
    for seq in (points, reversed(points)):
        k = len(poly)
        for p in seq:
            while len(poly) >= k+2 and turn(poly[-2], poly[-1], p) <= 0:
                poly.pop()
            poly.append(p)
        poly.pop()
    one_turn(poly)
    one_turn([(u-x, v-y) for (x, y), (u, v) in zip(poly, poly[1:]+poly[:1])])
    # Verify a disk and all samples are inside the polygon.
    for (x, y), (u, v) in zip(poly, poly[1:]+poly[:1]):
        require((x*v-y*u)**2*100**2 > 49**2*S2*((x-u)**2+(y-v)**2))
    for p in points:
        l, r = 0, len(poly)-1
        while r-l > 1:
            m = (l+r)//2
            if turn(poly[0], poly[m], p) >= 0:
                l = m
            else:
                r = m
        require(turn(poly[0], poly[l], p) >= 0 and turn(poly[l], poly[r], p) >= 0
                and turn(poly[r], poly[0], p) >= 0)
    twice = prefix(poly)[-1]
    lo = twice*10**10*(10**15)**2//(2*S2*(10**15+1)**2)
    hi = 1+twice*10**10*(10**9+18)**2//(2*S2*10**18)
    return lo, hi


def verify():
    for points in PENTS:
        asymmetric_extension(points)
    prelim()
    data = lzma.decompress(Path(__file__).with_name('tree.xz').read_bytes())
    sizes = struct.unpack_from('<10I', data)
    require(sum(sizes)+40 == len(data))
    jobs = []
    pos = 40
    for i, size in enumerate(sizes):
        jobs.append((i, data[pos:pos+size]))
        pos += size
    del data
    with Pool(4) as pool:
        results = pool.map(check, jobs, 1)
        bounds = pool.map(diagnostic, enumerate(POSES), 1)
    for extra, (lo, hi) in zip(EXTRAS, bounds):
        print("Placement with extras", extra, "area endpoints / 10^10", lo, hi)
    leaves, fans, links, depths = zip(*results)
    print("Polygon leaves by block", *leaves)
    print("Total polygon leaves", sum(leaves), "fans", sum(fans), "links", sum(links))
    print("Maximum polygon depth", max(depths))
    print("Verified strict lower bound", TARGET, "/ 1000000")


if __name__ == '__main__':
    verify()
