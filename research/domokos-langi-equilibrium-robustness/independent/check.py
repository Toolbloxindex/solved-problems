"""Independent chord/segment checks for the reviewed polygon claims."""
from fractions import Fraction as Q
from math import acos, cos, pi, sin, sqrt
from random import Random


def bisect(function, low, high, steps=50):
    assert function(low) <= 0 <= function(high), (low, high)
    for _ in range(steps):
        mid = (low + high) / 2
        if function(mid) < 0:
            low = mid
        else:
            high = mid
    return low, high


def atan_bounds(x):
    total = sum((-1)**k * x**(2*k+1) / (2*k+1) for k in range(60))
    return total, total + x**121 / 121


def exact_square():
    # arctan(1/2)+arctan(1/3)=pi/4 by the tangent addition identity.
    a, b = atan_bounds(Q(1, 2))
    c, d = atan_bounds(Q(1, 3))
    lo, hi = bisect(lambda r: 24*(r-1)-r**3, Q(1), Q(21, 20), 140)
    assert Q('0.05891920564593581') < (1-b-d)*lo**2/4
    assert (1-a-c)*hi**2/4 < Q('0.05891920564593582')
    assert 3/Q(11,10)**2 - 2*Q(11,10)*(Q(11,7)-1) - Q(11,10)**2/Q(18,10) > 0
    assert 3*Q(7,16)/Q(11,10)**2 > Q(11,20)
    assert 3*Q(487,1280)/Q(27,20)**2 > Q(11,20)
    print('Independent rational square enclosure and three derivative bounds: passed')


def cap(a, b, angle):
    if b > a:
        w, j, i = cap(b, a, angle)
        return w, i, j
    c, s = cos(angle), sin(angle)
    if b <= a*c:
        return 0., 0., 0.
    turn = angle - acos(b/a)
    y = (b-a*c)/s
    ex, ey = a*cos(turn), a*sin(turn)
    # The cap equals triangle FVE less the circular segment on chord FE.
    tri = y*(a-ex)/2
    seg = a*a*(turn-sin(turn))/2
    segment_moment = 2*a**3*sin(turn/2)**3/3
    mx = tri*(2*a+ex)/3 - segment_moment*cos(turn/2)
    my = tri*(y+ey)/3 - segment_moment*sin(turn/2)
    return tri-seg, mx, c*mx+s*my


def equations(a, b, angle, h, k, area):
    _, i, j = cap(a, b, angle)
    return area*(a-h)-i, area*(b-k)-j


def balanced(h, k, angle, area):
    a, b = h, k
    for _ in range(60):
        _, i, j = cap(a, b, angle)
        a, b = h+i/area, k+j/area
    assert max(map(abs,equations(a,b,angle,h,k,area))) < 1e-10
    return a, b


def solve_displacement(a, b, angle, h, k, area, direction, size):
    def residual(a, b):
        w, _, _ = cap(a,b,angle)
        g, j = equations(a,b,angle,h,k,area)
        return g-(area-w)*size*cos(direction), j-(area-w)*size*cos(direction-angle)
    for _ in range(5):
        g, j = residual(a, b)
        step = 1e-7
        ax, ay = residual(a+step,b)
        bx, by = residual(a,b+step)
        ax, ay = (ax-g)/step, (ay-j)/step
        bx, by = (bx-g)/step, (by-j)/step
        determinant = ax*by-ay*bx
        a -= (g*by-j*bx)/determinant
        b -= (ax*j-ay*g)/determinant
    assert max(map(abs,residual(a,b))) < 1e-10
    return a,b


def parallelograms():
    count = 0
    for angle in (.035, .18, .4, .75, 1.2, pi/2):
        c, s = cos(angle), sin(angle)
        for h in (1., 1+(min(6,1/c)-1)*.5, 1+(min(6,1/c)-1)*.999):
            area = 4*h/s
            a,b = balanced(h,1,angle,area)
            w,_,_ = cap(a,b,angle)
            assert w > 0 and w/area < .058919205645936
            if h == 1:
                a = b = a + 1e-7
                q1, q2 = equations(a,b,angle,h,1,area)
                assert q1 > 0 and abs(q1-q2) < 1e-12
                continue
            turn = angle-acos(b/a)
            direction = (turn+angle)/2
            size = min(1e-7, (b-a*c)/100, sqrt(a*a-b*b)/100)
            a,b = solve_displacement(a,b,angle,h,1,area,direction,size)
            turn = angle-acos(b/a)
            assert 0 < turn < direction < angle
            displacement = (size*cos(direction),size*sin(direction))
            # Work in the circle-centered coordinates. Feet on all original
            # lines must survive, except that on the shortened first line.
            supports = (a,b,2*h-a,2-b)
            normals = ((1.,0.),(c,s),(-1.,0.),(-c,-s))
            for k, (nx,ny) in enumerate(normals):
                delta = supports[k] - (nx*displacement[0]+ny*displacement[1])
                x,y = displacement[0]+delta*nx, displacement[1]+delta*ny
                for l, (mx,my) in enumerate(normals):
                    if l != k:
                        assert mx*x+my*y < supports[l]
                if k == 0:
                    assert y > 0
                if k == 1:
                    assert -s*x+c*y > -sqrt(a*a-b*b)
            count += 1
    print(f'Unequal rounded parallelograms checked after independent centroid displacement: {count}')


def recenter_and_rescale(h, turns, area):
    angles = [0.]
    for turn in turns[:-1]:
        angles.append(angles[-1]+turn)
    normals = [(cos(angle),sin(angle)) for angle in angles]
    vertices = []
    for i, (nx,ny) in enumerate(normals):
        j = (i+1) % len(h)
        mx,my = normals[j]
        determinant = nx*my-ny*mx
        vertices.append(((h[i]*my-ny*h[j])/determinant,
                         (nx*h[j]-h[i]*mx)/determinant))
    twice_area, mx, my = 0., 0., 0.
    for (x,y),(u,v) in zip(vertices,vertices[1:]+vertices[:1]):
        cross = x*v-y*u
        twice_area += cross
        mx += (x+u)*cross
        my += (y+v)*cross
    cx,cy = mx/(3*twice_area),my/(3*twice_area)
    factor = sqrt(2*area/twice_area)
    return [(v-cx*nx-cy*ny)*factor for v,(nx,ny) in zip(h,normals)]


def lower_bound_and_local():
    rng = Random(4217)
    worst_lower = float('inf')
    probes = 0
    for n in (4,5,6,7,10,31,100):
        x = pi/n
        angle = 2*x
        t = sin(x)/cos(x)
        f = t-x
        area = n*t
        c = cos(angle)
        coeff = (1-c)/(6*n)
        r = sum(bisect(lambda u: u-1-coeff*u**3,1.,1.05))/2
        M = 1 if n%2==0 else 1/cos(x)
        for _ in range(1200):
            a,b = sorted((rng.uniform(.9,1.1),rng.uniform(.9,1.1)),reverse=True)
            if b <= a*c:
                continue
            w,i,j = cap(a,b,angle)
            F = w + (area*(a-1)-i)/a
            G = w + (j-area*(b-1))/(M+1-b)
            worst_lower=min(worst_lower,max(F,G)-f*r*r)
            probes += 1
        for _ in range(12):
            dh = [rng.uniform(-1,1) for _ in range(n)]
            da = [rng.uniform(-1,1) for _ in range(n)]
            scale = min(1e-5,angle*1e-4)
            h = [1+scale*(v-sum(dh)/n) for v in dh]
            turns = [angle+scale*(v-sum(da)/n) for v in da]
            h = recenter_and_rescale(h,turns,area)
            areas = [cap(*balanced(h[i],h[(i+1)%n],turns[i],area),turns[i])[0] for i in range(n)]
            assert min(areas) < f*r*r
    assert worst_lower > 0
    print(f'Active-wedge lower-bound probes: {probes}, minimum excess {worst_lower:.9g}')
    print('Local cap area probes: 84 centered and area-normalized polygons')


exact_square()
parallelograms()
lower_bound_and_local()
